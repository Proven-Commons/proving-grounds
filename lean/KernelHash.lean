/-
KernelHash: print a canonical, binder-name-free serialization of a compiled
declaration's kernel `Expr`.

  lake exe kernel-hash [--type] [--path DIR]... <Module> <Decl> | sha256sum

Default output is the declaration's value (the proof term). `--type` prints the
statement instead. Bound variables are de Bruijn indices in the kernel, so
dropping binder names makes alpha-equivalent terms serialize identically.
Universe parameters are written by position, so renaming `u` to `v` does not
change the output either. Output has no trailing newline.

Exit codes: 0 ok, 1 usage, 2 lookup failure, 3 `sorryAx` reachable.
-/
import Lean

open Lean

namespace KernelHash

/-- Format version, emitted as the head of every output. Bump on any change. -/
def formatTag : String := "kexpr-v1"

def quote (s : String) : String := s.quote

def serName : Name → String
  | .anonymous => "(n)"
  | n =>
    let parts := n.components.map fun
      | .str _ s => quote s
      | .num _ i => toString i
      | .anonymous => ""
    "(n " ++ " ".intercalate parts ++ ")"

def serLevel (ups : List Name) : Level → String
  | .zero => "0"
  | .succ l => "(succ " ++ serLevel ups l ++ ")"
  | .max a b => "(max " ++ serLevel ups a ++ " " ++ serLevel ups b ++ ")"
  | .imax a b => "(imax " ++ serLevel ups a ++ " " ++ serLevel ups b ++ ")"
  | .param n =>
    match ups.idxOf? n with
    | some i => s!"(uparam {i})"
    | none => "(uparam-free " ++ serName n ++ ")"
  | .mvar m => "(lmvar " ++ serName m.name ++ ")"

def serBinderInfo : BinderInfo → String
  | .default => "d"
  | .implicit => "i"
  | .strictImplicit => "s"
  | .instImplicit => "c"

def serLit : Literal → String
  | .natVal v => s!"(nat {v})"
  | .strVal s => "(str " ++ quote s ++ ")"

/-- Serialize an expression. `.mdata` is transparent; binder names are dropped. -/
partial def serExpr (ups : List Name) : Expr → String
  | .bvar i => s!"(bvar {i})"
  | .fvar f => "(fvar " ++ serName f.name ++ ")"
  | .mvar m => "(mvar " ++ serName m.name ++ ")"
  | .sort l => "(sort " ++ serLevel ups l ++ ")"
  | .const n ls =>
    "(const " ++ serName n ++ " (" ++ " ".intercalate (ls.map (serLevel ups)) ++ "))"
  | .app f a => "(app " ++ serExpr ups f ++ " " ++ serExpr ups a ++ ")"
  | .lam _ t b bi =>
    "(lam " ++ serBinderInfo bi ++ " " ++ serExpr ups t ++ " " ++ serExpr ups b ++ ")"
  | .forallE _ t b bi =>
    "(pi " ++ serBinderInfo bi ++ " " ++ serExpr ups t ++ " " ++ serExpr ups b ++ ")"
  | .letE _ t v b nondep =>
    "(let " ++ (if nondep then "nd" else "d") ++ " " ++ serExpr ups t ++ " " ++
      serExpr ups v ++ " " ++ serExpr ups b ++ ")"
  | .lit l => "(lit " ++ serLit l ++ ")"
  | .mdata _ e => serExpr ups e
  | .proj s i e => "(proj " ++ serName s ++ s!" {i} " ++ serExpr ups e ++ ")"

/-- Wrap a serialized term with the format tag and universe arity. -/
def render (cinfo : ConstantInfo) (e : Expr) : String :=
  "(" ++ formatTag ++ s!" (uparams {cinfo.levelParams.length}) " ++
    serExpr cinfo.levelParams e ++ ")"

/-- Every constant reachable from `roots` through types and values. -/
partial def reachable (env : Environment) (roots : Array Name) : NameSet := Id.run do
  let mut seen : NameSet := {}
  let mut todo := roots.toList
  while true do
    match todo with
    | [] => break
    | n :: rest =>
      todo := rest
      if seen.contains n then continue
      seen := seen.insert n
      if let some ci := env.find? n then
        todo := ci.type.getUsedConstants.toList ++ todo
        if let some v := ci.value? (allowOpaque := true) then
          todo := v.getUsedConstants.toList ++ todo
  return seen

structure Args where
  printType : Bool := false
  paths : Array System.FilePath := #[]
  positional : Array String := #[]

def parseArgs : List String → Except String Args
  | args => go args {}
where
  go : List String → Args → Except String Args
    | [], a => .ok a
    | "--type" :: rest, a => go rest { a with printType := true }
    | "--path" :: d :: rest, a => go rest { a with paths := a.paths.push d }
    | "--path" :: [], _ => .error "--path needs a directory"
    | s :: rest, a =>
      if s.startsWith "--" then .error s!"unknown flag {s}"
      else go rest { a with positional := a.positional.push s }

def usage : String :=
  "usage: kernel-hash [--type] [--path DIR]... <Module> <Decl>"

def fail (code : UInt32) (msg : String) : IO UInt32 := do
  IO.eprintln s!"kernel-hash: {msg}"
  return code

end KernelHash

open KernelHash in
def main (argv : List String) : IO UInt32 := do
  let args ← match parseArgs argv with
    | .ok a => pure a
    | .error e => return (← fail 1 s!"{e}\n{usage}")
  let #[modStr, declStr] := args.positional
    | fail 1 usage
  let modName := modStr.toName
  let declName := declStr.toName
  if modName.isAnonymous || declName.isAnonymous then
    return (← fail 1 s!"invalid module or declaration name\n{usage}")
  initSearchPath (← findSysroot) args.paths.toList
  let env ← try
      importModules #[{ module := modName }] {} (loadExts := false)
    catch e => return (← fail 2 s!"cannot import {modName}: {e}")
  let some cinfo := env.find? declName
    | fail 2 s!"declaration {declName} not found in {modName}"
  let value ← match cinfo with
    | .thmInfo v => pure v.value
    | .defnInfo v => pure v.value
    | _ => return (← fail 2 s!"declaration {declName} is not a theorem or definition")
  let deps := reachable env #[declName]
  if deps.contains ``sorryAx then
    return (← fail 3 s!"declaration {declName} depends on sorryAx")
  let target := if args.printType then cinfo.type else value
  IO.print (render cinfo target)
  return 0
