/-
KernelHash: print a canonical, name-free serialization of a compiled
declaration's kernel `Expr`, together with every local declaration it uses.

  lake exe kernel-hash [--type] [--path DIR]... <Module> <Decl> | sha256sum

Default output is the declaration's value (the proof term). `--type` prints the
statement instead. Output has no trailing newline.

Canonical form:
* `.mdata` is transparent and binder names are dropped. Bound variables are de
  Bruijn indices in the kernel, so alpha-equivalent terms serialize identically.
* Universe parameters are written by position.
* A "local" constant is one defined outside the trusted core modules
  (`Init`, `Std`, `Lean`, `Lake`). Locals reachable from the printed term are
  numbered in depth-first order and referenced as `(local i ...)`; each one's
  full body is printed in `(locals ...)`. Changing a helper lemma's proof
  changes the hash; renaming it does not.

Trust policy (exit 3 on violation), checked over every constant reachable from
the declaration's type and value:
* the only allowed axioms are `propext`, `Classical.choice`, `Quot.sound`;
* no `unsafe` constant;
* no local `opaque`/`partial` constant, and no local `@[implemented_by]` or
  `@[extern]`.

Modules are imported with `loadExts := false`, and initializers are never
enabled, so importing an untrusted `.olean` runs none of its code.

Exit codes: 0 ok, 1 usage, 2 lookup failure, 3 trust policy violation.
-/
import Lean

open Lean

namespace KernelHash

/-- Format version, emitted as the head of every output. Bump on any change. -/
def formatTag : String := "kexpr-v2"

def allowedAxioms : List Name := [``propext, ``Classical.choice, ``Quot.sound]

def trustedRoots : List Name := [`Init, `Std, `Lean, `Lake]

def isTrustedModule (m : Name) : Bool := trustedRoots.contains m.getRoot

/-- A constant is local unless it comes from a trusted core module. -/
def isLocal (env : Environment) (n : Name) : Bool :=
  match env.getModuleIdxFor? n with
  | some idx =>
    match env.header.moduleNames[idx.toNat]? with
    | some m => !isTrustedModule m
    | none => true
  | none => true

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

def serLevels (ups : List Name) (ls : List Level) : String :=
  "(" ++ " ".intercalate (ls.map (serLevel ups)) ++ ")"

def serBinderInfo : BinderInfo → String
  | .default => "d"
  | .implicit => "i"
  | .strictImplicit => "s"
  | .instImplicit => "c"

def serLit : Literal → String
  | .natVal v => s!"(nat {v})"
  | .strVal s => "(str " ++ quote s ++ ")"

def serBool (b : Bool) : String := if b then "t" else "f"

/-- How constant references are written: the root itself, a numbered local, or by name. -/
structure Refs where
  root : Name
  locals : Std.HashMap Name Nat

def serConstRef (refs : Refs) (ups : List Name) (n : Name) (ls : List Level) : String :=
  if n == refs.root then "(self " ++ serLevels ups ls ++ ")"
  else match refs.locals[n]? with
    | some i => s!"(local {i} " ++ serLevels ups ls ++ ")"
    | none => "(const " ++ serName n ++ " " ++ serLevels ups ls ++ ")"

/-- Serialize an expression. `.mdata` is transparent; binder names are dropped. -/
partial def serExpr (refs : Refs) (ups : List Name) : Expr → String
  | .bvar i => s!"(bvar {i})"
  | .fvar f => "(fvar " ++ serName f.name ++ ")"
  | .mvar m => "(mvar " ++ serName m.name ++ ")"
  | .sort l => "(sort " ++ serLevel ups l ++ ")"
  | .const n ls => serConstRef refs ups n ls
  | .app f a => "(app " ++ serExpr refs ups f ++ " " ++ serExpr refs ups a ++ ")"
  | .lam _ t b bi =>
    "(lam " ++ serBinderInfo bi ++ " " ++ serExpr refs ups t ++ " " ++ serExpr refs ups b ++ ")"
  | .forallE _ t b bi =>
    "(pi " ++ serBinderInfo bi ++ " " ++ serExpr refs ups t ++ " " ++ serExpr refs ups b ++ ")"
  | .letE _ t v b nondep =>
    "(let " ++ (if nondep then "nd" else "d") ++ " " ++ serExpr refs ups t ++ " " ++
      serExpr refs ups v ++ " " ++ serExpr refs ups b ++ ")"
  | .lit l => "(lit " ++ serLit l ++ ")"
  | .mdata _ e => serExpr refs ups e
  | .proj s i e => "(proj " ++ serName s ++ s!" {i} " ++ serExpr refs ups e ++ ")"

/-- Serialize a local declaration's full content (its name is not included). -/
def serLocal (refs : Refs) (ci : ConstantInfo) : String :=
  let ups := ci.levelParams
  let e := serExpr refs ups
  let ref (n : Name) := serConstRef refs ups n []
  let head := s!"(uparams {ups.length}) " ++ e ci.type
  match ci with
  | .thmInfo v => "(thm " ++ head ++ " " ++ e v.value ++ ")"
  | .defnInfo v => "(def " ++ head ++ " " ++ e v.value ++ ")"
  | .inductInfo v =>
    s!"(ind {head} {v.numParams} {v.numIndices} {serBool v.isRec} {serBool v.isReflexive} (" ++
      " ".intercalate (v.ctors.map ref) ++ ") (" ++ " ".intercalate (v.all.map ref) ++ "))"
  | .ctorInfo v =>
    s!"(ctor {head} " ++ ref v.induct ++ s!" {v.cidx} {v.numParams} {v.numFields})"
  | .recInfo v =>
    let rules := v.rules.map fun r => s!"(rule " ++ ref r.ctor ++ s!" {r.nfields} " ++ e r.rhs ++ ")"
    s!"(rec {head} {v.numParams} {v.numIndices} {v.numMotives} {v.numMinors} {serBool v.k} (" ++
      " ".intercalate rules ++ "))"
  | .quotInfo _ => "(quot " ++ head ++ ")"
  | .axiomInfo _ => "(axiom " ++ head ++ ")"
  | .opaqueInfo v => "(opaque " ++ head ++ " " ++ e v.value ++ ")"

/-- Constants a declaration mentions, in a deterministic order. -/
def deps (ci : ConstantInfo) : Array Name :=
  let fromType := ci.type.getUsedConstants
  match ci with
  | .thmInfo v => fromType ++ v.value.getUsedConstants
  | .defnInfo v => fromType ++ v.value.getUsedConstants
  | .opaqueInfo v => fromType ++ v.value.getUsedConstants
  | .inductInfo v => fromType ++ v.ctors.toArray ++ v.all.toArray
  | .ctorInfo v => fromType.push v.induct
  | .recInfo v => fromType ++ (v.rules.toArray.flatMap fun r => #[r.ctor] ++ r.rhs.getUsedConstants)
  | _ => fromType

/-- Every constant reachable from `roots`, following all of `deps`. -/
partial def reachable (env : Environment) (roots : Array Name) : Except Name (Array Name) :=
  go roots.toList {} #[]
where
  go : List Name → NameSet → Array Name → Except Name (Array Name)
    | [], _, out => .ok out
    | n :: rest, seen, out =>
      if seen.contains n then go rest seen out
      else match env.find? n with
        | none => .error n
        | some ci => go ((deps ci).toList ++ rest) (seen.insert n) (out.push n)

/-- Locals reachable from `start`, in depth-first preorder, excluding `root`. -/
partial def localOrder (env : Environment) (root : Name) (start : Array Name) : Array Name :=
  go start.toList {} #[]
where
  go : List Name → NameSet → Array Name → Array Name
    | [], _, out => out
    | n :: rest, seen, out =>
      if seen.contains n || n == root || !isLocal env n then go rest seen out
      else
        let next := match env.find? n with
          | some ci => (deps ci).toList ++ rest
          | none => rest
        go next (seen.insert n) (out.push n)

/-- First trust-policy violation among `names`, if any. -/
def policyViolation (env : Environment) (names : Array Name) : Option String := Id.run do
  for n in names do
    let some ci := env.find? n | return some s!"unknown constant {n}"
    if ci.isUnsafe then return some s!"uses unsafe constant {n}"
    if let .axiomInfo _ := ci then
      unless allowedAxioms.contains n do
        return some s!"uses non-standard axiom {n}"
    if isLocal env n then
      if let .opaqueInfo _ := ci then return some s!"uses local opaque or partial constant {n}"
      if (Compiler.getImplementedBy? env n).isSome then
        return some s!"uses local @[implemented_by] constant {n}"
      if isExtern env n then return some s!"uses local @[extern] constant {n}"
  return none

/-- Serialize `target` (the root's value or type) with all locals it reaches. -/
def render (env : Environment) (cinfo : ConstantInfo) (target : Expr) : String :=
  let order := localOrder env cinfo.name target.getUsedConstants
  let refs : Refs := {
    root := cinfo.name
    locals := order.foldl (init := {}) fun m n => m.insert n m.size
  }
  let locals := order.filterMap fun n => (env.find? n).map (serLocal refs)
  "(" ++ formatTag ++ s!" (uparams {cinfo.levelParams.length}) " ++
    serExpr refs cinfo.levelParams target ++ " (locals" ++
    String.join (locals.toList.map (" " ++ ·)) ++ "))"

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
  if isTrustedModule modName then
    return (← fail 1 s!"refusing to hash a module under a trusted root: {modName}")
  initSearchPath (← findSysroot) args.paths.toList
  -- `loadExts := false` and no `enableInitializersExecution`: no imported code runs.
  let env ← try
      importModules #[{ module := modName }] {} (loadExts := false)
    catch e => return (← fail 2 s!"cannot import {modName}: {e}")
  let some cinfo := env.find? declName
    | fail 2 s!"declaration {declName} not found in {modName}"
  let value ← match cinfo with
    | .thmInfo v => pure v.value
    | .defnInfo v => pure v.value
    | _ => return (← fail 2 s!"declaration {declName} is not a theorem or definition")
  let closure ← match reachable env #[declName] with
    | .ok c => pure c
    | .error n => return (← fail 3 s!"declaration {declName} uses unknown constant {n}")
  if let some why := policyViolation env closure then
    return (← fail 3 s!"declaration {declName} {why}")
  let target := if args.printType then cinfo.type else value
  IO.print (render env cinfo target)
  return 0
