/-
PGKernel: canonical kernel serialization and trust policy, shared by the
kernel-hash and check-statement executables. See KernelHash.lean for the CLI.
-/

import Lean

open Lean

namespace KernelHash

/-- Format version, emitted as the head of every output. Bump on any change. -/
def formatTag : String := "kexpr-v3"

/-- Axiom profile for the trust policy. `default` allows Lean's three standard
axioms; `constructive` drops `Classical.choice`. The profile only changes which
proofs are accepted: the serialization (and so every hash) is the same. -/
inductive AxiomProfile where
  | default
  | constructive
  deriving BEq, Inhabited

def AxiomProfile.ofString? : String → Option AxiomProfile
  | "default" => some .default
  | "constructive" => some .constructive
  | _ => none

def AxiomProfile.toString : AxiomProfile → String
  | .default => "default"
  | .constructive => "constructive"

def AxiomProfile.allowed : AxiomProfile → List Name
  | .default => [``propext, ``Classical.choice, ``Quot.sound]
  | .constructive => [``propext, ``Quot.sound]

def allowedAxioms : List Name := AxiomProfile.default.allowed

def trustedRoots : List Name := [`Init, `Std, `Lean, `Lake]

def isTrustedModule (m : Name) : Bool := trustedRoots.contains m.getRoot

/-- Relative olean path for a module name (`Lean.Evil` → `Lean/Evil.olean`). -/
def moduleRelPath (m : Name) : System.FilePath :=
  (System.FilePath.mk ("/".intercalate (m.components.map toString))).addExtension "olean"

/-- First search directory that resolves module `m`, in import order. -/
def resolveModule (dirs : List System.FilePath) (m : Name) : IO (Option System.FilePath) := do
  for d in dirs do
    let f := d / moduleRelPath m
    if ← f.pathExists then return some f
  return none

/-- Trusted modules: trusted-root names whose olean resolves in the
toolchain's own library directory (the search-path entry holding
`Init.olean` that the caller did not supply via `--path`). A `Lean.*`
olean planted on `--path`, which precedes the toolchain in import order,
is not trusted, whatever its name says. -/
def trustedModules (paths : List System.FilePath) (env : Environment) : IO NameSet := do
  let leanPath := ((← IO.getEnv "LEAN_PATH").map (·.splitOn ":")).getD []
  let sysroot ← findSysroot
  let dirs := paths ++ leanPath.map (System.FilePath.mk ·) ++ [sysroot / "lib" / "lean"]
  let mut toolchainLib : Option System.FilePath := none
  for d in dirs do
    if !paths.contains d && (← (d / "Init.olean").pathExists) then
      toolchainLib := some d
      break
  match toolchainLib with
  | none => return {}
  | some lib =>
    let mut trusted : NameSet := {}
    for m in env.header.moduleNames do
      if isTrustedModule m then
        match ← resolveModule dirs m with
        | some f =>
          if f.toString.startsWith lib.toString then trusted := trusted.insert m
        | none => pure ()
    return trusted

/-- A constant is local unless its module is in the trusted set. -/
def isLocal (env : Environment) (trusted : NameSet) (n : Name) : Bool :=
  match env.getModuleIdxFor? n with
  | some idx =>
    match env.header.moduleNames[idx.toNat]? with
    | some m => !trusted.contains m
    | none => true
  | none => true

/-- Whether declaration `decl` actually lives in module `mod`. -/
def declInModule (env : Environment) (mod decl : Name) : Bool :=
  match env.header.moduleNames.idxOf? mod, env.getModuleIdxFor? decl with
  | some mi, some di => mi == di.toNat
  | _, _ => false

def quote (s : String) : String := s.quote

def serName : Name → String
  | .anonymous => "(n)"
  | n =>
    let parts := n.components.map fun
      | .str _ s => quote s
      | .num _ i => toString i
      | .anonymous => ""
    "(n " ++ " ".intercalate parts ++ ")"

/-- Depth cap for serialization; deeper terms fail closed instead of
overflowing the stack. -/
def maxDepth : Nat := 10000

def serLevel : Nat → List Name → Level → Option String
  | 0, _, _ => none
  | _ + 1, _, .zero => some "0"
  | fuel + 1, ups, .succ l => (serLevel fuel ups l).map ("(succ " ++ · ++ ")")
  | fuel + 1, ups, .max a b => do
    let sa ← serLevel fuel ups a
    let sb ← serLevel fuel ups b
    return "(max " ++ sa ++ " " ++ sb ++ ")"
  | fuel + 1, ups, .imax a b => do
    let sa ← serLevel fuel ups a
    let sb ← serLevel fuel ups b
    return "(imax " ++ sa ++ " " ++ sb ++ ")"
  | _ + 1, ups, .param n =>
    match ups.idxOf? n with
    | some i => some s!"(uparam {i})"
    | none => some ("(uparam-free " ++ serName n ++ ")")
  | _ + 1, _, .mvar m => some ("(lmvar " ++ serName m.name ++ ")")

def serLevels (ups : List Name) (ls : List Level) : Option String := do
  let parts ← ls.mapM (serLevel maxDepth ups)
  return "(" ++ " ".intercalate parts ++ ")"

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

def serConstRef (refs : Refs) (ups : List Name) (n : Name) (ls : List Level) : Option String := do
  let sl ← serLevels ups ls
  if n == refs.root then return "(self " ++ sl ++ ")"
  else match refs.locals[n]? with
    | some i => return s!"(local {i} " ++ sl ++ ")"
    | none => return "(const " ++ serName n ++ " " ++ sl ++ ")"

/-- Serialize an expression. `.mdata` is transparent; binder names are dropped.
Fuel-bounded: terms deeper than the fuel fail closed. -/
def serExpr : Nat → Refs → List Name → Expr → Option String
  | 0, _, _, _ => none
  | _ + 1, _, _, .bvar i => some s!"(bvar {i})"
  | _ + 1, _, _, .fvar f => some ("(fvar " ++ serName f.name ++ ")")
  | _ + 1, _, _, .mvar m => some ("(mvar " ++ serName m.name ++ ")")
  | fuel + 1, _, ups, .sort l => (serLevel fuel ups l).map ("(sort " ++ · ++ ")")
  | _ + 1, refs, ups, .const n ls => serConstRef refs ups n ls
  | fuel + 1, refs, ups, .app f a => do
    let sf ← serExpr fuel refs ups f
    let sa ← serExpr fuel refs ups a
    return "(app " ++ sf ++ " " ++ sa ++ ")"
  | fuel + 1, refs, ups, .lam _ t b bi => do
    let st ← serExpr fuel refs ups t
    let sb ← serExpr fuel refs ups b
    return "(lam " ++ serBinderInfo bi ++ " " ++ st ++ " " ++ sb ++ ")"
  | fuel + 1, refs, ups, .forallE _ t b bi => do
    let st ← serExpr fuel refs ups t
    let sb ← serExpr fuel refs ups b
    return "(pi " ++ serBinderInfo bi ++ " " ++ st ++ " " ++ sb ++ ")"
  | fuel + 1, refs, ups, .letE _ t v b nondep => do
    let st ← serExpr fuel refs ups t
    let sv ← serExpr fuel refs ups v
    let sb ← serExpr fuel refs ups b
    return "(let " ++ (if nondep then "nd" else "d") ++ " " ++ st ++ " " ++ sv ++ " " ++ sb ++ ")"
  | _ + 1, _, _, .lit l => some ("(lit " ++ serLit l ++ ")")
  | fuel + 1, refs, ups, .mdata _ e => serExpr fuel refs ups e
  | fuel + 1, refs, ups, .proj s i e => do
    let se ← serExpr fuel refs ups e
    return "(proj " ++ serName s ++ s!" {i} " ++ se ++ ")"

def serHints : ReducibilityHints → String
  | .opaque => "opaque"
  | .abbrev => "abbrev"
  | .regular n => s!"regular {n}"

def serSafety : DefinitionSafety → String
  | .unsafe => "unsafe"
  | .safe => "safe"
  | .partial => "partial"

def serQuotKind : QuotKind → String
  | .type => "type"
  | .ctor => "ctor"
  | .lift => "lift"
  | .ind => "ind"

/-- Serialize a local declaration's full content (its name is not included). -/
def serLocal (refs : Refs) (ci : ConstantInfo) : Option String := do
  let ups := ci.levelParams
  let e := serExpr maxDepth refs ups
  let ref (n : Name) := serConstRef refs ups n []
  let head := s!"(uparams {ups.length}) " ++ (← e ci.type)
  match ci with
  | .thmInfo v => return "(thm " ++ head ++ " " ++ (← e v.value) ++ ")"
  | .defnInfo v =>
    return "(def " ++ serHints v.hints ++ " " ++ serSafety v.safety ++ " " ++
      head ++ " " ++ (← e v.value) ++ ")"
  | .inductInfo v => do
    let ctors ← v.ctors.mapM ref
    let all ← v.all.mapM ref
    return s!"(ind {head} {v.numParams} {v.numIndices} {serBool v.isRec} {serBool v.isReflexive} {serBool v.isUnsafe} (" ++
      " ".intercalate ctors ++ ") (" ++ " ".intercalate all ++ "))"
  | .ctorInfo v =>
    return s!"(ctor {head} " ++ (← ref v.induct) ++ s!" {v.cidx} {v.numParams} {v.numFields})"
  | .recInfo v => do
    let rules ← v.rules.mapM fun r => do
      return s!"(rule " ++ (← ref r.ctor) ++ s!" {r.nfields} " ++ (← e r.rhs) ++ ")"
    let all ← v.all.mapM ref
    return s!"(rec {head} {v.numParams} {v.numIndices} {v.numMotives} {v.numMinors} {serBool v.k} (" ++
      " ".intercalate rules ++ ") (" ++ " ".intercalate all ++ "))"
  | .quotInfo v => return "(quot " ++ serQuotKind v.kind ++ " " ++ head ++ ")"
  | .axiomInfo _ => return "(axiom " ++ head ++ ")"
  | .opaqueInfo v => return "(opaque " ++ head ++ " " ++ (← e v.value) ++ ")"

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

/-- Cap on closure size; larger closures fail closed. -/
def maxClosure : Nat := 1000000

/-- Every constant reachable from `roots`, following all of `deps`. -/
partial def reachable (env : Environment) (roots : Array Name) : Except String (Array Name) :=
  go roots.toList {} #[]
where
  go : List Name → NameSet → Array Name → Except String (Array Name)
    | [], _, out => .ok out
    | n :: rest, seen, out =>
      if out.size > maxClosure then .error "dependency closure exceeds size limit"
      else if seen.contains n then go rest seen out
      else match env.find? n with
        | none => .error s!"unknown constant {n}"
        | some ci => go ((deps ci).toList ++ rest) (seen.insert n) (out.push n)

/-- Locals reachable from `start`, in depth-first preorder, excluding `root`.
`none` when the closure exceeds the size cap. -/
partial def localOrder (env : Environment) (trusted : NameSet) (root : Name)
    (start : Array Name) : Option (Array Name) :=
  go start.toList {} #[]
where
  go : List Name → NameSet → Array Name → Option (Array Name)
    | [], _, out => some out
    | n :: rest, seen, out =>
      if out.size > maxClosure then none
      else if seen.contains n || n == root || !isLocal env trusted n then go rest seen out
      else
        let next := match env.find? n with
          | some ci => (deps ci).toList ++ rest
          | none => rest
        go next (seen.insert n) (out.push n)

/-- First trust-policy violation among `names`, if any. -/
def policyViolation (env : Environment) (trusted : NameSet) (names : Array Name)
    (profile : AxiomProfile := .default) : Option String := Id.run do
  for n in names do
    let some ci := env.find? n | return some s!"unknown constant {n}"
    if ci.isUnsafe then return some s!"uses unsafe constant {n}"
    if let .axiomInfo _ := ci then
      unless allowedAxioms.contains n do
        return some s!"uses non-standard axiom {n}"
      unless profile.allowed.contains n do
        return some s!"uses axiom {n}, which the {profile.toString} axiom profile does not allow"
    if isLocal env trusted n then
      if let .opaqueInfo _ := ci then return some s!"uses local opaque or partial constant {n}"
      if (Compiler.getImplementedBy? env n).isSome then
        return some s!"uses local @[implemented_by] constant {n}"
      if isExtern env n then return some s!"uses local @[extern] constant {n}"
  return none

/-- Serialize `target` (the root's value or type) with all locals it reaches.
`none` when a size or depth cap is hit. -/
def render (env : Environment) (trusted : NameSet) (cinfo : ConstantInfo)
    (target : Expr) : Option String := do
  let order ← localOrder env trusted cinfo.name target.getUsedConstants
  let refs : Refs := {
    root := cinfo.name
    locals := order.foldl (init := {}) fun m n => m.insert n m.size
  }
  let locals ← order.toList.mapM fun n => (env.find? n).bind (serLocal refs)
  let body ← serExpr maxDepth refs cinfo.levelParams target
  return "(" ++ formatTag ++ s!" (uparams {cinfo.levelParams.length}) " ++
    body ++ " (locals" ++
    String.join (locals.map (" " ++ ·)) ++ "))"

structure Args where
  printType : Bool := false
  axioms : AxiomProfile := .default
  paths : Array System.FilePath := #[]
  positional : Array String := #[]

def parseArgs : List String → Except String Args
  | args => go args {}
where
  go : List String → Args → Except String Args
    | [], a => .ok a
    | "--type" :: rest, a => go rest { a with printType := true }
    | "--axioms" :: p :: rest, a =>
      match AxiomProfile.ofString? p with
      | some prof => go rest { a with axioms := prof }
      | none => .error s!"--axioms must be default or constructive, got {p}"
    | "--axioms" :: [], _ => .error "--axioms needs an argument"
    | "--path" :: d :: rest, a => go rest { a with paths := a.paths.push d }
    | "--path" :: [], _ => .error "--path needs a directory"
    | s :: rest, a =>
      if s.startsWith "--" then .error s!"unknown flag {s}"
      else go rest { a with positional := a.positional.push s }

def usage : String :=
  "usage: kernel-hash [--type] [--axioms default|constructive] [--path DIR]... <Module> <Decl>"

def fail (code : UInt32) (msg : String) : IO UInt32 := do
  IO.eprintln s!"kernel-hash: {msg}"
  return code

end KernelHash

