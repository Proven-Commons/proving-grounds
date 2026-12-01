/-
CheckStatement: check a compiled proof against a pinned statement, without
importing or elaborating the submitted module.

  lake exe check-statement [--path DIR]... [--what type|kernel]
                           [--mode plain|reduction] [--hypotheses H1,H2,...]
                           [--axioms default|constructive]
                           <StmtModule> <StmtDecl> <ProofModule> <ProofDecl>

The statement module (e.g. `PGStatements.Foo` with `def Foo_target : Prop := ...`)
is built from the trusted base branch. The proof module (e.g. `Foo` with
`theorem Foo : ...`) was compiled from untrusted source in the sandbox. Both are
loaded with `loadExts := false`, so importing them runs none of their code.

Plain mode: the proof declaration must be a theorem whose type is
defeq (kernel `isDefEq`) to the statement target's value.

Reduction mode (`--mode reduction --hypotheses H1,...,Hk`): the proof
declaration (usually `main`) must be a theorem whose type is
`H1 → … → Hk → T`, where each `Hi` is a `def Hi : Prop` in the proof module and
`T` is defeq to the parent statement target. The hypotheses are peeled one
binder at a time; each binder domain must be defeq to the corresponding
constant.
A reduction must also make progress, so its hypotheses are rejected when they
are vacuous: a hypothesis named twice, two hypotheses that are defeq to each
other, a hypothesis defeq to `False` (every step would be unprovable), or a
hypothesis defeq to the parent target itself (the reduction would assume what
it reduces). These are kernel `isDefEq` checks, so `let`, `have`, ascriptions
and definitional unfolding do not hide them.

In both modes the proof declaration's full dependency closure is checked with
KernelHash's trust policy (allowed axioms per `--axioms`, default
`default`; no unsafe/opaque/partial/extern),
then the requested serialization (`--what type` prints the type, default
`kernel` prints the proof term) is printed in KernelHash's canonical form, so
`check-statement … | sha256sum` equals `kernel-hash … | sha256sum` for the same
declaration.

Exit codes: 0 ok, 1 usage, 2 lookup failure, 3 type mismatch or trust policy
violation.
-/
import Lean
import PGKernel

open Lean

namespace CheckStatement

structure Args where
  what : String := "kernel"
  mode : String := "plain"
  hypotheses : Array String := #[]
  axioms : KernelHash.AxiomProfile := .default
  paths : Array System.FilePath := #[]
  positional : Array String := #[]

def usage : String :=
  "usage: check-statement [--path DIR]... [--what type|kernel] [--mode plain|reduction]\n" ++
  "                       [--hypotheses H1,H2,...] [--axioms default|constructive]\n" ++
  "                       <StmtModule> <StmtDecl> <ProofModule> <ProofDecl>"

def parseArgs : List String → Except String Args
  | args => go args {}
where
  go : List String → Args → Except String Args
    | [], a => .ok a
    | "--what" :: w :: rest, a =>
      if w == "type" || w == "kernel" then go rest { a with what := w }
      else .error s!"--what must be type or kernel, got {w}"
    | "--what" :: [], _ => .error "--what needs an argument"
    | "--mode" :: m :: rest, a =>
      if m == "plain" || m == "reduction" then go rest { a with mode := m }
      else .error s!"--mode must be plain or reduction, got {m}"
    | "--mode" :: [], _ => .error "--mode needs an argument"
    | "--hypotheses" :: hs :: rest, a =>
      go rest { a with hypotheses := hs.splitOn "," |>.filter (· != "") |>.toArray }
    | "--hypotheses" :: [], _ => .error "--hypotheses needs an argument"
    | "--axioms" :: p :: rest, a =>
      match KernelHash.AxiomProfile.ofString? p with
      | some prof => go rest { a with axioms := prof }
      | none => .error s!"--axioms must be default or constructive, got {p}"
    | "--axioms" :: [], _ => .error "--axioms needs an argument"
    | "--path" :: d :: rest, a => go rest { a with paths := a.paths.push d }
    | "--path" :: [], _ => .error "--path needs a directory"
    | s :: rest, a =>
      if s.startsWith "--" then .error s!"unknown flag {s}"
      else go rest { a with positional := a.positional.push s }

def fail (code : UInt32) (msg : String) : IO UInt32 := do
  IO.eprintln s!"check-statement: {msg}"
  return code

def whnfG (env : Environment) (e : Expr) : Expr :=
  match Kernel.whnf env .empty e with
  | .ok e => e
  | .error _ => e

/-- Reject reduction hypotheses that make no progress towards `target`: a
repeated name, two hypotheses defeq to each other, a hypothesis defeq to
`False`, or a hypothesis defeq to the parent target. -/
def checkNonVacuous (env : Environment) (hyps : Array Name) (target : Expr) :
    Except String Unit := do
  let defEq (a b : Expr) : Bool := Kernel.isDefEqGuarded env .empty a b
  let mut seen : Array Name := #[]
  for hi in hyps do
    let ei : Expr := .const hi []
    if defEq ei (.const ``False []) then
      throw s!"hypothesis {hi} is defeq to False (vacuous reduction)"
    if defEq ei target then
      throw s!"hypothesis {hi} is defeq to the parent target (self-assuming reduction)"
    for hj in seen do
      if hj == hi then
        throw s!"hypothesis {hi} is listed more than once (duplicate reduction step)"
      if defEq (.const hj []) ei then
        throw s!"hypotheses {hj} and {hi} are defeq (duplicate reduction step)"
    seen := seen.push hi

/-- Peel `hyps.length` Pi binders, checking each binder domain against the
corresponding hypothesis constant; return the remaining (closed) body.
Hypotheses are root-level `def Hi : Prop` in the proof module, so their full
names are the plain `Hi` (modules do not prefix declaration names). Vacuous
hypotheses are rejected first (see `checkNonVacuous`). -/
def peelHypotheses (env : Environment) (trusted : NameSet) (proofMod : Name)
    (hyps : Array Name) (target : Expr) (t : Expr) : Except String Expr := do
  for h in hyps do
    -- the hypothesis must be a local definition into Prop, not a trusted constant
    let some ci := env.find? h
      | throw s!"hypothesis {h} not found"
    let isPropDef ← match ci with
      | .defnInfo v => match v.type with | .sort .zero => pure true | _ => pure false
      | _ => pure false
    unless isPropDef && KernelHash.isLocal env trusted h
        && KernelHash.declInModule env proofMod h do
      throw s!"hypothesis {h} is not a local `def … : Prop` in the proof module"
  checkNonVacuous env hyps target
  let mut t := t
  for h in hyps do
    let w := whnfG env t
    match w with
    | .forallE _ dom body _ =>
      unless Kernel.isDefEqGuarded env .empty dom (.const h []) do
        throw s!"binder domain is not hypothesis {h}"
      t := body
    | _ => throw s!"expected a Pi binder for hypothesis {h}, found {w}"
  if t.hasLooseBVars then
    throw "reduced target still mentions a hypothesis binder (dependent reduction)"
  return t

end CheckStatement

open CheckStatement in
def main (argv : List String) : IO UInt32 := do
  let args ← match parseArgs argv with
    | .ok a => pure a
    | .error e => return (← fail 1 s!"{e}\n{usage}")
  let #[stmtModStr, stmtDeclStr, proofModStr, proofDeclStr] := args.positional
    | fail 1 usage
  let stmtMod := stmtModStr.toName
  let stmtDecl := stmtDeclStr.toName
  let proofMod := proofModStr.toName
  let proofDecl := proofDeclStr.toName
  if stmtMod.isAnonymous || stmtDecl.isAnonymous || proofMod.isAnonymous || proofDecl.isAnonymous then
    return (← fail 1 s!"invalid module or declaration name\n{usage}")
  if KernelHash.isTrustedModule proofMod then
    return (← fail 1 s!"refusing to check a module under a trusted root: {proofMod}")
  let sysroot ← findSysroot
  initSearchPath sysroot args.paths.toList
  -- `loadExts := false`: no imported code runs.
  let env ← try
      importModules #[{ module := stmtMod }, { module := proofMod }] {} (loadExts := false)
    catch e => return (← fail 2 s!"cannot import {stmtMod} or {proofMod}: {e}")
  let trusted ← KernelHash.trustedModules args.paths.toList env
  let some stmtInfo := env.find? stmtDecl
    | return (← fail 2 s!"declaration {stmtDecl} not found in {stmtMod}")
  unless KernelHash.declInModule env stmtMod stmtDecl do
    return (← fail 2 s!"declaration {stmtDecl} does not live in module {stmtMod}")
  let target : Option Expr := match stmtInfo with
    | .defnInfo v =>
      match v.type with
      | .sort .zero => some v.value
      | _ => none
    | _ => none
  let some target := target
    | return (← fail 2 s!"statement {stmtDecl} is not a definition into Prop")
  let some proofInfo := env.find? proofDecl
    | return (← fail 2 s!"declaration {proofDecl} not found in {proofMod}")
  unless KernelHash.declInModule env proofMod proofDecl do
    return (← fail 2 s!"declaration {proofDecl} does not live in module {proofMod}")
  let proofValue : Option Expr := match proofInfo with
    | .thmInfo v => some v.value
    | _ => none
  let some proofValue := proofValue
    | return (← fail 2 s!"proof {proofDecl} is not a theorem")
  -- The submitted theorem must prove exactly the pinned statement.
  match args.mode with
  | "reduction" =>
    let hyps := args.hypotheses.map (fun h => h.toName)
    if hyps.isEmpty then
      return (← fail 1 "--mode reduction needs --hypotheses H1,H2,...")
    match peelHypotheses env trusted proofMod hyps target proofInfo.type with
    | .error e => return (← fail 3 e)
    | .ok rest =>
      unless Kernel.isDefEqGuarded env .empty rest target do
        return (← fail 3 s!"reduced target is not defeq to the pinned statement {stmtDecl}")
  | _ =>
    unless Kernel.isDefEqGuarded env .empty proofInfo.type target do
      return (← fail 3 s!"proof type is not defeq to the pinned statement {stmtDecl}")
  -- Trust policy over the proof's whole dependency closure (as KernelHash).
  let closure ← match KernelHash.reachable env #[proofDecl] with
    | .ok c => pure c
    | .error e => return (← fail 3 s!"proof {proofDecl}: {e}")
  if let some why := KernelHash.policyViolation env trusted closure args.axioms then
    return (← fail 3 s!"proof {proofDecl} {why}")
  -- `--what type` prints the pinned statement's canonical form (the same
  -- serialization kernel-hash prints for the statement's value), so the
  -- registry's type_sha256 is reproducible from either tool.
  let printed := if args.what == "type" then target else proofValue
  let printedInfo := if args.what == "type" then stmtInfo else proofInfo
  match KernelHash.render env trusted printedInfo printed with
  | some out => IO.print out; return 0
  | none => return (← fail 3 s!"proof {proofDecl} exceeds serialization limits")
