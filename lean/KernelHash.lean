/-
KernelHash: print a canonical, name-free serialization of a compiled
declaration's kernel `Expr`, together with every local declaration it uses.

  lake exe kernel-hash [--type] [--axioms default|constructive] [--path DIR]...
                       <Module> <Decl> | sha256sum

`--axioms constructive` rejects proofs that depend on `Classical.choice`
(exit 3); the default profile allows `propext`, `Classical.choice` and
`Quot.sound`. The printed serialization does not depend on the profile.

See PGKernel.lean for the serialization and trust policy (shared with
check-statement).
-/
import PGKernel

open Lean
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
  let sysroot ← findSysroot
  initSearchPath sysroot args.paths.toList
  -- `loadExts := false` and no `enableInitializersExecution`: no imported code runs.
  let env ← try
      importModules #[{ module := modName }] {} (loadExts := false)
    catch e => return (← fail 2 s!"cannot import {modName}: {e}")
  let some cinfo := env.find? declName
    | fail 2 s!"declaration {declName} not found in {modName}"
  unless declInModule env modName declName do
    return (← fail 2 s!"declaration {declName} does not live in module {modName}")
  let trusted ← trustedModules args.paths.toList env
  let value ← match cinfo with
    | .thmInfo v => pure v.value
    | .defnInfo v => pure v.value
    | _ => return (← fail 2 s!"declaration {declName} is not a theorem or definition")
  let closure ← match reachable env #[declName] with
    | .ok c => pure c
    | .error e => return (← fail 3 s!"declaration {declName}: {e}")
  if let some why := policyViolation env trusted closure args.axioms then
    return (← fail 3 s!"declaration {declName} {why}")
  let target := if args.printType then cinfo.type else value
  match render env trusted cinfo target with
  | some out => IO.print out; return 0
  | none => return (← fail 3 s!"declaration {declName} exceeds serialization limits")
