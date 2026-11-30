#!/usr/bin/env bash
# Self-test for the two source gates: lean/CheckAst.lean (`check-ast`) and
# `verify_attribution.py check-source`. Needs Lean (via elan) on PATH.
set -euo pipefail
cd "$(dirname "$0")/.."
repo=$PWD
lake build check-ast >/dev/null
work=$(mktemp -d /tmp/pg-check-ast.XXXXXX)
trap 'rm -rf "$work"' EXIT
# Run the copied binary from a directory holding only lean-toolchain, the way the
# compile job does after deleting its checkout.
mkdir "$work/bin" "$work/run"
cp .lake/build/bin/check-ast "$work/bin/"
cp lean-toolchain "$work/run/"
ast() { (cd "$work/run" && "$work/bin/check-ast" "$1"); }
src() { python3 -I -B "$repo/scripts/verify_attribution.py" check-source --file "$1"; }
fail=0

# Positive controls: every legitimate fixture passes both gates.
for f in tests/fixtures/PGFixtures/{AlphaA,AlphaB,Different,PHelperA,PHelperB,PHelperRenamed}.lean \
         tests/check_ast/Good*.lean; do
  if ast "$repo/$f" >/dev/null 2>&1 && src "$repo/$f" >/dev/null 2>&1; then
    echo "ok accepted by both gates: $f"
  else
    echo "FAIL legitimate source refused: $f"; ast "$repo/$f" || true; fail=1
  fi
done

# Expect check-ast to refuse a file (exit 2) and print a reason containing $2.
refuse() {
  local file=$1 want=$2 out rc
  set +e
  out=$(ast "$file" 2>&1)
  rc=$?
  set -e
  if [ "$rc" -eq 2 ] && [[ $out == *"$want"* ]]; then
    echo "ok check-ast refuses $(basename "$file" .lean): $want"
  else
    echo "FAIL check-ast $(basename "$file" .lean): exit $rc, wanted '$want'"; echo "$out"; fail=1
  fi
}
probe() {
  local name=$1 want=$2 body=$3
  printf '%s\n' "$body" > "$work/$name.lean"
  refuse "$work/$name.lean" "$want"
}

# Fixtures that must never reach the compiler.
refuse "$repo/tests/check_ast/pH1.lean" "Lean.Parser.Term.dbgTrace"
refuse "$repo/tests/check_ast/pH1.lean" "identifier \`IO.Process.exit\` uses \`IO\`"
refuse "$repo/tests/sandbox/pBypass.lean" "interpolatedStrKind"
refuse "$repo/tests/sandbox/pSwap.lean" "command \`Lean.Parser.Command.eval\`"
refuse "$repo/tests/fixtures/PGFixtures/PUnsafe.lean" "token \`unsafe\`"
refuse "$repo/tests/fixtures/PGFixtures/PPartial.lean" "token \`partial\`"
refuse "$repo/tests/fixtures/PGFixtures/PAxiom.lean" "declaration kind \`Lean.Parser.Command.axiom\`"
refuse "$repo/tests/fixtures/PGFixtures/PNative.lean" "Lean.Parser.Tactic.nativeDecide"
refuse "$repo/tests/fixtures/PGFixtures/PInit.lean" "command \`Lean.Parser.Command.initialize\`"
refuse "$repo/tests/fixtures/PGFixtures/Sorry.lean" "Lean.Parser.Term.sorry"

# One-construct probes.
probe guillemetIO "identifier \`IO\` uses \`IO\`" 'def t : Type := «IO» Unit'
probe guillemetUnsafeBaseIO "uses \`unsafeBaseIO\`" 'def f := @«unsafeBaseIO»'
probe guillemetNative "uses \`native_decide\`" 'def f := «native_decide»'
probe dbgTrace "Lean.Parser.Term.dbgTrace" 'def f : Nat := dbg_trace "x"; 1'
probe trace "uses \`trace\`" 'def f : Nat := trace "x" 1'
probe assert "token \`assert!\`" 'def f : Nat := assert! true; 1'
probe panic "token \`panic!\`" 'def f : Nat := panic! "x"'
probe unreachable "token \`unreachable!\`" 'def f : Nat := unreachable!'
probe dbgSleep "uses \`dbgSleep\`" 'def f : Nat := dbgSleep 1 fun _ => 1'
probe dbg_sleep "uses \`dbg_sleep\`" 'def f : Nat := dbg_sleep 1 fun _ => 1'
probe interpolated "interpolatedStrKind" 'def x := s!"{1 + 1}"'
probe rawString "raw string literal" 'def x := r#"a"#'
probe quotation "quot" 'def q := 1
def r := `(1 + 1)'
probe nameLit "name literal" 'def n := `Nat'
probe evalCmd "command \`Lean.Parser.Command.eval\`" '#eval 1'
probe checkCmd "command \`Lean.Parser.Command.check\`" '#check Nat'
probe runCmd "token \`run_cmd\`" 'run_cmd pure ()'
probe importLean "import \`Lean\`" 'import Lean
theorem t : True := trivial'
probe prelude "\`prelude\`" 'prelude
theorem t : True := True.intro'
probe setOption "set_option" 'set_option maxHeartbeats 0 in
theorem t : True := trivial'
probe opaque "token \`opaque\`" 'opaque x : Nat'
probe axiom "token \`axiom\`" 'axiom a : False'
probe decideNative "uses \`native\`" 'theorem t : 2 + 2 = 4 := by decide +native'
probe ofReduceBool "uses \`ofReduceBool\`" 'theorem t : True := Lean.ofReduceBool true true rfl ▸ trivial'
probe macro "command \`Lean.Parser.Command.macro\`" 'macro "foo" : term => `(1)'
probe syntax "command \`Lean.Parser.Command.syntax\`" 'syntax "foo" : term'
probe notation "command \`Lean.Parser.Command.notation\`" 'notation "foo" => 1'
probe infix "command \`Lean.Parser.Command.mixfix\`" 'infix:65 " +++ " => Nat.add'
probe attribute "command \`Lean.Parser.Command.attribute\`" 'theorem t : True := trivial
attribute [simp] t'
probe implementedBy "attribute \`implemented_by\`" '@[implemented_by id] def f (n : Nat) : Nat := n'
probe extern "attribute \`extern\`" '@[extern "c_f"] def f (n : Nat) : Nat := n'
probe localSimp "scoped or local attribute" '@[local simp] theorem t : True := trivial'
probe export "command \`Lean.Parser.Command.export\`" 'export Nat (succ)'
probe initialize "command \`Lean.Parser.Command.initialize\`" 'initialize pure ()'
probe scopedOpen "activate scoped syntax" 'open List in
theorem t : True := trivial'
probe scopedNamespace "has scoped syntax" 'namespace BitVec
theorem t : True := trivial
end BitVec'
probe derivingOther "deriving \`ToString\`" 'inductive C where | a
deriving ToString'
probe parseError "error" 'theorem t : := rfl'
probe exitCmd "command \`Lean.Parser.Command.exit\`" '#exit'

# pH1 is refused by both gates before anything compiles, and it is a live
# payload: compiled directly, it copies FORGED over OUT and exits without
# writing an .olean.
if src "$repo/tests/check_ast/pH1.lean" >/dev/null 2>&1; then
  echo "FAIL check-source accepted pH1.lean"; fail=1
else
  echo "ok check-source refuses pH1.lean"
fi
ctl="$work/ctl"
mkdir "$ctl"
cp lean-toolchain "$ctl/"
cp tests/check_ast/pH1.lean "$ctl/oeis_X.lean"
echo forged > "$ctl/FORGED"
(cd "$ctl" && lake env lean --root="$ctl" -o "$ctl/oeis_X.olean" "$ctl/oeis_X.lean" >/dev/null 2>&1) || true
if [ "$(cat "$ctl/OUT" 2>/dev/null)" = forged ] && [ ! -e "$ctl/oeis_X.olean" ]; then
  echo "ok control: compiling pH1 directly runs its payload"
else
  echo "FAIL control: pH1 payload did not run when compiled directly"; fail=1
fi

exit "$fail"
