#!/usr/bin/env bash
# CheckStatement self-test. A proof whose type is defeq to the pinned statement
# is accepted (and its type hash equals kernel-hash --type), a different type
# is rejected with exit 3, reduction mode peels exactly the named hypotheses
# and rejects swapped ones and vacuous ones (self-assuming, False, duplicate),
# and the trust policy still applies.
set -euo pipefail
cd "$(dirname "$0")/.."

lake build check-statement PGStmtFixtures >/dev/null

fail() { echo "FAIL: $*" >&2; exit 1; }

# Plain mode: matching type accepted; the printed type form is the pinned
# statement's canonical serialization, identical to kernel-hash on the
# statement definition's value.
out=$(lake exe check-statement PGStmtFixtures.S1 S1_target PGStmtFixtures.P1 S1 --what type)
want=$(lake exe kernel-hash PGStmtFixtures.S1 S1_target)
[ "$out" = "$want" ] || fail "check-statement --what type differs from kernel-hash on the statement value"
a=$(printf '%s' "$out" | sha256sum | cut -d' ' -f1)
b=$(lake exe kernel-hash PGStmtFixtures.S1 S1_target | sha256sum | cut -d' ' -f1)
[ "$a" = "$b" ] || fail "type hash mismatch"
echo "ok matching proof accepted, type hash ${a:0:16} == kernel-hash of the statement"

k=$(lake exe check-statement PGStmtFixtures.S1 S1_target PGStmtFixtures.P1 S1 | sha256sum | cut -d' ' -f1)
kw=$(lake exe kernel-hash PGStmtFixtures.P1 S1 | sha256sum | cut -d' ' -f1)
[ "$k" = "$kw" ] || fail "kernel hash mismatch vs kernel-hash"
echo "ok kernel hash ${k:0:16} == kernel-hash"

# Plain mode: different type rejected with exit 3.
set +e
err=$(lake exe check-statement PGStmtFixtures.S1 S1_target PGStmtFixtures.P2 wrong 2>&1 >/dev/null)
rc=$?
set -e
[ "$rc" -eq 3 ] || fail "mismatched type not rejected (exit $rc, want 3)"
echo "ok mismatched type rejected (exit 3): ${err#check-statement: }"

# Reduction mode: H1,H2 peeled, remaining target matches.
lake exe check-statement --mode reduction --hypotheses H1,H2 \
  PGStmtFixtures.S1 S1_target PGStmtFixtures.R1 main >/dev/null \
  || fail "valid reduction rejected"
echo "ok reduction H1→H2→target accepted"

# Reduction mode: swapped hypotheses rejected with exit 3.
set +e
err=$(lake exe check-statement --mode reduction --hypotheses H1,H2 \
  PGStmtFixtures.S1 S1_target PGStmtFixtures.R2 main 2>&1 >/dev/null)
rc=$?
set -e
[ "$rc" -eq 3 ] || fail "swapped hypotheses not rejected (exit $rc, want 3)"
case "$err" in *"binder domain is not hypothesis"*) ;; *) fail "swap rejection was not the binder check: $err";; esac
echo "ok swapped-hypothesis reduction rejected (exit 3): ${err#check-statement: }"

# Trust policy: a sorry-backed proof of the right type is rejected with exit 3.
set +e
err=$(lake exe check-statement PGStmtFixtures.S1 S1_target PGStmtFixtures.PSorry S1 2>&1 >/dev/null)
rc=$?
set -e
[ "$rc" -eq 3 ] || fail "sorry proof not rejected (exit $rc, want 3)"
case "$err" in *"non-standard axiom"*) ;; *) fail "sorry rejection was not the trust policy: $err";; esac
echo "ok sorry-backed proof rejected by the trust policy (exit 3): ${err#check-statement: }"

# Declaration-module binding: the proof module's own S2_target must not
# substitute for a statement module that does not define it.
set +e
err=$(lake exe check-statement PGStmtFixtures.S2 S2_target PGStmtFixtures.P3 S2 2>&1 >/dev/null)
rc=$?
set -e
[ "$rc" -eq 2 ] || fail "statement-module mismatch not rejected (exit $rc, want 2)"
echo "ok statement-module mismatch rejected (exit 2): ${err#check-statement: }"

# Reduction hypotheses must be definitions into Prop, not Type.
set +e
err=$(lake exe check-statement --mode reduction --hypotheses HT \
  PGStmtFixtures.S1 S1_target PGStmtFixtures.R3 main 2>&1 >/dev/null)
rc=$?
set -e
[ "$rc" -eq 3 ] || fail "Type-valued hypothesis not rejected (exit $rc, want 3)"
echo "ok Type-valued hypothesis rejected (exit 3): ${err#check-statement: }"

# Reduction mode: vacuous hypotheses are rejected with exit 3 and a specific
# reason. Args: hypotheses, proof module, proof decl, expected message.
reject_vacuous() {
  local hyps=$1 mod=$2 decl=$3 want=$4 err rc
  set +e
  err=$(lake exe check-statement --mode reduction --hypotheses "$hyps" \
    PGStmtFixtures.S1 S1_target "PGStmtFixtures.$mod" "$decl" 2>&1 >/dev/null)
  rc=$?
  set -e
  [ "$rc" -eq 3 ] || fail "$mod.$decl --hypotheses $hyps not rejected (exit $rc, want 3)"
  case "$err" in *"$want"*) ;; *) fail "$mod.$decl rejected for the wrong reason: $err";; esac
  echo "ok $mod.$decl rejected (exit 3): ${err#check-statement: }"
}

# Self-assuming: the hypothesis is the parent target, directly or behind
# let / have / ascription wrappers.
reject_vacuous H R4 main "defeq to the parent target"
reject_vacuous HLet R4 mainLet "defeq to the parent target"
reject_vacuous HHave R4 mainHave "defeq to the parent target"
reject_vacuous HAsc R4 mainAsc "defeq to the parent target"
# Vacuous: the hypothesis is False.
reject_vacuous H R5 main "defeq to False"
# Duplicate: two names for one proposition, and one name listed twice.
reject_vacuous H1,H2 R6 main "are defeq (duplicate reduction step)"
reject_vacuous H1,H1 R6 mainRepeat "listed more than once"

# Axiom profiles: a proof of S1_target through excluded middle is accepted by
# default and rejected under --axioms constructive; a choice-free proof is
# accepted under both with the same type hash.
lake exe check-statement PGStmtFixtures.S1 S1_target PGStmtFixtures.PChoice S1 >/dev/null \
  || fail "classical proof rejected under the default profile"
echo "ok classical proof accepted under the default profile"
set +e
err=$(lake exe check-statement --axioms constructive PGStmtFixtures.S1 S1_target PGStmtFixtures.PChoice S1 2>&1 >/dev/null)
rc=$?
set -e
[ "$rc" -eq 3 ] || fail "classical proof not rejected under --axioms constructive (exit $rc, want 3)"
case "$err" in *"Classical.choice"*) ;; *) fail "classical proof rejected for the wrong reason: $err";; esac
echo "ok classical proof rejected under --axioms constructive (exit 3): ${err#check-statement: }"
c=$(lake exe check-statement --axioms constructive PGStmtFixtures.S1 S1_target PGStmtFixtures.P1 S1 --what type \
  | sha256sum | cut -d' ' -f1)
[ "$c" = "$a" ] || fail "type hash depends on the axiom profile"
echo "ok choice-free proof accepted under --axioms constructive, type hash unchanged"
