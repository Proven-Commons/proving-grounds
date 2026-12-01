#!/usr/bin/env bash
# Pinned-statement self-test.
#
# For every problem pinned in the registry (verification.mode =
# pinned-statement): the statement compiles, and its kexpr-v3 type hash equals
# the registry's verification.type_sha256 byte for byte under both
# `--axioms default` and `--axioms constructive`, both for the lake-built
# PGStatements.<id> module and for a standalone compile as Stmt_<id> (the
# module name verify-problem uses).
#
# For each statement with fixtures (tests/fixtures/PGStmtFixtures/Pin*.lean):
# an independently restated target is accepted by check-statement (reduction
# mode, both profiles, same type hash), a sorry proof of it is rejected by the
# trust policy, and bogus proofs (True, the negation, a wrong constant) are
# rejected by the defeq check.
set -euo pipefail
cd "$(dirname "$0")/.."

fail() { echo "FAIL: $*" >&2; exit 1; }

lake build kernel-hash check-statement PGStatements PGStmtFixtures >/dev/null

pins=$(python3 -I -B -c '
import json, pathlib
for p in sorted(pathlib.Path("problems").glob("*.json")):
    if p.name in {"index.json", "sources.lock.json", "schema.json"}:
        continue
    v = json.loads(p.read_text(encoding="utf-8"))["verification"]
    if v["mode"] == "pinned-statement":
        print(p.stem, v["type_sha256"])
')
[ -n "$pins" ] || fail "no pinned statements in the registry"

tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT

while read -r pid want; do
  for ax in default constructive; do
    got=$(lake exe kernel-hash --axioms "$ax" "PGStatements.$pid" "${pid}_target" | sha256sum | cut -d' ' -f1)
    [ "$got" = "$want" ] || fail "$pid ($ax): kernel-hash $got != pinned $want"
  done
  # Standalone compile, as verify-problem does (module Stmt_<id>).
  cp "statements/PGStatements/$pid.lean" "$tmp/Stmt_$pid.lean"
  (cd "$tmp" && lake --dir "$OLDPWD" env lean -o "Stmt_$pid.olean" "Stmt_$pid.lean" >/dev/null) \
    || fail "$pid: standalone compile failed"
  for ax in default constructive; do
    got=$(lake exe kernel-hash --axioms "$ax" --path "$tmp" "Stmt_$pid" "${pid}_target" | sha256sum | cut -d' ' -f1)
    [ "$got" = "$want" ] || fail "$pid ($ax): standalone kernel-hash $got != pinned $want"
  done
  echo "ok $pid type_sha256 ${want:0:16} matches (default, constructive, standalone)"
done <<< "$pins"

pinned_hash() { printf '%s\n' "$pins" | awk -v p="$1" '$1 == p { print $2 }'; }

# reject <stmt pid> <fixture module> <decl> <expected message>
reject() {
  local pid=$1 mod=$2 decl=$3 msg=$4 err rc
  set +e
  err=$(lake exe check-statement "PGStatements.$pid" "${pid}_target" "PGStmtFixtures.$mod" "$decl" 2>&1 >/dev/null)
  rc=$?
  set -e
  [ "$rc" -eq 3 ] || fail "$mod.$decl not rejected against $pid (exit $rc, want 3)"
  case "$err" in *"$msg"*) ;; *) fail "$mod.$decl rejected for the wrong reason: $err";; esac
  echo "ok $mod.$decl rejected (exit 3): ${err#check-statement: }"
}

# check_fixtures <pid> <fixture module> <decl prefix>
check_fixtures() {
  local pid=$1 mod=$2 pre=$3 want got ax
  want=$(pinned_hash "$pid")
  [ -n "$want" ] || fail "$pid is not pinned in the registry"
  for ax in default constructive; do
    got=$(lake exe check-statement --axioms "$ax" --mode reduction --hypotheses "${pre}_H" --what type \
      "PGStatements.$pid" "${pid}_target" "PGStmtFixtures.$mod" "${pre}_main" | sha256sum | cut -d' ' -f1) \
      || fail "$mod.${pre}_main rejected under --axioms $ax"
    [ "$got" = "$want" ] || fail "$pid ($ax): check-statement type hash $got != pinned $want"
  done
  echo "ok $mod restated target accepted (reduction, both profiles), type hash matches the pin"
  reject "$pid" "$mod" "${pre}_sorry" "non-standard axiom"
  reject "$pid" "$mod" "${pre}_true" "not defeq to the pinned statement"
  reject "$pid" "$mod" "${pre}_neg" "not defeq to the pinned statement"
  reject "$pid" "$mod" "${pre}_const" "not defeq to the pinned statement"
}

check_fixtures uma_goldbach_conjecture PinGoldbach gb
check_fixtures uma_twin_prime_conjecture PinTwinPrime tp
check_fixtures uma_legendre_conjecture PinLegendre lg

echo "pinned statements self-test passed"
