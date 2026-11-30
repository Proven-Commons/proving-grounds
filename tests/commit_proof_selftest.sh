#!/usr/bin/env bash
# commit_proof.sh --dry-run self-test: the printed commitment must equal H
# recomputed from the printed nonce, two runs must use different nonces, the
# issue number must come from config (2) unless overridden, and a source that
# runs code at compile time must be refused.
set -euo pipefail
cd "$(dirname "$0")/.."

fixture=tests/fixtures/PGFixtures/AlphaA.lean
fail() { echo "FAIL: $*" >&2; exit 1; }
field() { sed -n "s/^$1: *\([^ ]*\).*/\1/p"; }

out1=$(tools/commit_proof.sh --dry-run --problem-id oeis_A1 --handle Abu-Aska --file "$fixture")
out2=$(tools/commit_proof.sh --dry-run --problem-id oeis_A1 --handle Abu-Aska --file "$fixture")
nonce1=$(field nonce <<<"$out1")
nonce2=$(field nonce <<<"$out2")
body=$(field commitment <<<"$out1")

[[ $nonce1 =~ ^[0-9a-f]{32}$ ]] || fail "bad nonce: $nonce1"
[ "$nonce1" != "$nonce2" ] || fail "nonce repeated"
want=$(python3 -I -B scripts/verify_attribution.py hash-commitment \
  --problem-id oeis_A1 --handle abu-aska --nonce "$nonce1" --file "$fixture")
[ "$body" = "commit:oeis_A1:$want" ] || fail "commitment $body != commit:oeis_A1:$want"
grep -q '^dry run: would run: gh issue comment 2 ' <<<"$out1" || fail "dry run did not target issue 2"
out3=$(COMMITMENTS_ISSUE=9 tools/commit_proof.sh --dry-run --problem-id oeis_A1 --handle a --file "$fixture")
grep -q '^dry run: would run: gh issue comment 9 ' <<<"$out3" || fail "COMMITMENTS_ISSUE ignored"
out4=$(tools/commit_proof.sh --dry-run --issue 5 --problem-id oeis_A1 --handle a --file "$fixture")
grep -q '^dry run: would run: gh issue comment 5 ' <<<"$out4" || fail "--issue ignored"
if tools/commit_proof.sh --dry-run --problem-id oeis_A1 --handle a \
    --file tests/fixtures/PGFixtures/PInit.lean >/dev/null 2>&1; then
  fail "committed to a source that runs code at compile time"
fi
echo "ok commit_proof dry run: $body"
