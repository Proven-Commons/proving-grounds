#!/usr/bin/env bash
# commit_proof.sh --dry-run self-test: the printed commitment must equal H
# recomputed from the printed nonce, and two runs must use different nonces.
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
grep -q '^dry run: would run: gh issue comment 1 ' <<<"$out1" || fail "dry run did not stop before gh"
echo "ok commit_proof dry run: $body"
