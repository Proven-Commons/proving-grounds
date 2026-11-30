#!/usr/bin/env bash
# KernelHash self-test: alpha-equivalent fixtures hash equal, a different proof
# hashes differently, and a proof that reaches sorryAx is rejected.
set -euo pipefail
cd "$(dirname "$0")/.."

lake build kernel-hash PGFixtures >/dev/null

khash() { lake exe kernel-hash "$@" | sha256sum | cut -d' ' -f1; }
fail() { echo "FAIL: $*" >&2; exit 1; }

a=$(khash PGFixtures.AlphaA PGFixture.target)
b=$(khash PGFixtures.AlphaB PGFixture.target)
d=$(khash PGFixtures.Different PGFixture.target)
[ "$a" = "$b" ] || fail "alpha-equivalent proofs differ: $a vs $b"
[ "$a" != "$d" ] || fail "structurally different proof hashed equal: $a"
echo "ok alpha-equivalent proofs: $a"
echo "ok different proof:         $d"

ua=$(khash PGFixtures.AlphaA PGFixture.univ)
ub=$(khash PGFixtures.AlphaB PGFixture.univ)
[ "$ua" = "$ub" ] || fail "universe-renamed proofs differ: $ua vs $ub"
echo "ok universe-renamed proofs: $ua"

ta=$(khash --type PGFixtures.AlphaA PGFixture.target)
td=$(khash --type PGFixtures.Different PGFixture.target)
[ "$ta" = "$td" ] || fail "same statement hashed differently: $ta vs $td"
echo "ok same statement type:     $ta"

set +e
lake exe kernel-hash PGFixtures.Sorry PGFixture.target >/dev/null 2>&1
rc=$?
set -e
[ "$rc" -eq 3 ] || fail "sorry proof not rejected (exit $rc, want 3)"
echo "ok sorry rejected (exit 3)"
