#!/usr/bin/env bash
# KernelHash self-test. Alpha-equivalent proofs hash equal, different proofs
# (including different helper-lemma proofs) hash differently, every trust-policy
# violation exits 3, and importing a module never runs its initializers.
set -euo pipefail
cd "$(dirname "$0")/.."

lake build kernel-hash PGFixtures >/dev/null

khash() { lake exe kernel-hash "$@" | sha256sum | cut -d' ' -f1; }
fail() { echo "FAIL: $*" >&2; exit 1; }
same() { [ "$2" = "$3" ] || fail "$1: $2 vs $3"; echo "ok $1: ${2:0:16}"; }
differ() { [ "$2" != "$3" ] || fail "$1: both $2"; echo "ok $1: ${2:0:16} != ${3:0:16}"; }

a=$(khash PGFixtures.AlphaA PGFixture.target)
same "alpha-equivalent proofs" "$a" "$(khash PGFixtures.AlphaB PGFixture.target)"
differ "structurally different proof" "$a" "$(khash PGFixtures.Different PGFixture.target)"
same "universe-renamed proofs" "$(khash PGFixtures.AlphaA PGFixture.univ)" \
  "$(khash PGFixtures.AlphaB PGFixture.univ)"
same "same statement type" "$(khash --type PGFixtures.AlphaA PGFixture.target)" \
  "$(khash --type PGFixtures.Different PGFixture.target)"

ha=$(khash PGFixtures.PHelperA PGFixture.target)
differ "different local helper proofs" "$ha" "$(khash PGFixtures.PHelperB PGFixture.target)"
same "renamed local helper" "$ha" "$(khash PGFixtures.PHelperRenamed PGFixture.target)"
differ "helper vs inline proof" "$ha" "$a"

for m in Sorry SorryDef PAxiom PFalse PNative PUnsafe PPartial; do
  set +e
  err=$(lake exe kernel-hash "PGFixtures.$m" PGFixture.target 2>&1 >/dev/null)
  rc=$?
  set -e
  [ "$rc" -eq 3 ] || fail "$m not rejected (exit $rc, want 3)"
  echo "ok $m rejected (exit 3): ${err#kernel-hash: }"
done

marker=kernel-hash-init-ran.marker
rm -f "$marker"
khash PGFixtures.PInit PGFixture.target >/dev/null
[ ! -e "$marker" ] || { rm -f "$marker"; fail "importing PInit ran its initializer"; }
echo "ok PInit imported without running its initializer"
