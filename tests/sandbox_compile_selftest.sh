#!/usr/bin/env bash
# Self-test for tools/sandbox_compile.sh. Needs Lean (via elan) on PATH.
# Each payload in tests/sandbox/ is first compiled without the sandbox to show
# the attack works, then through the sandbox to show it does not.
set -euo pipefail
cd "$(dirname "$0")/.."
repo=$PWD
compile="$repo/tools/sandbox_compile.sh"
work=$(mktemp -d /tmp/pg-sandbox-selftest.XXXXXX)
trap 'rm -rf "$work"' EXIT
fail=0
pass() { echo "PASS $*"; }
bad() { echo "FAIL $*"; fail=1; }

# Fresh directory holding one payload, the toolchain file and a decoy olean.
setup() {
  local dir="$work/$1"
  rm -rf "$dir"
  mkdir -p "$dir"
  cp "$repo/lean-toolchain" "$dir/"
  cp "$repo/tests/sandbox/$2.lean" "$dir/"
  echo ATTACKER > "$dir/attacker.olean"
  echo "$dir"
}
plain_compile() { (cd "$1" && lake env lean --root="$1" -o "$1/$2.olean" "$1/$2.lean" >/dev/null); }

# 1. Normal compile: olean exists and the printed hash matches it.
d=$(setup normal pSwap)
sed -i '/^#eval/,/^$/d' "$d/pSwap.lean"
out=$("$compile" "$d" pSwap)
if [[ $out =~ ^[0-9a-f]{64}$ ]] && [ "$out" = "$(sha256sum "$d/pSwap.olean" | cut -d' ' -f1)" ] \
   && [ "$out" = "$(cat "$d/pSwap.olean.sha256")" ]; then
  pass "normal compile: olean hash $out"
else
  bad "normal compile: output '$out'"
fi

# 2. Swap attack with a detached setsid process.
for payload in pSwap pBypassSwap; do
  d=$(setup "ctl-$payload" "$payload")
  plain_compile "$d" "$payload"
  sleep 3
  if [ -e "$d/swapper-ran" ]; then
    pass "control $payload: unsandboxed swapper ran"
  else
    bad "control $payload: swapper did not run without the sandbox"
  fi
  d=$(setup "sbx-$payload" "$payload")
  out=$("$compile" "$d" "$payload")
  sleep 3
  now=$(sha256sum "$d/$payload.olean" | cut -d' ' -f1)
  if [ ! -e "$d/swapper-ran" ] && [ "$now" = "$out" ] && head -c 6 "$d/$payload.olean" | grep -q olean; then
    pass "sandbox $payload: swapper killed, olean unchanged after wait"
  else
    bad "sandbox $payload: olean changed or swapper ran"
  fi
done

# 3. Network: only lo is visible and outbound HTTPS fails.
d=$(setup net pNet)
"$compile" "$d" pNet >/dev/null
ifaces=$(tail -n +3 "$d/net.txt" | cut -d: -f1 | tr -d ' ' | tr '\n' ' ')
result=$(cat "$d/curl.txt")
if [ "$ifaces" = "lo " ] && [ "$result" != NET-OK ]; then
  pass "network: interfaces '$ifaces', https probe $result"
else
  bad "network: interfaces '$ifaces', https probe $result"
fi
link=$(cat "$d/link.txt")
if [ "$(wc -l < "$d/link.txt")" -eq 1 ] && [[ $link == "1: lo: "*"state DOWN"* ]]; then
  pass "network: ip link shows only lo, state DOWN"
else
  bad "network: ip link shows: $link"
fi

# 4. Environment and filesystem: no tokens or workflow variables, the
# command-file directory (parent of GITHUB_OUTPUT) is covered, $HOME is
# read-only, and the payload cannot undo that or use sudo.
hidden=/tmp/pg-sandbox-selftest-hide
rm -rf "$hidden"
mkdir -p "$hidden"
echo secret > "$hidden/secret"
: > "$hidden/set_output"
d=$(setup ctl-hide pHide)
plain_compile "$d" pHide
if grep -q '^secret$' "$d/hide.txt" && grep -q forged "$hidden/set_output"; then
  pass "control pHide: unsandboxed payload read and wrote the hidden dir"
  rm -f "$HOME/pg-sandbox-selftest-probe"
else
  bad "control pHide: payload could not reach $hidden without the sandbox"
fi
: > "$hidden/set_output"
d=$(setup sbx-hide pHide)
GITHUB_OUTPUT="$hidden/set_output" GITHUB_TOKEN=fake-token ACTIONS_RUNTIME_TOKEN=fake-token \
  RUNNER_TEMP="$work" GH_TOKEN=fake-token "$compile" "$d" pHide >/dev/null
expected=$(printf '%s\n' NO-READ NO-WRITE NO-UMOUNT NO-HOME-WRITE NO-SUDO)
if [ "$(cat "$d/hide.txt")" = "$expected" ] && [ ! -s "$hidden/set_output" ] \
   && [ ! -e "$HOME/pg-sandbox-selftest-probe" ]; then
  pass "hidden dir: payload could not read, write or unmount it; HOME read-only; sudo refused"
else
  bad "hidden dir: payload saw: $(tr '\n' ' ' < "$d/hide.txt")"
fi
if grep -Eq '^(GITHUB_|ACTIONS_|RUNNER_|GH_TOKEN)' "$d/env.txt"; then
  bad "environment: workflow variables reached the payload"
else
  pass "environment: no GITHUB_*, ACTIONS_*, RUNNER_* or GH_TOKEN in the payload"
fi
rm -rf "$hidden"

# 5. The review's check-source bypass is refused before compiling.
for payload in pBypass pBypassSwap; do
  set +e
  msg=$(python3 -I -B scripts/verify_attribution.py check-source --file "tests/sandbox/$payload.lean" 2>&1)
  rc=$?
  set -e
  if [ "$rc" -eq 2 ] && [[ $msg == *"refused before compiling: interpolated string"* ]]; then
    pass "check-source refuses $payload.lean: ${msg#*compiling: }"
  else
    bad "check-source $payload.lean: exit $rc: $msg"
  fi
done
if python3 -I -B scripts/verify_attribution.py check-source --file tests/fixtures/PGFixtures/AlphaA.lean >/dev/null; then
  pass "check-source accepts AlphaA.lean"
else
  bad "check-source refused AlphaA.lean"
fi

# 6. Fail closed: with no way to isolate, nothing is compiled.
d=$(setup closed pSwap)
mkdir -p "$work/fakebin"
printf '#!/bin/sh\nexit 1\n' > "$work/fakebin/unshare"
printf '#!/bin/sh\nexit 1\n' > "$work/fakebin/sudo"
chmod +x "$work/fakebin/unshare" "$work/fakebin/sudo"
set +e
PATH="$work/fakebin:$PATH" "$compile" "$d" pSwap >/dev/null 2>&1
rc=$?
set -e
if [ "$rc" -eq 3 ] && [ ! -e "$d/pSwap.olean" ]; then
  pass "fail closed: exit 3 and no olean without isolation"
else
  bad "fail closed: exit $rc"
fi

exit "$fail"
