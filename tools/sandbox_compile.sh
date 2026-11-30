#!/usr/bin/env bash
# Compile one untrusted Lean file with no network and no surviving processes.
#
#   tools/sandbox_compile.sh <sandbox-dir> <module>
#
# <sandbox-dir> must hold <module>.lean and lean-toolchain. The compile runs in
# new network, PID and mount namespaces: only a down loopback interface exists,
# and when the compiler exits the kernel kills every process it left behind.
# The environment is reduced to PATH, HOME and LANG. Inside the mount namespace
# $HOME (and any dir in the colon-separated SANDBOX_READONLY) is read-only, and an
# empty read-only tmpfs covers the Actions command-file directory (the parent of
# $GITHUB_OUTPUT and friends), $GITHUB_WORKSPACE and any dir in SANDBOX_HIDE.
# Lean runs with no capabilities and no_new_privs set, so it cannot undo those
# mounts or gain root through sudo. The sandbox dir must lie outside all of them.
# Once the namespace is gone this script hashes <module>.olean, writes
# <module>.olean.sha256 next to it, and prints the hash as its only stdout line
# (compiler output goes to stderr).
#
# Isolation comes from unprivileged user namespaces when the kernel allows them,
# otherwise from `sudo -n` (GitHub-hosted Ubuntu runners), dropping back to the
# calling user before running Lean. If neither works the script fails without
# compiling. SANDBOX_COMPILE_MODE=userns or sudo forces one method (for tests).
#
# Exit codes: 0 ok, 1 usage, 3 no isolation available, 4 compile failed
# (including a failed mount or a visible network interface).
set -euo pipefail

usage() { awk 'NR > 1 && /^#/ { sub(/^# ?/, ""); print; next } NR > 1 { exit }' "$0" >&2; exit 1; }
[ $# -eq 2 ] || usage
sandbox=$1
module=$2
[[ $module =~ ^[A-Za-z][A-Za-z0-9_]{0,127}$ ]] || { echo "sandbox_compile: invalid module: $module" >&2; exit 1; }
[[ $sandbox = /* ]] || { echo "sandbox_compile: sandbox dir must be absolute" >&2; exit 1; }
if [ ! -f "$sandbox/$module.lean" ] || [ ! -f "$sandbox/lean-toolchain" ]; then
  echo "sandbox_compile: $sandbox needs $module.lean and lean-toolchain" >&2
  exit 1
fi
olean="$sandbox/$module.olean"
rm -f "$olean" "$olean.sha256"

# Runs inside the namespaces: refuse to continue if any interface other than
# `lo` exists, then compile. Expanded by the inner shell, not here.
# shellcheck disable=SC2016
inner='set -eu
ifaces=$(tail -n +3 /proc/net/dev | cut -d: -f1 | tr -d " " | sort -u | tr "\n" " ")
[ "$ifaces" = "lo " ] || { echo "sandbox_compile: network not isolated: $ifaces" >&2; exit 97; }
cd "$1"
exec lake env lean --root="$1" -o "$1/$2.olean" "$1/$2.lean"'

sandbox=$(realpath -e -- "$sandbox")
# Directories to cover with an empty tmpfs (hide) or to make read-only (ro)
# inside the mount namespace.
hide=()
ro=()
add_dir() {
  local list=$1 d h
  d=$(realpath -e -- "$2" 2>/dev/null) || return 0
  [ -d "$d" ] || return 0
  case "$sandbox/" in "$d"/*) echo "sandbox_compile: sandbox is inside $list dir $d" >&2; exit 1 ;; esac
  if [ "$list" = hide ]; then
    for h in "${hide[@]}"; do [ "$h" = "$d" ] && return 0; done
    hide+=("$d")
  else
    ro+=("$d")
  fi
}
add_hide() { add_dir hide "$1"; }
for v in GITHUB_OUTPUT GITHUB_ENV GITHUB_PATH GITHUB_STEP_SUMMARY GITHUB_STATE; do
  [ -n "${!v:-}" ] && add_hide "$(dirname -- "${!v}")"
done
[ -n "${GITHUB_WORKSPACE:-}" ] && add_hide "$GITHUB_WORKSPACE"
if [ -n "${SANDBOX_HIDE:-}" ]; then
  IFS=: read -r -a extra <<<"$SANDBOX_HIDE"
  for d in "${extra[@]}"; do add_hide "$d"; done
fi
add_dir ro "$HOME"
if [ -n "${SANDBOX_READONLY:-}" ]; then
  IFS=: read -r -a extra <<<"$SANDBOX_READONLY"
  for d in "${extra[@]}"; do add_dir ro "$d"; done
fi

# Runs as root inside the namespaces: make the ro dirs read-only, mount the
# tmpfs covers, then exec the rest of the command line, which drops privileges.
# shellcheck disable=SC2016
root_stage='set -eu
while [ "$1" != -- ]; do mount --rbind "$1" "$1"; mount -o remount,bind,ro "$1"; shift; done
shift
while [ "$1" != -- ]; do mount -t tmpfs -o ro,size=1k,mode=0555 sandbox-hide "$1"; shift; done
shift
exec "$@"'

clean_env=("$(command -v env)" -i "PATH=$PATH" "HOME=$HOME" "LANG=C.UTF-8")
ns_flags=(--net --pid --fork --kill-child --mount-proc)
userns=(unshare --user --map-root-user "${ns_flags[@]}" --)
viasudo=(sudo -n unshare "${ns_flags[@]}" --)
setpriv=$(command -v setpriv)
nocaps=(--no-new-privs --bounding-set=-all --inh-caps=-all)
drop=("$setpriv" --reuid="$(id -u)" --regid="$(id -g)" --init-groups "${nocaps[@]}" --)

mode=${SANDBOX_COMPILE_MODE:-auto}
case "$mode" in auto|userns|sudo) ;; *) echo "sandbox_compile: bad mode $mode" >&2; exit 1 ;; esac
if [ "$mode" != sudo ] && "${userns[@]}" true 2>/dev/null; then
  isolate=("${userns[@]}")
  drop=("$setpriv" "${nocaps[@]}" --)
elif [ "$mode" != userns ] && "${viasudo[@]}" "${drop[@]}" true 2>/dev/null; then
  isolate=("${viasudo[@]}")
else
  echo "sandbox_compile: cannot create network and PID namespaces; refusing to compile" >&2
  exit 3
fi
echo "sandbox_compile: isolating with ${isolate[0]} (${#ro[@]} read-only, ${#hide[@]} hidden dirs)" >&2

set +e
timeout --kill-after=10 1200 "${isolate[@]}" /bin/sh -c "$root_stage" sh "${ro[@]}" -- "${hide[@]}" -- \
  "${drop[@]}" "${clean_env[@]}" /bin/sh -c "$inner" sh "$sandbox" "$module" >&2
rc=$?
set -e
# The PID namespace is gone: nothing started by the compile is still running.
if [ "$rc" -ne 0 ] || [ ! -f "$olean" ] || [ -L "$olean" ]; then
  echo "sandbox_compile: compile failed (exit $rc)" >&2
  exit 4
fi
sha=$(sha256sum "$olean" | cut -d' ' -f1)
printf '%s\n' "$sha" > "$olean.sha256"
printf '%s\n' "$sha"
