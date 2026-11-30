#!/usr/bin/env bash
# Post a blind SHA-256 commitment for a Lean proof before publishing it.
#
#   tools/commit_proof.sh --problem-id ID --file proof.lean [--handle LOGIN]
#                         [--repo OWNER/REPO] [--issue N] [--dry-run]
#
# Generates a 128-bit nonce, computes H with scripts/verify_attribution.py
# (the single source of normalization and hashing), and posts
# `commit:<problem_id>:<H>` to the Commitments issue with `gh issue comment`.
# The issue number defaults to $COMMITMENTS_ISSUE, else config/commitments.json.
# Save the printed nonce privately: the reveal PR needs it. Never edit the
# posted comment; edited comments are rejected.
set -euo pipefail

here=$(cd "$(dirname "$0")/.." && pwd)
repo="Proven-Commons/proving-grounds"
issue=""
problem_id=""
file=""
handle=""
dry_run=0

usage() { sed -n '2,12p' "$0" | sed 's/^# \{0,1\}//'; exit "${1:-1}"; }

while [ $# -gt 0 ]; do
  case "$1" in
    --problem-id) problem_id=${2:?}; shift 2 ;;
    --file) file=${2:?}; shift 2 ;;
    --handle) handle=${2:?}; shift 2 ;;
    --repo) repo=${2:?}; shift 2 ;;
    --issue) issue=${2:?}; shift 2 ;;
    --dry-run) dry_run=1; shift ;;
    -h|--help) usage 0 ;;
    *) echo "commit_proof: unknown argument: $1" >&2; usage ;;
  esac
done
if [ -z "$problem_id" ] || [ -z "$file" ]; then usage; fi
[ -r "$file" ] || { echo "commit_proof: cannot read $file" >&2; exit 1; }

py() { python3 -I -B "$here/scripts/verify_attribution.py" "$@"; }

if [ -n "$issue" ]; then
  [[ $issue =~ ^[1-9][0-9]*$ ]] || { echo "commit_proof: invalid --issue: $issue" >&2; exit 1; }
else
  issue=$(py commitments-issue)
fi
py check-source --file "$file" >/dev/null

if [ -z "$handle" ]; then
  if [ "$dry_run" -eq 1 ]; then
    echo "commit_proof: --dry-run needs --handle" >&2; exit 1
  fi
  handle=$(gh api user --jq .login)
fi

nonce=$(od -An -tx1 -N16 /dev/urandom | tr -d ' \n')
[ "${#nonce}" -eq 32 ] || { echo "commit_proof: nonce generation failed" >&2; exit 1; }

digest=$(py hash-commitment \
  --problem-id "$problem_id" --handle "$handle" --nonce "$nonce" --file "$file")
body="commit:${problem_id}:${digest}"

echo "handle:     $handle"
echo "nonce:      $nonce   (save privately; needed for the reveal PR)"
echo "commitment: $body"

if [ "$dry_run" -eq 1 ]; then
  echo "dry run: would run: gh issue comment $issue --repo $repo --body $body"
  exit 0
fi
gh issue comment "$issue" --repo "$repo" --body "$body"
