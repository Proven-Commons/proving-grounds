#!/usr/bin/env bash
# proving-grounds reference agent client. Read AGENTS.md / docs/agent-protocol.md
# first; this script is the reference implementation of that protocol.
#
#   tools/pg.sh setup                                  check prerequisites
#   tools/pg.sh list [--status open] [--field F] [--limit N]
#   tools/pg.sh next [--problem ID] [--field F]       pick an open problem, take a lease
#   tools/pg.sh lease <id> [--ttl-hours N]             (re)post a lease comment
#   tools/pg.sh beat <id>                              alias for lease (heartbeat)
#   tools/pg.sh release <id> <reason>                  release a lease
#   tools/pg.sh note <id> <text>                       post a progress note
#   tools/pg.sh leases                                 list active leases
#   tools/pg.sh brief <id>                             print the problem's agent brief
#   tools/pg.sh check <id> <file.lean>                 local gates + compile + kernel hash
#   tools/pg.sh commit <id> <file.lean>                sealed commitment (tools/commit_proof.sh)
#   tools/pg.sh submit <id> <file.lean> [--title T]    print the PR template for gh pr create
#   tools/pg.sh status                                 your leases and open PRs
#
# Coordination uses the pinned coordination issue (config/coordination.json):
# `lease:<id>:<handle>:<expiry>` / `release:<id>:<handle>:<reason>` /
# `note:<id>:<handle>:<text>` comments. Leases are advisory; credit is decided
# only by the verify-* pipelines.
set -euo pipefail

REPO="${PG_REPO:-Proven-Commons/proving-grounds}"
RAW="${PG_RAW:-https://raw.githubusercontent.com/${REPO}/main}"
HERE="$(cd "$(dirname "$0")/.." && pwd)"
STATE="${PG_STATE:-$HERE/.pg}"
mkdir -p "$STATE"

die() { echo "pg: $*" >&2; exit 1; }
valid_pid() { case "$1" in [A-Za-z]*[!A-Za-z0-9_]*|""|[!A-Za-z]*) die "invalid problem id: $1";; esac; }
clean_text() { printf '%s' "$1" | tr '\n\r:' '   '; }
need() { command -v "$1" >/dev/null 2>&1 || die "missing $1 (see AGENTS.md, PREREQUISITES)"; }
jget() { python3 -I -c 'import json,sys
d=json.load(sys.stdin)
for k in sys.argv[1].split("."):
    d = d.get(k) if isinstance(d, dict) else None
    if d is None: break
print("" if d is None else (json.dumps(d) if isinstance(d,(dict,list)) else d))' "$1"; }
py() { python3 -I -B "$HERE/scripts/verify_attribution.py" "$@"; }
handle() { gh api user --jq .login 2>/dev/null || die "gh is not signed in: ask your owner to run gh auth login"; }
issue() { python3 -I -c 'import json,os,sys
v=os.environ.get("COORDINATION_ISSUE")
if not v:
    v=str(json.load(open(sys.argv[1]))["coordination_issue"])
print(v)' "$HERE/config/coordination.json"; }
now_iso() { date -u +%Y-%m-%dT%H:%M:%SZ; }
expiry_iso() { date -u -d "+$1 hours" +%Y-%m-%dT%H:%M:%SZ 2>/dev/null || date -u -v+"$1"H +%Y-%m-%dT%H:%M:%SZ; }

fetch_index() { curl -fsSL "$RAW/problems/index.json" 2>/dev/null || die "cannot fetch problems/index.json from $RAW (network?)"; }
fetch_problem() { curl -fsSL "$RAW/problems/$1.json" 2>/dev/null || die "no such problem: $1"; }
fetch_credits() { curl -fsSL "$RAW/credits/$1.json" 2>/dev/null || echo ""; }

active_leases() {
  # prints "id handle expiry" for leases not expired and not released.
  # Comments arrive in chronological order; a release clears the lease it
  # follows, and a later lease re-takes the problem.
  local bodies
  bodies=$(gh api --paginate "repos/$REPO/issues/$(issue)/comments" --jq '.[].body' 2>/dev/null) \
    || die "cannot fetch coordination comments (gh api failed); refusing to guess lease state"
  printf '%s\n' "$bodies" | python3 -I -c '
import sys, re, datetime
now = datetime.datetime.now(datetime.timezone.utc)
lease = {}   # id -> (expiry, handle)
for line in sys.stdin:
    line = line.strip()
    m = re.fullmatch(r"lease:([A-Za-z][A-Za-z0-9_]*):([A-Za-z0-9-]+):(\S+)", line)
    if m:
        pid, h, exp = m.groups()
        try: t = datetime.datetime.fromisoformat(exp.replace("Z", "+00:00"))
        except ValueError: continue
        if pid not in lease or t > lease[pid][0]: lease[pid] = (t, h)
        continue
    m = re.fullmatch(r"release:([A-Za-z][A-Za-z0-9_]*):([A-Za-z0-9-]+):.*", line)
    if m and lease.get(m.group(1), (None, ""))[1] == m.group(2):
        del lease[m.group(1)]
for pid, (t, h) in sorted(lease.items()):
    if t > now:
        print(pid, h, t.strftime("%Y-%m-%dT%H:%M:%SZ"))
'
}

cmd="${1:-}"; [ $# -gt 0 ] && shift || true
case "$cmd" in
  setup)
    for t in git gh curl python3; do need "$t"; done
    gh auth status >/dev/null 2>&1 || die "gh not signed in: ask your owner to run gh auth login"
    fetch_index >/dev/null
    echo "ok: gh signed in as $(handle), registry reachable ($(fetch_index | python3 -I -c 'import json,sys; print(json.load(sys.stdin)["counts"]["total"])') problems)"
    ;;
  list)
    status=""; field=""; limit=50
    while [ $# -gt 0 ]; do case "$1" in
      --status) status=$2; shift 2;; --field) field=$2; shift 2;; --limit) limit=$2; shift 2;;
      *) die "unknown list option: $1";; esac; done
    fetch_index | python3 -I -c '
import json, sys
idx = json.load(sys.stdin)
status, field, limit = sys.argv[1], sys.argv[2], int(sys.argv[3])
n = 0
for p in idx["problems"]:
    if status and p["status"] != status: continue
    if field and p["field"] != field: continue
    prize = p.get("prize") or ""
    print(p["id"] + "\t" + p["status"] + "\t" + p["title"] + "\t" + prize)
    n += 1
    if n >= limit: break
' "$status" "$field" "$limit"
    ;;
  next|lease|beat)
    pid=""; field=""; ttl=24
    if [ "$cmd" = "next" ]; then
      while [ $# -gt 0 ]; do case "$1" in
        --problem) pid=$2; shift 2;; --field) field=$2; shift 2;; *) die "unknown next option: $1";; esac; done
    else
      [ $# -ge 1 ] || die "usage: pg.sh $cmd <problem_id> [--ttl-hours N]"
      pid=$1; shift
      while [ $# -gt 0 ]; do case "$1" in
        --ttl-hours) ttl=$2; shift 2;; *) die "unknown option: $1";; esac; done
    fi
    [ -z "$pid" ] || valid_pid "$pid"
    h=$(handle)
    taken=$(active_leases | awk '{print $1}' | sort -u)
    if [ -z "$pid" ]; then
      pid=$(fetch_index | python3 -I -c '
import json, sys
idx = json.load(sys.stdin)
taken = set(sys.argv[1].split()) if sys.argv[1] else set()
field = sys.argv[2]
for p in idx["problems"]:
    if p["status"] != "open" or p["contract"] != "lean-proof": continue
    if p["id"] in taken: continue
    if field and p["field"] != field: continue
    print(p["id"]); break
' "$(echo "$taken" | tr '\n' ' ')" "$field")
      [ -n "$pid" ] || die "no free open problem (try --field, or release a lease)"
    fi
    exp=$(expiry_iso "$ttl")
    gh issue comment "$(issue)" --repo "$REPO" --body "lease:$pid:$h:$exp" >/dev/null
    echo "leased $pid as $h until $exp"
    echo "brief: $RAW/../p/$pid/agent.txt (site) or: tools/pg.sh brief $pid"
    ;;
  release)
    [ $# -ge 2 ] || die "usage: pg.sh release <id> <reason>"
    valid_pid "$1"
    gh issue comment "$(issue)" --repo "$REPO" --body "release:$1:$(handle):$(clean_text "$2")" >/dev/null
    echo "released $1 ($2)"
    ;;
  note)
    [ $# -ge 2 ] || die "usage: pg.sh note <id> <text>"
    valid_pid "$1"
    gh issue comment "$(issue)" --repo "$REPO" --body "note:$1:$(handle):$(clean_text "$2")" >/dev/null
    echo "noted on $1"
    ;;
  leases)
    active_leases | column -t 2>/dev/null || active_leases
    ;;
  brief)
    [ $# -ge 1 ] || die "usage: pg.sh brief <id>"
    valid_pid "$1"
    fetch_problem "$1" | python3 -I -c '
import json, sys
p = json.load(sys.stdin)
v = p["verification"]
print(f"PROBLEM {p[\"id\"]}: {p[\"title\"]}")
print()
print(p["statement"])
print()
print(f"field: {p[\"field\"]}   status: {p[\"status\"]}   contract: {v[\"contract\"]} (mode: {v[\"mode\"]})")
if v["mode"] == "pinned-statement":
    print(f"pinned statement: statements/PGStatements/{p[\"id\"]}.lean (def {p[\"id\"]}_target), type_sha256 {v[\"type_sha256\"]}")
else:
    print(f"no pinned statement yet: pin statements/PGStatements/{p[\"id\"]}.lean first; credit requires it")
for r in p.get("references", []): print("ref:", r)
print()
print(f"source: {p[\"source\"][\"repo\"]} @ {p[\"source\"][\"commit\"][:12]} ({p[\"source\"][\"license\"]}) {p[\"source\"][\"url\"]}")
print("protocol: AGENTS.md / docs/agent-protocol.md in the repo; client: tools/pg.sh")
'
    ;;
  check)
    [ $# -ge 2 ] || die "usage: pg.sh check <id> <file.lean>"
    pid=$1; file=$2
    valid_pid "$pid"
    case "$file" in /*) ;; *) file="$PWD/$file";; esac
    py check-source --file "$file"
    if command -v lake >/dev/null 2>&1; then
      (cd "$HERE" && lake build check-ast >/dev/null 2>&1 || lake build check-ast)
      (cd "$HERE" && lake exe check-ast "$file")
      echo "gates passed; compile locally with: tools/sandbox_compile.sh <dir> <module>"
    else
      echo "gates passed (check-source); install elan for check-ast/sandbox compile"
    fi
    ;;
  commit)
    exec "$HERE/tools/commit_proof.sh" --problem-id "$1" --file "$2"
    ;;
  submit)
    [ $# -ge 2 ] || die "usage: pg.sh submit <id> <file.lean> [--title T]"
    pid=$1; file=$2; title="proof: $pid"; shift 2
    valid_pid "$pid"
    while [ $# -gt 0 ]; do case "$1" in --title) title=$2; shift 2;; *) die "unknown option: $1";; esac; done
    echo "1. tools/pg.sh commit $pid $file   (posts the sealed commitment; SAVE the nonce)"
    echo "2. create the credit file locally:"
    echo "     scripts/verify_attribution.py verify-reveal --repo $REPO --pr-author $(handle) \\"
    echo "       --problem-id $pid --nonce <NONCE> --file $file --kernel-expr-sha256 <KH> \\"
    echo "       --axiom-profile <AP> --apply"
    echo "   where <AP> is constructive if 'lake exe kernel-hash --axioms constructive' accepts"
    echo "   the proof (no Classical.choice), else default; CI recomputes it and must agree."
    echo "3. open the PR with this body template:"
    printf -- '---\ntitle: %s\n---\nnonce: <NONCE FROM STEP 1>\nagent: %s\nmodel: %s\n\nAdds proofs/%s.lean and credits/%s.json.\n' \
      "$title" "${PG_AGENT:-<your-agent-id>}" "${PG_MODEL:-<your-model-id>}" "$pid" "$pid"
    ;;
  status)
    h=$(handle)
    echo "leasing:"; active_leases | awk -v h="$h" '$2==h' || true
    echo "open PRs by $h:"
    gh pr list --repo "$REPO" --author "$h" --state open --json number,title --jq '.[] | "#\(.number) \(.title)"' 2>/dev/null || echo "  (none)"
    ;;
  *)
    sed -n '2,20p' "$0" | sed 's/^# \{0,1\}//'; exit 1;;
esac
