#!/usr/bin/env python3
"""Ingest open-problem corpora into the proving-grounds registry (problems/).

Stdlib only. Reads pinned checkouts of the source atlases and writes one
`problems/<id>.json` per problem, plus `problems/index.json` and
`problems/sources.lock.json`. Re-running with the same inputs reproduces the
same files (deterministic output); `tools/check_registry.py` validates the
result in CI.

Sources (all with attribution; see NOTICE.md):
  --uma  0thernes/unsolved-mathematics        data/problems.json          (CC BY 4.0)
         plus its lefttosolve mirror         data/external/lefttosolve/  (CC BY-SA 4.0,
                                                                 upstream lefttosolve2/open-math-agents)
  --mega 0thernes/unsolved-problems-mega-atlas src/v2_data/m*.py         (CC BY 4.0)

Problem ids are Lean-safe identifiers (`[A-Za-z][A-Za-z0-9_]*`) prefixed by
source: `uma_...`, `mega_...`, `lts_...`. Duplicate titles across sources are
merged into the highest-priority id (uma > mega > lts) and recorded under
`related`.

Usage:
  tools/ingest_problems.py --uma PATH --mega PATH [--out problems] [--date YYYY-MM-DD]
"""

from __future__ import annotations

import argparse
import datetime as _dt
import glob
import importlib
import json
import os
import re
import subprocess
import sys
import unicodedata
from pathlib import Path
from typing import Any

PROBLEM_SCHEMA = "proving-grounds-problem/0.1"
INDEX_SCHEMA = "proving-grounds-index/0.1"
LOCK_SCHEMA = "proving-grounds-sources-lock/0.1"

ID_RE = re.compile(r"[A-Za-z][A-Za-z0-9_]{0,127}")

# Curated lefttosolve lists only (raw Q&A dumps are excluded: see sources.lock.json).
LTS_CURATED_LISTS = [
    "arxiv-papers", "books", "conjectures-of-luc-gillibert", "erdos-problems",
    "green-s-100-open-problems", "hilbert-s-problems", "kourovka-notebook",
    "litt-s-problems", "millennium-prize", "oeis", "open-problem-garden",
    "open-problems-in-information-theory-gokhanmergen", "open-quantum-problems",
    "optimization-constants", "other", "papers", "wikipedia", "written-on-the-wall-ii",
]

UMA_AUTHOR = "Alexander S. Donahue (@0thernes, ORCID 0009-0006-8168-9648)"
UMA_REPO = "0thernes/unsolved-mathematics"
MEGA_REPO = "0thernes/unsolved-problems-mega-atlas"
LTS_UPSTREAM = "lefttosolve2/open-math-agents"
UMA_LICENSE = "CC BY 4.0"
LTS_LICENSE = "CC BY-SA 4.0"

SCORES_NOTE = (
    "Scores are curated editorial estimates carried over from the source atlas; "
    "they are not objective measurements."
)

# mega-atlas pillars whose problems are candidates for Lean targets
LEAN_PILLARS = {"Pure Mathematics", "Logic, Statistics & Computing"}


def git_commit(path: Path) -> str:
    proc = subprocess.run(
        ["git", "-C", str(path), "rev-parse", "HEAD"],
        capture_output=True, text=True, check=False,
    )
    if proc.returncode != 0:
        raise SystemExit(f"cannot read git commit of {path}: {proc.stderr.strip()}")
    return proc.stdout.strip()


def slug_to_id(prefix: str, raw: str) -> str | None:
    """Map a source slug/id to a Lean-safe problem id, or None if unusable."""
    cleaned = re.sub(r"[^A-Za-z0-9_]+", "_", raw).strip("_")
    if not cleaned:
        return None
    pid = f"{prefix}{cleaned}"
    return pid if ID_RE.fullmatch(pid) else None


def norm_title(title: str) -> str:
    """Title normalization for cross-source dedup (NFKD-folded, alnum-lower,
    leading articles dropped)."""
    text = unicodedata.normalize("NFKD", title)
    text = "".join(c for c in text if not unicodedata.combining(c))
    text = re.sub(r"[^a-z0-9]+", " ", text.lower()).strip()
    return re.sub(r"^the ", "", text)


def _clip(value: Any, limit: int = 400) -> str:
    text = str(value)
    return text if len(text) <= limit else text[: limit - 1] + "…"


def _str_list(value: Any) -> list[str]:
    return [str(v) for v in value] if isinstance(value, list) else []


def _prize(label: Any, amount: Any = None, offered_by: str | None = None) -> dict[str, Any] | None:
    if label is None and amount is None:
        return None
    prize: dict[str, Any] = {"label": str(label) if label is not None else "prize"}
    if amount is not None:
        prize["amount_usd"] = amount
    if offered_by:
        prize["offered_by"] = offered_by
    prize["note"] = "Offered by a third party; proving-grounds pays nothing."
    return prize


def uma_to_problem(rec: dict[str, Any], commit: str, date: str) -> dict[str, Any] | None:
    pid = slug_to_id("uma_", str(rec.get("slug", "")))
    if pid is None:
        return None
    millennium = bool(rec.get("millennium_prize"))
    status = str(rec.get("status", "open"))
    if status != "open":
        return None  # solved/closed in the source atlas: never import as open
    notes = None
    return {
        "schema": PROBLEM_SCHEMA,
        "id": pid,
        "title": str(rec.get("title", "")).strip(),
        "statement": str(rec.get("statement_plain", "")).strip(),
        "field": str(rec.get("field", "")),
        "subfields": _str_list(rec.get("subfields")),
        "tags": _str_list(rec.get("tags")),
        "year_posed": rec.get("year_posed"),
        "originators": _str_list(rec.get("originators")),
        "prize": _prize(
            "Clay Millennium Prize", 1_000_000, "Clay Mathematics Institute"
        ) if millennium else None,
        "scores": {
            "difficulty": rec.get("difficulty"),
            "centrality": rec.get("centrality"),
            "tractability": rec.get("tractability"),
            "css": rec.get("css"),
            "rank": rec.get("rank"),
            "note": SCORES_NOTE,
        },
        "verification": {"contract": "lean-proof", "mode": "named-theorem",
                         "statement_decl": None, "type_sha256": None},
        "status": "open",
        "source": {
            "repo": UMA_REPO,
            "path": "data/problems.json",
            "commit": commit,
            "license": UMA_LICENSE,
            "url": f"https://github.com/{UMA_REPO}/tree/{commit}/problems/{rec.get('slug', '')}",
            "authors": [UMA_AUTHOR],
            "retrieved": date,
        },
        "related": [],
        "notes": notes,
    }


def mega_to_problem(rec: dict[str, Any], commit: str, date: str) -> dict[str, Any] | None:
    pid = slug_to_id("mega_", str(rec.get("id", "")))
    if pid is None:
        return None
    pillar = str(rec.get("macro_pillar", ""))
    contract = "lean-proof" if pillar in LEAN_PILLARS else "listed"
    verif = str(rec.get("verification_type", ""))
    status = "open" if contract == "lean-proof" else "listed"
    links = _str_list(rec.get("raw_links"))
    notes = "\n".join(
        f"{k}: {_clip(v)}"
        for k, v in [
            ("formal_expression", rec.get("formal_expression")),
            ("status_2026", rec.get("status_2026")),
            ("ai_verification_nov2026", rec.get("ai_verification_nov2026")),
            ("registry_source", rec.get("registry_source")),
            ("verification_type", verif),
            ("primary_bottleneck", rec.get("primary_bottleneck")),
            ("closest_progress_2026", rec.get("closest_progress_2026")),
            ("competing_approaches", rec.get("competing_approaches")),
        ]
        if v
    )
    return {
        "schema": PROBLEM_SCHEMA,
        "id": pid,
        "title": str(rec.get("name", "")).strip(),
        "statement": str(rec.get("core_question", "")).strip(),
        "field": str(rec.get("subdomain", "")),
        "subfields": [str(rec.get("superdomain", "")), pillar],
        "tags": [str(rec.get("problem_type", "")), str(rec.get("epistemic_class", ""))],
        "year_posed": rec.get("year_formulated"),
        "originators": [str(rec.get("originator", ""))] if rec.get("originator") else [],
        "prize": _prize(rec.get("prize_or_initiative")),
        "scores": {
            "difficulty": rec.get("difficulty_score"),
            "tractability_2050": rec.get("tractability_2050"),
            "civilizational_impact": rec.get("civilizational_impact"),
            "interdisciplinarity": rec.get("interdisciplinarity_index"),
            "note": SCORES_NOTE,
        },
        "verification": {"contract": contract, "mode": "named-theorem",
                         "statement_decl": None, "type_sha256": None},
        "status": status,
        "source": {
            "repo": MEGA_REPO,
            "path": "src/v2_data/",
            "commit": commit,
            "license": UMA_LICENSE,
            "url": f"https://github.com/{MEGA_REPO}/tree/{commit}",
            "authors": [UMA_AUTHOR],
            "retrieved": date,
        },
        "references": links[:10],
        "related": [],
        "notes": notes,
    }


def lts_to_problem(item: dict[str, Any], list_name: str, mirror_commit: str, date: str) -> dict[str, Any] | None:
    pid = slug_to_id("lts_", str(item.get("id", "")))
    if pid is None:
        return None
    kind = str(item.get("kind", "open"))
    if kind == "unformalized":
        status = "needs-statement"
    else:
        status = "open"
    notes = {
        "known": "Known result that still lacks a machine-checked proof (lefttosolve 'known').",
        "warmup": "Small/known warm-up target (lefttosolve 'warmup').",
    }.get(kind)
    upstream_id = str(item.get("id", ""))
    return {
        "schema": PROBLEM_SCHEMA,
        "id": pid,
        "title": str(item.get("title", "")).strip(),
        "statement": str(item.get("title", "")).strip(),
        "field": ", ".join(_str_list(item.get("fields"))),
        "subfields": [],
        "tags": [kind],
        "year_posed": None,
        "originators": [],
        "prize": _prize(item.get("prize")),
        "scores": {"note": "No scores in source; see upstream lefttosolve.com page."},
        "verification": {"contract": "lean-proof", "mode": "named-theorem",
                         "statement_decl": None, "type_sha256": None},
        "status": status,
        "source": {
            "repo": LTS_UPSTREAM,
            "path": f"data/external/lefttosolve/items/{list_name}.jsonl (mirror in {UMA_REPO} @ {mirror_commit})",
            "commit": mirror_commit,
            "license": LTS_LICENSE,
            "url": f"https://lefttosolve.com/p/{upstream_id}",
            "authors": [UMA_AUTHOR + " (mirror)"],
            "retrieved": date,
        },
        "related": [],
        "notes": notes,
    }


def load_uma(path: Path) -> list[dict[str, Any]]:
    data = json.loads((path / "data" / "problems.json").read_text(encoding="utf-8"))
    return list(data["problems"])


def load_mega(path: Path) -> list[dict[str, Any]]:
    src = path / "src"
    sys.path.insert(0, str(src))
    records: list[dict[str, Any]] = []
    seen_modules = set()
    for mod_file in sorted(glob.glob(str(src / "v2_data" / "m*.py"))):
        name = os.path.basename(mod_file)[:-3]
        if name == "__init__" or name in seen_modules:
            continue
        seen_modules.add(name)
        mod = importlib.import_module(f"v2_data.{name}")
        for value in vars(mod).values():
            if isinstance(value, list) and value and isinstance(value[0], dict) and "id" in value[0]:
                records.extend(value)
    return records


def load_lts(items_dir: Path) -> list[tuple[str, dict[str, Any]]]:
    out: list[tuple[str, dict[str, Any]]] = []
    for list_name in LTS_CURATED_LISTS:
        file = items_dir / f"{list_name}.jsonl"
        if not file.exists():
            continue
        for line in file.read_text(encoding="utf-8").splitlines():
            line = line.strip()
            if line:
                out.append((list_name, json.loads(line)))
    return out


def render(problem: dict[str, Any]) -> str:
    return json.dumps(problem, indent=2, ensure_ascii=False, sort_keys=False) + "\n"


def index_entry(p: dict[str, Any]) -> dict[str, Any]:
    src = p["source"]
    return {
        "id": p["id"],
        "title": p["title"],
        "field": p["field"],
        "status": p["status"],
        "contract": p["verification"]["contract"],
        "mode": p["verification"]["mode"],
        "prize": (p.get("prize") or {}).get("label"),
        "source_repo": src["repo"],
        "source_license": src["license"],
        "year_posed": p.get("year_posed"),
        "originators": p.get("originators", []),
    }


def main(argv: list[str] | None = None) -> int:
    ap = argparse.ArgumentParser(description=__doc__.split("\n")[0])
    ap.add_argument("--uma", type=Path, required=True, help="checkout of 0thernes/unsolved-mathematics")
    ap.add_argument("--mega", type=Path, required=True, help="checkout of 0thernes/unsolved-problems-mega-atlas")
    ap.add_argument("--out", type=Path, default=Path("problems"))
    ap.add_argument("--date", default=None, help="retrieval date YYYY-MM-DD (default: today UTC)")
    ap.add_argument("--force", action="store_true",
                    help="overwrite registry-edited files (pinned statements, status changes)")
    args = ap.parse_args(argv)

    date = args.date or _dt.datetime.now(_dt.timezone.utc).strftime("%Y-%m-%d")
    uma_commit = git_commit(args.uma)
    mega_commit = git_commit(args.mega)

    problems: dict[str, dict[str, Any]] = {}
    by_title: dict[str, str] = {}
    pid_refs: dict[str, str] = {}
    stats = {"uma": {}, "mega": {}, "lts": {}}

    def add(problem: dict[str, Any] | None, source: str, ref: str, *,
            skipped: str = "invalid") -> None:
        if problem is None:
            stats[source][skipped] = stats[source].get(skipped, 0) + 1
            return
        pid = problem["id"]
        if pid in problems:
            if pid_refs.get(pid) != ref:
                raise SystemExit(
                    f"id collision: {ref!r} and {pid_refs.get(pid)!r} both map to {pid!r}; "
                    "rename one source record instead of dropping it silently")
            stats[source]["duplicate_id"] = stats[source].get("duplicate_id", 0) + 1
            return
        pid_refs[pid] = ref
        key = norm_title(problem["title"])
        if key and key in by_title:
            canonical = by_title[key]
            if canonical != pid and ref not in problems[canonical]["related"]:
                problems[canonical]["related"].append(ref)
            stats[source]["duplicate_title"] = stats[source].get("duplicate_title", 0) + 1
            return
        problems[pid] = problem
        if key:
            by_title[key] = pid
        stats[source]["imported"] = stats[source].get("imported", 0) + 1

    uma_records = load_uma(args.uma)
    stats["uma"]["read"] = len(uma_records)
    for rec in uma_records:
        skipped = "skipped_status" if str(rec.get("status", "open")) != "open" else "invalid"
        add(uma_to_problem(rec, uma_commit, date), "uma", f"uma:{rec.get('slug', '')}",
            skipped=skipped)

    mega_records = load_mega(args.mega)
    stats["mega"]["read"] = len(mega_records)
    for rec in mega_records:
        add(mega_to_problem(rec, mega_commit, date), "mega", f"mega:{rec.get('id', '')}")

    items_dir = args.uma / "data" / "external" / "lefttosolve" / "items"
    lts_items = load_lts(items_dir)
    stats["lts"]["read"] = len(lts_items)
    skipped_solved = 0
    for list_name, item in lts_items:
        if item.get("solved"):
            skipped_solved += 1
            continue
        add(lts_to_problem(item, list_name, uma_commit, date), "lts", f"lts:{item.get('id', '')}")
    stats["lts"]["skipped_solved"] = skipped_solved

    # Validate every record before writing anything: a malformed source
    # record must fail here, not later in CI.
    sys.path.insert(0, str(Path(__file__).resolve().parent.parent / "scripts"))
    import verify_attribution as va

    invalid = []
    for pid in sorted(problems):
        try:
            va.validate_problem(problems[pid])
        except va.VerificationError as exc:
            invalid.append(f"{pid}: {exc}")
    if invalid:
        for line in invalid[:20]:
            sys.stderr.write(f"ingest_problems: invalid record: {line}\n")
        raise SystemExit(f"ingest_problems: {len(invalid)} invalid record(s); nothing written")

    out = args.out
    out.mkdir(parents=True, exist_ok=True)
    # Refuse to clobber registry-side edits (pinned statements, status
    # changes) unless --force; delete stale source-derived files.
    guarded = []
    for pid in sorted(problems):
        path = out / f"{pid}.json"
        if not path.exists():
            continue
        try:
            existing = json.loads(path.read_text(encoding="utf-8"))
        except (json.JSONDecodeError, OSError):
            continue
        fresh = problems[pid]
        if existing.get("verification", {}).get("mode") == "pinned-statement" \
                or existing.get("status") != fresh.get("status"):
            guarded.append(pid)
    if guarded and not args.force:
        raise SystemExit(
            "ingest_problems: refusing to overwrite registry-edited files "
            f"{guarded[:10]} (pinned statement or status change); re-run with --force to replace")
    stale = []
    for path in sorted(out.glob("*.json")):
        if path.name in {"index.json", "sources.lock.json", "schema.json"}:
            continue
        if path.stem.startswith(("uma_", "mega_", "lts_")) and path.stem not in problems:
            stale.append(path)
    stale_guarded = []
    for path in stale:
        try:
            existing = json.loads(path.read_text(encoding="utf-8"))
        except (json.JSONDecodeError, OSError):
            continue
        if existing.get("verification", {}).get("mode") == "pinned-statement":
            stale_guarded.append(path.stem)
    if stale_guarded and not args.force:
        raise SystemExit(
            "ingest_problems: refusing to delete stale registry-edited files "
            f"{stale_guarded[:10]} (pinned statement); re-run with --force to replace")
    for path in stale:
        path.unlink()
    for pid in sorted(problems):
        (out / f"{pid}.json").write_text(render(problems[pid]), encoding="utf-8")

    entries = [index_entry(problems[pid]) for pid in sorted(problems)]
    by_status: dict[str, int] = {}
    by_contract: dict[str, int] = {}
    for e in entries:
        by_status[e["status"]] = by_status.get(e["status"], 0) + 1
        by_contract[e["contract"]] = by_contract.get(e["contract"], 0) + 1
    index = {
        "schema": INDEX_SCHEMA,
        "generated_by": "tools/ingest_problems.py",
        "generated_at": date,
        "counts": {"total": len(entries), "by_status": by_status, "by_contract": by_contract},
        "problems": entries,
    }
    (out / "index.json").write_text(json.dumps(index, indent=2, ensure_ascii=False) + "\n", encoding="utf-8")

    lock = {
        "schema": LOCK_SCHEMA,
        "retrieved": date,
        "sources": [
            {"name": "unsolved-mathematics", "repo": UMA_REPO, "commit": uma_commit,
             "paths": ["data/problems.json", "data/external/lefttosolve/items/"],
             "license": UMA_LICENSE, "authors": [UMA_AUTHOR], "stats": stats["uma"]},
            {"name": "unsolved-problems-mega-atlas", "repo": MEGA_REPO, "commit": mega_commit,
             "paths": ["src/v2_data/m01..m12"], "license": UMA_LICENSE, "authors": [UMA_AUTHOR],
             "stats": stats["mega"]},
            {"name": "lefttosolve-curated-mirror", "repo": LTS_UPSTREAM,
             "commit": uma_commit, "paths": [f"data/external/lefttosolve/items/{n}.jsonl" for n in LTS_CURATED_LISTS],
             "license": LTS_LICENSE, "authors": [UMA_AUTHOR + " (mirror)"], "stats": stats["lts"],
             "note": "Curated program lists only; raw MathOverflow/OEIS-not-formalized dumps excluded."},
        ],
        "totals": {"imported": len(problems), "stats": stats},
    }
    (out / "sources.lock.json").write_text(json.dumps(lock, indent=2, ensure_ascii=False) + "\n", encoding="utf-8")

    print(f"wrote {len(problems)} problems to {out}/")
    print(json.dumps({"counts": index["counts"], "stats": stats}, indent=2))
    return 0


if __name__ == "__main__":
    sys.exit(main())
