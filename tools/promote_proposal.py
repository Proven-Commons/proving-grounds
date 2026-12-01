#!/usr/bin/env python3
"""Promote a reviewed proposal to a registry entry. Maintainer tool.

Stdlib only. Reads problems/proposals/<slug>.json, validates it, moves it to
problems/<id>.json (the proposal's `id` is authoritative), regenerates
problems/index.json, and leaves the proposal file removed. Run
tools/check_registry.py afterwards (CI runs it too).

Usage: tools/promote_proposal.py <slug> [--root DIR]
"""

from __future__ import annotations

import argparse
import json
import re
import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent.parent / "scripts"))
sys.path.insert(0, str(Path(__file__).resolve().parent))
import verify_attribution as va  # noqa: E402
import ingest_problems as ing  # noqa: E402


def main(argv: list[str] | None = None) -> int:
    ap = argparse.ArgumentParser(description=__doc__.split("\n")[0])
    ap.add_argument("slug")
    ap.add_argument("--root", type=Path, default=Path(__file__).resolve().parent.parent)
    args = ap.parse_args(argv)

    if not re.fullmatch(r"[A-Za-z0-9][A-Za-z0-9_-]{0,127}", args.slug):
        sys.stderr.write(f"promote_proposal: invalid proposal slug: {args.slug!r}\n")
        return 2
    problems_dir = args.root / "problems"
    prop = problems_dir / "proposals" / f"{args.slug}.json"
    if not prop.exists():
        sys.stderr.write(f"promote_proposal: no such proposal: {prop}\n")
        return 2
    try:
        data = json.loads(prop.read_text(encoding="utf-8"))
        va.validate_problem(data)
        pid = data["id"]
        if (problems_dir / f"{pid}.json").exists():
            raise va.VerificationError(f"problems/{pid}.json already exists")
    except (va.VerificationError, json.JSONDecodeError) as exc:
        sys.stderr.write(f"promote_proposal: {prop}: {exc}\n")
        return 2

    problems = {}
    for path in sorted(problems_dir.glob("*.json")):
        if path.name in {"index.json", "sources.lock.json", "schema.json"}:
            continue
        problems[path.stem] = json.loads(path.read_text(encoding="utf-8"))
    problems[pid] = data
    lock = problems_dir / "sources.lock.json"
    date = json.loads(lock.read_text(encoding="utf-8")).get("retrieved", "") if lock.exists() else ""
    entries = [ing.index_entry(problems[p]) for p in sorted(problems)]
    by_status: dict[str, int] = {}
    by_contract: dict[str, int] = {}
    for e in entries:
        by_status[e["status"]] = by_status.get(e["status"], 0) + 1
        by_contract[e["contract"]] = by_contract.get(e["contract"], 0) + 1
    index = {
        "schema": ing.INDEX_SCHEMA,
        "generated_by": "tools/ingest_problems.py",
        "generated_at": date,
        "counts": {"total": len(entries), "by_status": by_status, "by_contract": by_contract},
        "problems": entries,
    }
    (problems_dir / f"{pid}.json").write_text(
        json.dumps(data, indent=2, ensure_ascii=False) + "\n", encoding="utf-8"
    )
    (problems_dir / "index.json").write_text(
        json.dumps(index, indent=2, ensure_ascii=False) + "\n", encoding="utf-8"
    )
    prop.unlink()
    print(f"promoted {args.slug} -> problems/{pid}.json ({len(entries)} problems total)")
    return 0


if __name__ == "__main__":
    sys.exit(main())
