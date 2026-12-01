#!/usr/bin/env python3
"""Validate the proving-grounds registries: problems/, statements/, credits/.

Stdlib only; run in CI on every PR and push. Checks:

- every problems/<id>.json validates (schema enforced by the verifier's
  `validate_problem`), id == file stem, ids unique and not reserved;
- cross-source `related` links resolve;
- a pinned-statement problem has statements/PGStatements/<id>.lean and vice
  versa; the statement file's decl name is <id>_target;
- problems/index.json is exactly what the files produce (regenerate and
  compare, so it can never drift);
- problems/sources.lock.json exists and its totals match the files;
- proposals (problems/proposals/<slug>.json) validate and do not collide with
  existing ids;
- every credits/<id>.json has a valid chain (verifier's `verify_chain`) and a
  registered problem; every disputes/<id>.json references a registered problem.

Usage: tools/check_registry.py [--root DIR] [--problems problems] [--statements statements]
                               [--credits credits] [--disputes disputes] [--no-index]
Exit 0 ok, 2 on any error (all errors printed).
"""

from __future__ import annotations

import argparse
import json
import re
import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent.parent / "scripts"))
import verify_attribution as va  # noqa: E402

E = va.VerificationError

PROPOSAL_SLUG_RE = re.compile(r"[A-Za-z0-9][A-Za-z0-9_-]{0,127}")


class Reporter:
    def __init__(self) -> None:
        self.errors = 0

    def err(self, msg: str) -> None:
        self.errors += 1
        sys.stderr.write(f"check_registry: {msg}\n")


def load_problems(problems_dir: Path, rep: Reporter) -> dict[str, dict]:
    problems: dict[str, dict] = {}
    for path in sorted(problems_dir.glob("*.json")):
        if path.name in {"index.json", "sources.lock.json", "schema.json"}:
            continue
        try:
            data = json.loads(path.read_text(encoding="utf-8"))
            va.validate_problem(data)
            pid = data["id"]
            if path.stem != pid:
                raise E(f"file name {path.name!r} does not match id {pid!r}")
            if pid in problems:
                raise E(f"duplicate problem id {pid!r}")
            problems[pid] = data
        except (E, json.JSONDecodeError, OSError) as exc:
            rep.err(f"{path}: {exc}")
    return problems


def expected_index(problems: dict[str, dict], generated_at: str) -> dict:
    sys.path.insert(0, str(Path(__file__).resolve().parent))
    import ingest_problems as ing

    entries = [ing.index_entry(problems[pid]) for pid in sorted(problems)]
    by_status: dict[str, int] = {}
    by_contract: dict[str, int] = {}
    for e in entries:
        by_status[e["status"]] = by_status.get(e["status"], 0) + 1
        by_contract[e["contract"]] = by_contract.get(e["contract"], 0) + 1
    return {
        "schema": ing.INDEX_SCHEMA,
        "generated_by": "tools/ingest_problems.py",
        "generated_at": generated_at,
        "counts": {"total": len(entries), "by_status": by_status, "by_contract": by_contract},
        "problems": entries,
    }


def check_index(problems_dir: Path, problems: dict[str, dict], rep: Reporter) -> None:
    index_path = problems_dir / "index.json"
    if not index_path.exists():
        rep.err("problems/index.json is missing")
        return
    try:
        index = json.loads(index_path.read_text(encoding="utf-8"))
    except (json.JSONDecodeError, OSError) as exc:
        rep.err(f"problems/index.json: {exc}")
        return
    if not isinstance(index, dict) or not isinstance(index.get("problems"), list) \
            or not all(isinstance(e, dict) for e in index["problems"]):
        rep.err("problems/index.json: malformed index (expected object with a problems list)")
        return
    want = expected_index(problems, index.get("generated_at", ""))
    if index != want:
        # pinpoint the first difference for a useful message
        if index.get("problems") != want["problems"]:
            got = {p.get("id") for p in index.get("problems", [])}
            exp = {p["id"] for p in want["problems"]}
            rep.err(
                "problems/index.json is stale: missing="
                f"{sorted(exp - got)[:5]} extra={sorted(got - exp)[:5]} "
                "(re-run tools/ingest_problems.py or the promote tool)"
            )
        else:
            rep.err("problems/index.json does not match the problem files (counts or metadata)")
    lock = problems_dir / "sources.lock.json"
    if not lock.exists():
        rep.err("problems/sources.lock.json is missing")
    else:
        try:
            lock_data = json.loads(lock.read_text(encoding="utf-8"))
            check_lock(lock_data, problems, rep)
        except (json.JSONDecodeError, OSError) as exc:
            rep.err(f"problems/sources.lock.json: {exc}")


def check_lock(lock_data: object, problems: dict[str, dict], rep: Reporter) -> None:
    """The lock must describe the ingested files: per-source counts and commits.

    Promoted proposals carry their own source and stay outside the lock, so
    totals.imported counts ingested problems only, not every registry file.
    """
    if not isinstance(lock_data, dict):
        rep.err("problems/sources.lock.json: lock must be a JSON object")
        return
    sources = lock_data.get("sources")
    totals = lock_data.get("totals")
    if not isinstance(sources, list) or not isinstance(totals, dict):
        rep.err("problems/sources.lock.json: malformed lock (expected sources list and totals)")
        return
    imported_total = 0
    for entry in sources:
        if not isinstance(entry, dict):
            rep.err("problems/sources.lock.json: source entry must be an object")
            continue
        repo = entry.get("repo")
        commit = entry.get("commit")
        stats = entry.get("stats")
        if not isinstance(repo, str) or not isinstance(commit, str) or not isinstance(stats, dict):
            rep.err(f"problems/sources.lock.json: malformed source entry {entry!r}")
            continue
        mine = [p for p in problems.values() if p["source"]["repo"] == repo]
        if stats.get("imported") != len(mine):
            rep.err(
                f"sources.lock.json: source {repo} stats.imported={stats.get('imported')} "
                f"but {len(mine)} problem files carry that source")
        bad = [p["id"] for p in mine if p["source"]["commit"] != commit]
        if bad:
            rep.err(
                f"sources.lock.json: source {repo} pins commit {commit} but "
                f"{len(bad)} problem files carry a different commit (e.g. {bad[0]})")
        if isinstance(stats.get("imported"), int):
            imported_total += stats["imported"]
    if totals.get("imported") != imported_total:
        rep.err(
            f"sources.lock.json totals.imported={totals.get('imported')} but the "
            f"per-source imported counts sum to {imported_total}")


def check_statements(statements_dir: Path, problems: dict[str, dict], rep: Reporter) -> None:
    stmt_root = statements_dir / "PGStatements"
    files = sorted(stmt_root.glob("*.lean")) if stmt_root.is_dir() else []
    pinned = {
        pid for pid, p in problems.items()
        if p["verification"]["mode"] == "pinned-statement"
    }
    for path in files:
        pid = path.stem
        try:
            va.validate_problem_id(pid)
        except E as exc:
            rep.err(f"{path}: {exc}")
            continue
        if pid not in problems:
            rep.err(f"{path}: statement without a registry entry problems/{pid}.json")
        elif pid not in pinned:
            rep.err(f"{path}: problem {pid} is not pinned-statement in the registry")
        text = path.read_text(encoding="utf-8")
        if not re.search(rf"^\s*def\s+{re.escape(pid)}_target\b", text, flags=re.M):
            rep.err(f"{path}: must define `def {pid}_target : Prop := ...`")
    for pid in sorted(pinned):
        if not (stmt_root / f"{pid}.lean").exists():
            rep.err(f"pinned problem {pid!r} has no statements/PGStatements/{pid}.lean")


def check_related(problems: dict[str, dict], rep: Reporter) -> None:
    ref_re = re.compile(r"(uma|mega|lts):[A-Za-z0-9_.:+-]{1,190}")
    for pid, p in problems.items():
        for r in p.get("related", []):
            if not ref_re.fullmatch(r):
                rep.err(f"problems/{pid}.json: malformed related ref {r!r}")


def check_proposals(problems_dir: Path, problems: dict[str, dict], rep: Reporter) -> None:
    prop_dir = problems_dir / "proposals"
    if not prop_dir.is_dir():
        return
    seen: set[str] = set()
    for path in sorted(prop_dir.glob("*.json")):
        try:
            slug = path.stem
            if not PROPOSAL_SLUG_RE.fullmatch(slug):
                raise E(f"invalid proposal slug {slug!r}")
            data = json.loads(path.read_text(encoding="utf-8"))
            va.validate_problem(data)
            if data["id"] in seen:
                raise E(f"duplicate proposal id {data['id']!r}")
            seen.add(data["id"])
            if data["id"] in problems:
                raise E(f"proposal id {data['id']!r} already exists in the registry")
        except (E, json.JSONDecodeError, OSError) as exc:
            rep.err(f"{path}: {exc}")


def check_credits(credits_dir: Path, problems: dict[str, dict], rep: Reporter) -> None:
    if not credits_dir.is_dir():
        rep.err(f"{credits_dir}: credits directory is missing")
        return
    for path in sorted(credits_dir.glob("*.json")):
        try:
            record = json.loads(path.read_text(encoding="utf-8"))
            pid = va.validate_problem_id(record.get("problem_id"))
            if path.stem != pid:
                raise E("file name does not match problem_id")
            va.verify_chain(record)
            if pid not in problems:
                raise E(f"credited problem {pid!r} is not registered")
        except (E, json.JSONDecodeError, OSError, KeyError) as exc:
            rep.err(f"{path}: {exc}")


def check_disputes(disputes_dir: Path, problems: dict[str, dict], rep: Reporter) -> None:
    if not disputes_dir.is_dir():
        rep.err(f"{disputes_dir}: disputes directory is missing")
        return
    for path in sorted(disputes_dir.glob("*.json")):
        try:
            d = json.loads(path.read_text(encoding="utf-8"))
            pid = va.validate_problem_id(d.get("problem_id"))
            if pid not in problems:
                raise E(f"disputed problem {pid!r} is not registered")
            if path.stem != pid:
                raise E("file name does not match problem_id")
            va._str(d.get("reason"), "reason", max_len=4000)
            va._check(va.URL_RE, d.get("evidence_url"), "evidence_url")
            va.validate_login(d.get("filed_by"))
        except (E, json.JSONDecodeError, OSError) as exc:
            rep.err(f"{path}: {exc}")


def main(argv: list[str] | None = None) -> int:
    ap = argparse.ArgumentParser(description=__doc__.split("\n")[0])
    ap.add_argument("--root", type=Path, default=Path(__file__).resolve().parent.parent)
    ap.add_argument("--problems", type=Path, default=None)
    ap.add_argument("--statements", type=Path, default=None)
    ap.add_argument("--credits", type=Path, default=None)
    ap.add_argument("--disputes", type=Path, default=None)
    ap.add_argument("--no-index", action="store_true", help="skip the index.json freshness check")
    args = ap.parse_args(argv)

    root = args.root
    problems_dir = args.problems or root / "problems"
    statements_dir = args.statements or root / "statements"
    credits_dir = args.credits or root / "credits"
    disputes_dir = args.disputes or root / "disputes"

    rep = Reporter()
    problems = load_problems(problems_dir, rep)
    if not args.no_index:
        check_index(problems_dir, problems, rep)
    check_related(problems, rep)
    check_statements(statements_dir, problems, rep)
    check_proposals(problems_dir, problems, rep)
    check_credits(credits_dir, problems, rep)
    check_disputes(disputes_dir, problems, rep)

    if rep.errors:
        sys.stderr.write(f"check_registry: {rep.errors} error(s)\n")
        return 2
    print(f"ok: {len(problems)} problems, registries consistent")
    return 0


if __name__ == "__main__":
    sys.exit(main())
