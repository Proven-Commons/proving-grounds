#!/usr/bin/env python3
"""Export one problem's credit history as a portable record bundle.

Stdlib only. The bundle uses the Koinos 0.1 record *vocabulary* (event kinds
like `contribution.accepted` / `contribution.disputed`, actor + human
principal, artifact digests, ordered hash-linked records) but its own format id
`proving-grounds-credit-bundle/0.1`: instead of an Ed25519 signature (Python's
stdlib has none), each record carries a `github` attestation pointing at the
GitHub evidence that anchors it (uneditable comment, or Actions run), which
anyone can re-check with the public API. See docs/koinos-mapping.md.

Usage:
  tools/export_bundle.py --problem-id ID [--out FILE] [--check]
Without --out, prints the bundle to stdout. --check regenerates and compares
with --out instead of writing.
"""

from __future__ import annotations

import argparse
import hashlib
import json
import sys
from pathlib import Path
from typing import Any

sys.path.insert(0, str(Path(__file__).resolve().parent.parent / "scripts"))
import verify_attribution as va  # noqa: E402

BUNDLE_FORMAT = "proving-grounds-credit-bundle/0.1"


def record_id(record: dict[str, Any]) -> str:
    body = {k: v for k, v in record.items() if k != "id"}
    return hashlib.sha256(va.canonical_json(body).encode("utf-8")).hexdigest()


def build_bundle(problem: dict[str, Any], credit: dict[str, Any] | None,
                 disputes: list[dict[str, Any]]) -> dict[str, Any]:
    va.validate_problem(problem)
    records: list[dict[str, Any]] = []
    prev: str | None = None

    def push(kind: str, at: str, holder: str, body: dict[str, Any],
             submitted_by: dict[str, Any] | None, attestation: dict[str, Any]) -> None:
        nonlocal prev
        rec: dict[str, Any] = {
            "sequence": len(records),
            "kind": kind,  # koinos vocabulary: contribution.accepted / .disputed
            "time": at,
            "actor": holder,          # the identity that submitted (GitHub login)
            "principal": holder,      # the human accountable (PR author == actor here)
            "agent": (submitted_by or {}).get("agent"),
            "model": (submitted_by or {}).get("model"),
            "body": body,
            "attestation": attestation,
            "previous": prev,
        }
        rec["id"] = record_id(rec)
        records.append(rec)
        prev = rec["id"]

    events: list[tuple[Any, int, tuple]] = []
    order = 0

    def queue(kind: str, at: str, holder: str, body: dict[str, Any],
              submitted_by: dict[str, Any] | None, attestation: dict[str, Any]) -> None:
        nonlocal order
        events.append((va.parse_ts(at), order, (kind, at, holder, body, submitted_by, attestation)))
        order += 1

    if credit is not None:
        if credit.get("problem_id") != problem["id"]:
            raise va.VerificationError("credit record is for a different problem_id")
        va.verify_chain(credit)
        if not isinstance(credit.get("history", []), list):
            raise va.VerificationError("credit history must be a list")
        for entry in credit["chain"]:
            for key in ("kind", "verified_at", "credit_holder", "problem_id",
                        "kernel_expr_sha256", "evidence_url", "entry_sha256"):
                if key not in entry:
                    raise va.VerificationError(f"chain entry is missing {key!r}")
            queue(
                entry["kind"], entry["verified_at"], entry["credit_holder"],
                {
                    "problem_id": entry["problem_id"],
                    "artifact_sha256": entry["kernel_expr_sha256"],
                    "evidence_url": entry["evidence_url"],
                },
                credit.get("submitted_by"),
                {"github": {"repo": credit.get("evidence_repo"),
                            "url": entry["evidence_url"],
                            "chain_entry_sha256": entry["entry_sha256"]}},
            )
        for h in credit.get("history", []):
            if not isinstance(h, dict):
                raise va.VerificationError("credit history entry must be an object")
            for key in ("verified_at", "previous_holder", "kernel_expr_sha256",
                        "evidence_url", "status"):
                if key not in h:
                    raise va.VerificationError(f"credit history entry is missing {key!r}")
            queue(
                "contribution.superseded", h["verified_at"], h["previous_holder"],
                {"problem_id": credit["problem_id"],
                 "artifact_sha256": h["kernel_expr_sha256"],
                 "evidence_url": h["evidence_url"],
                 "status": h["status"]},
                None,
                {"github": {"url": h["evidence_url"]}},
            )
    for d in disputes:
        if not isinstance(d, dict) or d.get("problem_id") != problem["id"]:
            raise va.VerificationError("dispute is for a different problem_id")
        va.validate_login(d.get("filed_by"))
        va._str(d.get("reason"), "dispute reason", max_len=4000)
        va._check(va.URL_RE, d.get("evidence_url"), "dispute evidence_url")
        queue(
            "contribution.disputed", d.get("filed_at", ""), d["filed_by"],
            {"problem_id": d["problem_id"], "reason": d["reason"],
             "evidence_url": d["evidence_url"]},
            None,
            {"github": {"url": d["evidence_url"]}},
        )
    for _, _, event in sorted(events, key=lambda e: (e[0], e[1])):
        push(*event)
    return {
        "format": BUNDLE_FORMAT,
        "problem": {
            "id": problem["id"],
            "title": problem["title"],
            "statement": problem["statement"],
            "source": problem["source"],
        },
        "current_holder": credit["credit_holder"] if credit else None,
        "head_sha256": credit.get("head_sha256") if credit else None,
        "records": records,
        "head": prev,
    }


def load_disputes(disputes_dir: Path, problem_id: str) -> list[dict[str, Any]]:
    path = disputes_dir / f"{problem_id}.json"
    if not path.exists():
        return []
    return [json.loads(path.read_text(encoding="utf-8"))]


def main(argv: list[str] | None = None) -> int:
    ap = argparse.ArgumentParser(description=__doc__.split("\n")[0])
    ap.add_argument("--problem-id", required=True)
    ap.add_argument("--root", type=Path, default=Path(__file__).resolve().parent.parent)
    ap.add_argument("--out", type=Path, help="write the bundle here instead of stdout")
    ap.add_argument("--check", action="store_true", help="compare --out with the regenerated bundle")
    args = ap.parse_args(argv)

    root = args.root
    try:
        pid = va.validate_problem_id(args.problem_id)
        pfile = root / "problems" / f"{pid}.json"
        problem = json.loads(pfile.read_text(encoding="utf-8"))
        cfile = root / "credits" / f"{pid}.json"
        credit = json.loads(cfile.read_text(encoding="utf-8")) if cfile.exists() else None
        bundle = build_bundle(problem, credit, load_disputes(root / "disputes", pid))
    except (va.VerificationError, json.JSONDecodeError, OSError) as exc:
        sys.stderr.write(f"export_bundle: {exc}\n")
        return 2
    text = json.dumps(bundle, indent=2, ensure_ascii=False) + "\n"
    if args.check:
        if not args.out or not args.out.exists():
            sys.stderr.write("export_bundle: --check needs an existing --out file\n")
            return 2
        if args.out.read_text(encoding="utf-8") != text:
            sys.stderr.write(f"export_bundle: {args.out} is stale\n")
            return 1
        print(f"ok {args.out} matches the credit ledger")
        return 0
    if args.out:
        args.out.write_text(text, encoding="utf-8")
        print(f"wrote {args.out} ({len(bundle['records'])} records, head {str(bundle['head'])[:12]}…)")
    else:
        sys.stdout.write(text)
    return 0


if __name__ == "__main__":
    sys.exit(main())
