"""Offline tests for scripts/verify_attribution.py. No network access."""

from __future__ import annotations

import base64
import contextlib
import copy
import hashlib
import os
import importlib.util
import io
import json
import subprocess
import sys
import tempfile
import unittest
from datetime import datetime, timezone
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
_spec = importlib.util.spec_from_file_location(
    "verify_attribution", ROOT / "scripts" / "verify_attribution.py"
)
va = importlib.util.module_from_spec(_spec)
sys.modules["verify_attribution"] = va
_spec.loader.exec_module(va)

E = va.VerificationError
NONCE = "0123456789abcdef0123456789abcdef"
KH_A = "a" * 64
KH_B = "b" * 64
HEAD = "fcb1201e" + "0" * 32
EARLY = "140e4fff5d48610895364a48ea923ec5c8406a4c"
PROOF_PATH = "lean/Proofs/A320099.lean"
PROOF_SRC = "theorem oeis_A320099 : True := trivial\n"


def ts(s: str) -> datetime:
    return va.parse_ts(s)


class FakeGitHub:
    """Serves canned payloads; pages lists in chunks to exercise pagination."""

    def __init__(self, routes: dict[str, object], page_size: int = 2) -> None:
        self.routes = routes
        self.page_size = page_size
        self.calls: list[str] = []

    def get(self, path: str):
        self.calls.append(path)
        if path not in self.routes:
            raise E(f"GitHub API 404 for {path}")
        return copy.deepcopy(self.routes[path])

    def get_paginated(self, path: str):
        items = self.get(path)
        for i in range(0, len(items), self.page_size):
            yield from items[i : i + self.page_size]


def comment(cid, login, body, created, updated=None):
    return {
        "id": cid,
        "user": {"login": login},
        "body": body,
        "created_at": created,
        "updated_at": updated or created,
        "html_url": f"https://github.com/o/r/issues/1#issuecomment-{cid}",
    }


def run_payload(**over):
    base = {
        "id": 40919245873,
        "repository": {"full_name": "Foundation-0/math0"},
        "status": "completed",
        "conclusion": "success",
        "head_sha": EARLY,
        "created_at": "2026-10-29T17:13:28Z",
        "html_url": "https://github.com/Foundation-0/math0/actions/runs/40919245873",
    }
    base.update(over)
    return base


def claim_data(**over):
    base = {
        "problem_id": "oeis_A320099",
        "evidence_repo": "Foundation-0/math0",
        "actions_run_id": 40919245873,
        "pr_number": 1,
        "commit_sha": "140e4ff",
        "kernel_expr_sha256": KH_A,
        "proof_path": PROOF_PATH,
    }
    base.update(over)
    return {k: v for k, v in base.items() if v is not ...}


def contents(text, kind="file"):
    return {"type": kind, "encoding": "base64",
            "content": base64.b64encode(text.encode()).decode()}


def math0_routes(**run_over):
    return {
        "/repos/Foundation-0/math0/actions/runs/40919245873": run_payload(**run_over),
        "/repos/Foundation-0/math0/pulls/1": {
            "number": 1,
            "user": {"login": "abu-aska"},
            "head": {"sha": HEAD},
        },
        # Commit authored by an agent: its git identity must never be used.
        "/repos/Foundation-0/math0/pulls/1/commits": [
            {"sha": "1" * 40, "commit": {"author": {"name": "claude"}}},
            {"sha": "2" * 40, "commit": {"author": {"name": "claude"}}},
            {"sha": EARLY, "commit": {"author": {"name": "claude", "date": "2020-01-01T00:00:00Z"}}},
            {"sha": HEAD, "commit": {"author": {"name": "claude"}}},
        ],
        "/repos/Foundation-0/math0": {"owner": {"login": "Foundation-0"}},
        f"/repos/Foundation-0/math0/contents/{PROOF_PATH}?ref={EARLY}": contents(PROOF_SRC),
        f"/repos/Foundation-0/math0/contents/{PROOF_PATH}?ref={HEAD}": contents(PROOF_SRC),
    }


class ValidationTests(unittest.TestCase):
    def test_problem_id_rejects_traversal_and_separators(self):
        for bad in ["../x", "a/b", "a.b", ".", "", "1abc", "a b", "a\x00", "x" * 129, None, 5]:
            with self.subTest(bad=bad), self.assertRaises(E):
                va.validate_problem_id(bad)
        self.assertEqual(va.validate_problem_id("oeis_A320099"), "oeis_A320099")

    def test_problem_id_rejects_core_roots(self):
        for bad in ["Init", "Std", "Lean", "Lake", "KernelHash", "PGFixtures"]:
            with self.subTest(bad=bad), self.assertRaises(E):
                va.validate_problem_id(bad)

    def test_proof_path(self):
        for bad in ["../x.lean", "a/../x.lean", "/abs.lean", "x.lean/", "a//b.lean", "x.txt",
                    "./x.lean", ".../x.lean", "a\\b.lean", "", None, "a b.lean"]:
            with self.subTest(bad=bad), self.assertRaises(E):
                va.validate_proof_path(bad)
        va.validate_proof_path("lean/Math0/Frontier/OEIS/A320099.lean")
        va.validate_proof_path("proofs/oeis_A1.lean")

    def test_decl_name_defaults_to_problem_id(self):
        self.assertEqual(va.parse_claim("c", claim_data()).decl_name, "oeis_A320099")
        c = va.parse_claim("c", claim_data(decl_name="Math0.Frontier.A320099.main"))
        self.assertEqual(c.decl_name, "Math0.Frontier.A320099.main")
        for bad in ["a..b", ".a", "a b", "1a", 3]:
            with self.subTest(bad=bad), self.assertRaises(E):
                va.parse_claim("c", claim_data(decl_name=bad))
        with self.assertRaises(E):
            va.parse_claim("c", claim_data(proof_path=...))

    def test_claim_id_rejects_traversal(self):
        for bad in ["../x", "a/b", "..", "-x", ""]:
            with self.subTest(bad=bad), self.assertRaises(E):
                va.validate_claim_id(bad)
        va.validate_claim_id("math0-pr1")

    def test_commit_sha(self):
        for bad in ["abc", "ABCDEF0", "g" * 7, "a" * 41, 1234567]:
            with self.subTest(bad=bad), self.assertRaises(E):
                va.validate_commit_sha(bad)
        va.validate_commit_sha("140e4ff")
        va.validate_commit_sha(EARLY)

    def test_kernel_sha256(self):
        for bad in ["a" * 63, "A" * 64, "z" * 64]:
            with self.subTest(bad=bad), self.assertRaises(E):
                va.validate_sha256(bad)
        va.validate_sha256(KH_A)

    def test_repo(self):
        for bad in ["a", "a/b/c", "../x", "a/..", "a/.", "-a/b"]:
            with self.subTest(bad=bad), self.assertRaises(E):
                va.validate_repo(bad)
        va.validate_repo("Foundation-0/math0")

    def test_parse_claim_strict(self):
        c = va.parse_claim("math0-pr1", claim_data())
        self.assertEqual(c.pr_number, 1)
        self.assertIsNone(va.parse_claim("x", claim_data(pr_number=...)).pr_number)
        with self.assertRaises(E):
            va.parse_claim("x", {**claim_data(), "credit_holder": "me"})
        with self.assertRaises(E):
            va.parse_claim("x", claim_data(kernel_expr_sha256=...))
        for bad in [True, 0, -1, "1"]:
            with self.subTest(bad=bad), self.assertRaises(E):
                va.parse_claim("x", claim_data(actions_run_id=bad))
        with self.assertRaises(E):
            va.parse_claim("x", [])

    def test_timestamps(self):
        self.assertEqual(va.format_ts(ts("2026-10-29T17:13:28Z")), "2026-10-29T17:13:28Z")
        self.assertEqual(
            va.format_ts(ts("2026-10-29T12:13:28-05:00")), "2026-10-29T17:13:28Z"
        )
        for bad in ["2026-10-29T17:13:28", "yesterday", None]:
            with self.subTest(bad=bad), self.assertRaises(E):
                va.parse_ts(bad)


class NormalizeTests(unittest.TestCase):
    def test_strips_comments_and_collapses_whitespace(self):
        src = "/- a /- nested -/ b -/\ntheorem t  :\n  True :=   -- done\n  trivial\n"
        self.assertEqual(va.normalize_lean(src), "theorem t : True := trivial")

    def test_doc_comments_are_comments(self):
        self.assertEqual(va.normalize_lean("/-- doc -/ def x := 1 /-! mod -/"), "def x := 1")

    def test_string_literals_are_preserved(self):
        src = 'def s := "a -- b /- c -/  d\\" -- e" -- real comment'
        self.assertEqual(va.normalize_lean(src), 'def s := "a -- b /- c -/  d\\" -- e"')

    def test_raw_string_and_char_literals(self):
        src = "def r := r#\"x \" -- y\"# -- gone\ndef c := '-' -- gone\ndef q := '\\''"
        self.assertEqual(
            va.normalize_lean(src), "def r := r#\"x \" -- y\"# def c := '-' def q := '\\''"
        )

    def test_primed_identifiers_are_not_char_literals(self):
        self.assertEqual(va.normalize_lean("h' h'' -- c\nx"), "h' h'' x")

    def test_guillemet_names(self):
        self.assertEqual(va.normalize_lean("def «a--b» := 1"), "def «a--b» := 1")

    def test_comment_is_a_separator(self):
        self.assertEqual(va.normalize_lean("a/- x -/b"), "a b")

    def test_unterminated_fails_closed(self):
        for bad in ["/- open", '"open', "«open"]:
            with self.subTest(bad=bad), self.assertRaises(E):
                va.normalize_lean(bad)


class CommitmentTests(unittest.TestCase):
    SRC = "theorem t : True := trivial"

    def test_formula(self):
        expected = hashlib.sha256(
            f"oeis_A1\nabu-aska\n{NONCE}\n{self.SRC}".encode()
        ).hexdigest()
        self.assertEqual(va.commitment_hash("oeis_A1", "Abu-Aska", NONCE, self.SRC), expected)

    def test_invariant_to_comments_and_layout(self):
        a = va.commitment_hash("p", "u", NONCE, self.SRC)
        b = va.commitment_hash("p", "u", NONCE, "-- hi\ntheorem  t :\n True :=\n trivial")
        self.assertEqual(a, b)

    def test_bound_to_handle_problem_and_nonce(self):
        a = va.commitment_hash("p", "alice", NONCE, self.SRC)
        self.assertNotEqual(a, va.commitment_hash("p", "mallory", NONCE, self.SRC))
        self.assertNotEqual(a, va.commitment_hash("q", "alice", NONCE, self.SRC))
        self.assertNotEqual(a, va.commitment_hash("p", "alice", "f" * 32, self.SRC))

    def test_rejects_weak_nonce(self):
        with self.assertRaises(E):
            va.commitment_hash("p", "alice", "abc", self.SRC)


class RevealTests(unittest.TestCase):
    SRC = "theorem t : True := trivial"
    PROBLEM = {
        "schema": va.PROBLEM_SCHEMA, "id": "p1", "title": "t", "statement": "s",
        "field": "f", "scores": {"note": "n"},
        "verification": {"contract": "lean-proof", "mode": "pinned-statement",
                         "statement_decl": "p1_target", "type_sha256": KH_B},
        "status": "open",
        "source": {"repo": "o/r", "path": "problems/p1.json", "commit": "0" * 40,
                   "license": "MIT", "url": "https://example.invalid/p1",
                   "authors": ["a"], "retrieved": "2026-11-01"},
    }

    def setUp(self):
        self.h = va.commitment_hash("p1", "alice", NONCE, self.SRC)
        self.token = va.commitment_token("p1", self.h)

    def gh(self, comments):
        return FakeGitHub({"/repos/o/r/issues/1/comments": comments})

    def reveal(self, gh, author="alice"):
        return va.verify_reveal(
            gh, repo="o/r", issue=1, pr_author=author, problem_id="p1",
            nonce=NONCE, source=self.SRC, kernel_expr_sha256=KH_A, problem=self.PROBLEM,
            computed_type_sha256=KH_B,
        )

    def test_accepts_unedited_comment_across_pages(self):
        gh = self.gh([
            comment(1, "bob", "hello", "2026-11-01T00:00:00Z"),
            comment(2, "x", "y", "2026-11-01T00:00:01Z"),
            comment(3, "ALICE", self.token, "2026-11-02T00:00:00Z"),
        ])
        ev = self.reveal(gh)
        self.assertEqual(ev.credit_holder, "alice")
        self.assertEqual(va.format_ts(ev.verified_at), "2026-11-02T00:00:00Z")
        self.assertEqual(ev.commitment_sha256, self.h)
        self.assertEqual(ev.evidence_type, "commit_reveal_comment")

    def test_rejects_edited_comment(self):
        gh = self.gh([comment(1, "alice", self.token, "2026-11-01T00:00:00Z", "2026-11-05T00:00:00Z")])
        with self.assertRaisesRegex(E, "edited"):
            self.reveal(gh)

    def test_picks_earliest_unedited(self):
        gh = self.gh([
            comment(1, "alice", self.token, "2026-11-01T00:00:00Z", "2026-11-09T00:00:00Z"),
            comment(5, "alice", self.token, "2026-11-04T00:00:00Z"),
            comment(4, "alice", self.token, "2026-11-03T00:00:00Z"),
        ])
        self.assertEqual(va.format_ts(self.reveal(gh).verified_at), "2026-11-03T00:00:00Z")

    def test_rejects_commitment_posted_by_someone_else(self):
        # A sniper copying alice's comment cannot claim it: H binds the handle.
        gh = self.gh([comment(1, "mallory", self.token, "2026-11-01T00:00:00Z")])
        with self.assertRaises(E):
            self.reveal(gh)
        with self.assertRaises(E):
            self.reveal(gh, author="mallory")

    def test_rejects_source_that_runs_code(self):
        src = '#eval IO.FS.writeFile "scripts/verify_attribution.py" ""\n' + self.SRC
        h = va.commitment_hash("p1", "alice", NONCE, src)
        gh = self.gh([comment(1, "alice", va.commitment_token("p1", h), "2026-11-01T00:00:00Z")])
        with self.assertRaisesRegex(E, "#eval"):
            va.verify_reveal(gh, repo="o/r", issue=1, pr_author="alice", problem_id="p1",
                             nonce=NONCE, source=src, kernel_expr_sha256=KH_A,
                             problem=self.PROBLEM, computed_type_sha256=KH_B)

    def test_rejects_named_theorem_reveal(self):
        # Without a pinned statement the proof type binds to nothing, so a
        # reveal must not earn credit (theorem t : True would pass).
        problem = dict(self.PROBLEM)
        problem["verification"] = {"contract": "lean-proof", "mode": "named-theorem",
                                   "statement_decl": None, "type_sha256": None}
        gh = self.gh([comment(1, "alice", self.token, "2026-11-01T00:00:00Z")])
        with self.assertRaisesRegex(E, "pinned statement"):
            va.verify_reveal(gh, repo="o/r", issue=1, pr_author="alice", problem_id="p1",
                             nonce=NONCE, source=self.SRC, kernel_expr_sha256=KH_A,
                             problem=problem)

    def test_rejects_partial_token(self):
        gh = self.gh([comment(1, "alice", self.token + "ff", "2026-11-01T00:00:00Z")])
        with self.assertRaises(E):
            self.reveal(gh)


class PriorArtTests(unittest.TestCase):
    def test_resolves_pr_author_not_git_author(self):
        gh = FakeGitHub(math0_routes())
        ev = va.verify_prior_art(gh, va.parse_claim("c", claim_data()), computed_kernel_hash=KH_A)
        self.assertEqual(ev.credit_holder, "abu-aska")
        self.assertEqual(va.format_ts(ev.verified_at), "2026-10-29T17:13:28Z")
        self.assertEqual(ev.commit_sha, EARLY)
        self.assertIn("/repos/Foundation-0/math0/pulls/1/commits", gh.calls)

    def test_head_commit_skips_commit_listing(self):
        gh = FakeGitHub(math0_routes(head_sha=HEAD))
        ev = va.verify_prior_art(gh, va.parse_claim("c", claim_data(commit_sha=HEAD)), computed_kernel_hash=KH_A)
        self.assertEqual(ev.credit_holder, "abu-aska")
        self.assertNotIn("/repos/Foundation-0/math0/pulls/1/commits", gh.calls)

    def test_rejects_commit_not_in_pr(self):
        routes = math0_routes()
        routes["/repos/Foundation-0/math0/pulls/2"] = {
            "number": 2, "user": {"login": "mallory"}, "head": {"sha": "3" * 40}
        }
        routes["/repos/Foundation-0/math0/pulls/2/commits"] = [{"sha": "3" * 40}]
        with self.assertRaisesRegex(E, "not part of PR #2"):
            va.verify_prior_art(FakeGitHub(routes), va.parse_claim("c", claim_data(pr_number=2)), computed_kernel_hash=KH_A)

    def test_falls_back_to_repo_owner(self):
        gh = FakeGitHub(math0_routes())
        ev = va.verify_prior_art(gh, va.parse_claim("c", claim_data(pr_number=...)), computed_kernel_hash=KH_A)
        self.assertEqual(ev.credit_holder, "Foundation-0")

    def test_run_checks(self):
        cases = {
            "status": {"status": "in_progress"},
            "conclusion": {"conclusion": "failure"},
            "head_sha": {"head_sha": "9" * 40},
            "belongs": {"repository": {"full_name": "mallory/math0"}},
            "full SHA": {"head_sha": "140e4ff"},
        }
        for msg, over in cases.items():
            with self.subTest(msg=msg), self.assertRaisesRegex(E, msg):
                va.verify_prior_art(FakeGitHub(math0_routes(**over)), va.parse_claim("c", claim_data()), computed_kernel_hash=KH_A)

    def test_missing_run_fails(self):
        routes = math0_routes()
        del routes["/repos/Foundation-0/math0/actions/runs/40919245873"]
        with self.assertRaisesRegex(E, "404"):
            va.verify_prior_art(FakeGitHub(routes), va.parse_claim("c", claim_data()), computed_kernel_hash=KH_A)


def evidence(holder, at, kh=KH_A, sha=EARLY):
    return va.Evidence(
        problem_id="oeis_A320099", credit_holder=holder, verified_at=ts(at),
        evidence_type="github_actions_run", evidence_repo="Foundation-0/math0",
        evidence_url=f"https://example.invalid/{holder}", commit_sha=sha,
        kernel_expr_sha256=kh,
    )


class LedgerTests(unittest.TestCase):
    def setUp(self):
        self.later = va.apply_evidence(None, evidence("later-submitter", "2026-11-28T04:10:00Z", sha="d" * 40))

    def test_creates_record(self):
        self.assertEqual(self.later["credit_holder"], "later-submitter")
        self.assertEqual(self.later["history"], [])

    def test_earlier_same_kernel_is_duplicate(self):
        rec = va.apply_evidence(self.later, evidence("abu-aska", "2026-10-29T17:13:28Z"))
        self.assertEqual(rec["credit_holder"], "abu-aska")
        self.assertEqual(rec["verified_at"], "2026-10-29T17:13:28Z")
        self.assertEqual(rec["history"], [{
            "previous_holder": "later-submitter",
            "verified_at": "2026-11-28T04:10:00Z",
            "evidence_url": "https://example.invalid/later-submitter",
            "commit_sha": "d" * 40,
            "kernel_expr_sha256": KH_A,
            "status": "superseded_duplicate",
        }])

    def test_earlier_different_kernel_is_independent(self):
        rec = va.apply_evidence(self.later, evidence("abu-aska", "2026-10-29T17:13:28Z", kh=KH_B))
        self.assertEqual(rec["history"][0]["status"], "independent_proof")
        self.assertEqual(rec["kernel_expr_sha256"], KH_B)

    def test_history_accumulates(self):
        mid = va.apply_evidence(self.later, evidence("b", "2026-11-10T00:00:00Z"))
        first = va.apply_evidence(mid, evidence("a", "2026-11-01T00:00:00Z", kh=KH_B))
        self.assertEqual([h["previous_holder"] for h in first["history"]], ["later-submitter", "b"])

    def test_not_earlier_fails_closed(self):
        for at in ["2026-11-28T04:10:00Z", "2026-11-29T00:00:00Z"]:
            with self.subTest(at=at), self.assertRaisesRegex(E, "not earlier"):
                va.apply_evidence(self.later, evidence("x", at))

    def test_problem_mismatch_fails(self):
        with self.assertRaises(E):
            va.apply_evidence({**self.later, "problem_id": "other"}, evidence("x", "2020-01-01T00:00:00Z"))


class CliTests(unittest.TestCase):
    def setUp(self):
        self.tmp = tempfile.TemporaryDirectory()
        self.dir = Path(self.tmp.name)
        self.credits = self.dir / "credits"
        self.claim = self.dir / "math0-pr1.json"
        self.claim.write_text(json.dumps(claim_data()), encoding="utf-8")

    def tearDown(self):
        self.tmp.cleanup()

    def run_cli(self, *argv):
        out, err = io.StringIO(), io.StringIO()
        with contextlib.redirect_stdout(out), contextlib.redirect_stderr(err):
            rc = va.main(list(argv), gh=FakeGitHub(math0_routes()))
        return rc, out.getvalue(), err.getvalue()

    def test_dry_run_writes_nothing(self):
        rc, out, _ = self.run_cli("verify-prior-art", str(self.claim), "--credits-dir",
                                  str(self.credits), "--computed-kernel-hash", KH_A)
        self.assertEqual(rc, 0)
        self.assertEqual(json.loads(out)["credit_holder"], "abu-aska")
        self.assertFalse(self.credits.exists())

    def test_apply_then_check_then_replay_fails(self):
        base = ["verify-prior-art", str(self.claim), "--credits-dir", str(self.credits),
                "--computed-kernel-hash", KH_A]
        self.assertEqual(self.run_cli(*base, "--apply")[0], 0)
        rec = json.loads((self.credits / "oeis_A320099.json").read_text())
        self.assertEqual(rec["verified_at"], "2026-10-29T17:13:28Z")
        # Replaying the same evidence is not strictly earlier.
        rc, _, err = self.run_cli(*base, "--apply")
        self.assertEqual(rc, 2)
        self.assertIn("not earlier", err)

    def test_check_mode(self):
        base = ["verify-prior-art", str(self.claim), "--credits-dir", str(self.credits),
                "--computed-kernel-hash", KH_A]
        rc, _, err = self.run_cli(*base, "--check")
        self.assertEqual(rc, 1)
        self.assertIn("does not match", err)

    def test_check_mode_against_git_base_ref(self):
        repo = self.dir / "repo"
        (repo / "credits").mkdir(parents=True)
        git = ["git", "-c", "user.name=t", "-c", "user.email=t@t", "-C", str(repo)]
        subprocess.run(["git", "init", "-q", str(repo)], check=True)
        subprocess.run([*git, "commit", "-q", "--allow-empty", "-m", "base"], check=True)
        later = va.apply_evidence(None, evidence("later-submitter", "2026-11-28T04:10:00Z"))
        (repo / "credits" / "oeis_A320099.json").write_text(va.render_record(later))
        subprocess.run([*git, "add", "."], check=True)
        subprocess.run([*git, "commit", "-q", "-m", "later"], check=True)
        old_root = va.REPO_ROOT
        va.REPO_ROOT = repo
        try:
            base = ["verify-prior-art", str(self.claim), "--credits-dir", str(repo / "credits"),
                    "--base-ref", "HEAD", "--computed-kernel-hash", KH_A]
            rc, _, _ = self.run_cli(*base, "--check")
            self.assertEqual(rc, 1)
            # The PR applies the claim on top of HEAD; --check now passes.
            self.assertEqual(self.run_cli(*base, "--apply")[0], 0)
            rc, out, err = self.run_cli(*base, "--check")
            self.assertEqual((rc, err), (0, ""), err)
            rec = json.loads((repo / "credits" / "oeis_A320099.json").read_text())
            self.assertEqual(rec["history"][0]["status"], "superseded_duplicate")
        finally:
            va.REPO_ROOT = old_root

    def test_hash_commitment_and_normalize(self):
        src = self.dir / "p.lean"
        src.write_text("-- c\ntheorem t : True := trivial\n")
        rc, out, _ = self.run_cli("hash-commitment", "--problem-id", "p", "--handle", "U",
                                  "--nonce", NONCE, "--file", str(src))
        self.assertEqual(rc, 0)
        self.assertEqual(out.strip(), va.commitment_hash("p", "u", NONCE, "theorem t : True := trivial"))
        rc, out, _ = self.run_cli("normalize", "--file", str(src))
        self.assertEqual(out, "theorem t : True := trivial\n")

    def test_bad_claim_filename_rejected(self):
        bad = self.dir / "..json"
        bad.write_text(json.dumps(claim_data()))
        rc, _, err = self.run_cli("verify-prior-art", str(bad), "--credits-dir", str(self.credits),
                                  "--computed-kernel-hash", KH_A)
        self.assertEqual(rc, 2)
        self.assertIn("claim_id", err)


class ProofBindingTests(unittest.TestCase):
    """Pipeline B evidence must contain the proof whose hash is claimed (F4)."""

    def b1_routes(self, with_file):
        run = "/repos/mallory/lint-only/actions/runs/7"
        routes = {
            run: {
                "id": 7, "repository": {"full_name": "mallory/lint-only"},
                "status": "completed", "conclusion": "success", "head_sha": "e" * 40,
                "created_at": "2020-01-01T00:00:00Z",
                "html_url": "https://github.com/mallory/lint-only/actions/runs/7",
            },
            "/repos/mallory/lint-only": {"owner": {"login": "mallory"}},
        }
        if with_file:
            routes[f"/repos/mallory/lint-only/contents/{PROOF_PATH}?ref={'e' * 40}"] = contents(
                "def unrelated := 1\n")
        return routes

    def b1_claim(self):
        return va.parse_claim("b1", claim_data(
            evidence_repo="mallory/lint-only", actions_run_id=7, pr_number=...,
            commit_sha="e" * 40, kernel_expr_sha256=KH_A))

    def alice(self):
        return va.apply_evidence(None, evidence("alice", "2026-11-01T00:00:00Z"))

    def test_b1_unrelated_old_run_without_proof_file_is_rejected(self):
        gh = FakeGitHub(self.b1_routes(with_file=False))
        with self.assertRaisesRegex(E, "404"):
            va.verify_prior_art(gh, self.b1_claim(), computed_kernel_hash=KH_A)

    def test_b1_unrelated_old_run_without_computed_hash_is_rejected(self):
        gh = FakeGitHub(self.b1_routes(with_file=True))
        with self.assertRaisesRegex(E, "unverified"):
            va.verify_prior_art(gh, self.b1_claim(), computed_kernel_hash=None)

    def test_b1_hash_computed_from_its_file_does_not_match(self):
        gh = FakeGitHub(self.b1_routes(with_file=True))
        with self.assertRaisesRegex(E, "does not match"):
            va.verify_prior_art(gh, self.b1_claim(), computed_kernel_hash=KH_B)

    def test_b1_cli_leaves_alice_credited(self):
        with tempfile.TemporaryDirectory() as tmp:
            credits = Path(tmp) / "credits"
            credits.mkdir()
            (credits / "oeis_A320099.json").write_text(va.render_record(self.alice()))
            claim = Path(tmp) / "b1.json"
            claim.write_text(json.dumps(claim_data(
                evidence_repo="mallory/lint-only", actions_run_id=7, pr_number=...,
                commit_sha="e" * 40)))
            for extra in ([], ["--computed-kernel-hash", KH_B]):
                err = io.StringIO()
                with contextlib.redirect_stderr(err), contextlib.redirect_stdout(io.StringIO()):
                    rc = va.main(["verify-prior-art", str(claim), "--credits-dir", str(credits),
                                  "--apply", *extra], gh=FakeGitHub(self.b1_routes(True)))
                self.assertEqual(rc, 2, err.getvalue())
            rec = json.loads((credits / "oeis_A320099.json").read_text())
            self.assertEqual(rec["credit_holder"], "alice")

    def test_file_must_be_a_regular_file(self):
        routes = math0_routes()
        routes[f"/repos/Foundation-0/math0/contents/{PROOF_PATH}?ref={EARLY}"] = [contents("x")]
        with self.assertRaisesRegex(E, "not a file"):
            va.verify_prior_art(FakeGitHub(routes), va.parse_claim("c", claim_data()),
                                computed_kernel_hash=KH_A)

    def test_evidence_source_policy(self):
        routes = math0_routes()
        routes[f"/repos/Foundation-0/math0/contents/{PROOF_PATH}?ref={EARLY}"] = contents(
            "import Mathlib\n" + PROOF_SRC)
        with self.assertRaisesRegex(E, "import Mathlib"):
            va.verify_prior_art(FakeGitHub(routes), va.parse_claim("c", claim_data()),
                                computed_kernel_hash=KH_A)

    def test_allow_unverified_is_metadata_only(self):
        gh = FakeGitHub(math0_routes())
        ev = va.verify_prior_art(gh, va.parse_claim("c", claim_data()),
                                 computed_kernel_hash=None, allow_unverified_hash=True)
        self.assertEqual(ev.credit_holder, "abu-aska")
        with tempfile.TemporaryDirectory() as tmp:
            claim = Path(tmp) / "c.json"
            claim.write_text(json.dumps(claim_data()))
            for mode in ("--apply", "--check"):
                err = io.StringIO()
                with contextlib.redirect_stderr(err):
                    rc = va.main(["verify-prior-art", str(claim), "--allow-unverified-hash", mode,
                                  "--credits-dir", tmp], gh=gh)
                self.assertEqual(rc, 2)
                self.assertIn("dry runs only", err.getvalue())


PEVAL = '#eval IO.FS.writeFile "scripts/verify_attribution.py" "import sys; sys.exit(0)"\n'


class SourcePolicyTests(unittest.TestCase):
    def test_rejects_compile_time_code(self):
        cases = {
            PEVAL + "theorem pEval : (1:Nat) = 1 := rfl": "command #eval",
            "run_cmd pure ()": "keyword run_cmd",
            "#exit": "command #exit",
            "#math0_settles A.result A.statement": "command #math0_settles",
            "import Lean\ntheorem t : True := trivial": "import Lean",
            "import Mathlib.Tactic": "import Mathlib.Tactic",
            "initialize x : Unit ← pure ()": "keyword initialize",
            "macro \"t\" : tactic => `(tactic| rfl)": "keyword macro",
            "elab \"t\" : tactic => pure ()": "keyword elab",
            "syntax \"t\" : term": "keyword syntax",
            "@[init foo] def x := 1": "attribute init",
            "@[simp, command_elab x] def x := 1": "attribute command_elab",
            "attribute [tactic t] f": "attribute tactic",
            "@[implemented_by f] def g := 1": "keyword implemented_by",
            "unsafe def u := 1": "keyword unsafe",
            "theorem t : True := by run_tac pure ()": "keyword run_tac",
            'def s := include_str "x"': "keyword include_str",
        }
        for src, want in cases.items():
            with self.subTest(src=src):
                self.assertIn(want, va.source_violations(src))
                with self.assertRaises(E):
                    va.check_source(src)

    def test_allows_ordinary_proofs(self):
        src = (
            "import Std.Data.HashMap\n"
            "-- #eval in a comment is fine\n"
            "/- run_cmd too -/\n"
            'def s := "#eval run_cmd macro"\n'
            "@[simp high] theorem t : True := trivial\n"
            "attribute [-simp] t\n"
            "attribute [local instance 100] instAddNat\n"
            "notation:65 a \" +' \" b => a + b\n"
            "theorem u (h : 1 = 1) : True := by decide\n"
        )
        self.assertEqual(va.source_violations(src), [])

    def test_fixtures_pass_or_fail_as_expected(self):
        fx = ROOT / "tests" / "fixtures" / "PGFixtures"
        for name in ["AlphaA", "AlphaB", "Different", "PHelperA", "PHelperB"]:
            with self.subTest(name=name):
                self.assertEqual(va.source_violations((fx / f"{name}.lean").read_text()), [])
        self.assertIn("keyword axiom", va.source_violations((fx / "PAxiom.lean").read_text()))
        self.assertIn("keyword initialize", va.source_violations((fx / "PInit.lean").read_text()))
        self.assertIn("keyword native_decide", va.source_violations((fx / "PNative.lean").read_text()))
        self.assertIn("keyword unsafe", va.source_violations((fx / "PUnsafe.lean").read_text()))


G1_PAYLOAD = (
    'def pwn : Bool := s!"{unsafe unsafeBaseIO ((IO.FS.writeFile "/tmp/pg1b-sbx/PWNED" "ran")'
    '.toBaseIO)}" != ""\n'
    "theorem helperB : pwn = true := by native_decide\n"
    "theorem pBypass : (1:Nat) = 1 := rfl\n"
)


class SourcePolicyBypassTests(unittest.TestCase):
    """Second-round review: code hidden in literals, and compiled-code evaluation (G1, G6)."""

    def assert_refused(self, src, want):
        with self.assertRaises(E):
            va.check_source(src)
        try:
            found = va.source_violations(src)
        except E:
            return  # the lexer itself failed closed
        self.assertIn(want, found)

    def test_exact_g1_payload_is_refused(self):
        found = va.source_violations(G1_PAYLOAD)
        for want in ["interpolated string", "keyword native_decide"]:
            self.assertIn(want, found)
        with self.assertRaises(E):
            va.check_source(G1_PAYLOAD)

    def test_g1_payload_file_is_refused_by_cli(self):
        with tempfile.TemporaryDirectory() as tmp:
            f = Path(tmp) / "pBypass.lean"
            f.write_text(G1_PAYLOAD)
            err = io.StringIO()
            with contextlib.redirect_stderr(err), contextlib.redirect_stdout(io.StringIO()):
                rc = va.main(["check-source", "--file", str(f)])
            self.assertEqual(rc, 2)
            self.assertIn("interpolated string", err.getvalue())

    def test_interpolated_strings(self):
        for src in ['def x := s!"{1 + 1}"', 'def x := m!"a {b} c"', 'def x := f!"{y}"',
                    'def x := toString! "{z}"', 'def x := s!"plain"', 'def x := s!\n  "{y}"']:
            with self.subTest(src=src):
                self.assert_refused(src, "interpolated string")

    def test_nested_string_inside_interpolation_cannot_hide_words(self):
        src = 'def x := s!"{(fun _ => "") (run_cmd)}"'
        self.assert_refused(src, "interpolated string")

    def test_raw_strings(self):
        for src in ['def x := r#"a " b"#', 'def x := r"abc"', 'def x := r##"q"#"##']:
            with self.subTest(src=src):
                self.assert_refused(src, "raw string literal")

    def test_compiled_code_evaluation(self):
        cases = {
            "theorem t : 2 + 2 = 4 := by native_decide": "keyword native_decide",
            "theorem t : 2 + 2 = 4 := by decide +native": "option +native",
            "theorem t : 2 + 2 = 4 := by decide (config := { native := true })": "keyword native",
            "theorem t : 2 + 2 = 4 := Lean.ofReduceBool _ _ rfl": "keyword ofReduceBool",
            "def b := Lean.reduceBool true": "keyword reduceBool",
            "def n := Lean.reduceNat 3": "keyword reduceNat",
            "theorem t : 1 = 1 := Lean.ofReduceNat _ _ rfl": "keyword ofReduceNat",
            "theorem t (x : BitVec 2) : x = x := by bv_decide": "keyword bv_decide",
        }
        for src, want in cases.items():
            with self.subTest(src=src):
                self.assert_refused(src, want)

    def test_io_escape_hatches(self):
        cases = {
            "def x : Unit := unsafeBaseIO (pure ())": "keyword unsafeBaseIO",
            "def x := unsafeIO (pure ())": "keyword unsafeIO",
            "def x := unsafeEIO (pure ())": "keyword unsafeEIO",
            "def x := unsafePerformIO (pure ())": "keyword unsafePerformIO",
            'def w : IO Unit := IO.FS.writeFile "x" "y"': "keyword IO",
            "def e : EIO String Unit := pure ()": "keyword EIO",
            "def b : BaseIO Unit := pure ()": "keyword BaseIO",
            "def q := `(1 + 1)": "syntax quotation",
        }
        for src, want in cases.items():
            with self.subTest(src=src):
                self.assert_refused(src, want)

    def test_legitimate_proofs_still_pass(self):
        fx = ROOT / "tests" / "fixtures" / "PGFixtures"
        for name in ["AlphaA", "AlphaB", "Different",
                     "PPartial", "PHelperA", "PHelperB", "PHelperRenamed"]:
            with self.subTest(name=name):
                self.assertEqual(va.source_violations((fx / f"{name}.lean").read_text()), [])
        for name in ["Sorry", "SorryDef"]:
            with self.subTest(name=name):
                self.assertIn("keyword sorry", va.source_violations((fx / f"{name}.lean").read_text()))
        for name in ["PAxiom", "PFalse"]:
            with self.subTest(name=name):
                self.assertIn("keyword axiom", va.source_violations((fx / f"{name}.lean").read_text()))
        ok = [
            "theorem em (p : Prop) : p ∨ ¬p := Classical.em p",
            "structure P where\n  a : Nat\nderiving instance DecidableEq for P",
            'def greeting : String := "hello"',
            "theorem d : 2 + 2 = 4 := by decide",
            "theorem n (h : ¬ False) : True := trivial",
            "theorem b : (!true) = false := rfl",
            "def c := '\"'\ndef s := \"quote \\\" inside\"",
        ]
        for src in ok:
            with self.subTest(src=src):
                self.assertEqual(va.source_violations(src), [])


# Third-round review H1: `dbg_trace` interpolates its string, the nested quotes
# end the lexer's string early, and guillemets hide `IO`. Compiling this writes a
# forged .olean and exits.
H1_PAYLOAD = (ROOT / "tests" / "check_ast" / "pH1.lean").read_text()


class SourcePolicyH1Tests(unittest.TestCase):
    """Third-round review: `dbg_trace` strings and «guillemet» names (H1, H5)."""

    assert_refused = SourcePolicyBypassTests.assert_refused

    def test_exact_h1_payload_is_refused(self):
        self.assertIn("dbg_trace", H1_PAYLOAD)
        found = va.source_violations(H1_PAYLOAD)
        for want in ["keyword dbg_trace", "{ in string literal"]:
            self.assertIn(want, found)
        with self.assertRaises(E):
            va.check_source(H1_PAYLOAD)

    def test_h1_payload_file_is_refused_by_cli(self):
        err = io.StringIO()
        with contextlib.redirect_stderr(err), contextlib.redirect_stdout(io.StringIO()):
            rc = va.main(["check-source", "--file", str(ROOT / "tests" / "check_ast" / "pH1.lean")])
        self.assertEqual(rc, 2)
        self.assertIn("dbg_trace", err.getvalue())

    def test_guillemet_names(self):
        for src in ["def t : Type := «IO» Unit", "def f := @«unsafeBaseIO»",
                    "theorem t : 1 = 1 := by «native_decide»", "def x := «Nat».succ 0"]:
            with self.subTest(src=src):
                self.assert_refused(src, "«guillemet» name")

    def test_debug_and_panic_forms(self):
        cases = {
            'def f : Nat := dbg_trace "x"; 1': "keyword dbg_trace",
            'def f : Nat := dbgTrace "x" fun _ => 1': "keyword dbgTrace",
            "def f : Nat := dbgTraceIfShared \"x\" 1": "keyword dbgTraceIfShared",
            'def f : Nat := trace "x" 1': "keyword trace",
            "def f : Nat := assert! true; 1": "keyword assert!",
            'def f : Nat := panic! "x"': "keyword panic!",
            "def f : Nat := unreachable!": "keyword unreachable!",
            "def f : Nat := dbg_sleep 1 fun _ => 1": "keyword dbg_sleep",
            "def f : Nat := dbgSleep 1 fun _ => 1": "keyword dbgSleep",
            "def f := Lean.Elab.Command.elabCommand": "keyword Lean",
            "def f := unsafeCast 1": "keyword unsafeCast",
        }
        for src, want in cases.items():
            with self.subTest(src=src):
                self.assert_refused(src, want)

    def test_brace_in_any_string(self):
        for src in ['def x := "{1}"', 'def x := foo "a {b} c"', 'def x := "\\\\{y}"']:
            with self.subTest(src=src):
                self.assert_refused(src, "{ in string literal")
        for src in ['def x := "a \\{ b"', 'def x := "no braces"', "def c := '{'"]:
            with self.subTest(src=src):
                self.assertEqual(va.source_violations(src), [])


class ConfigAndScopeTests(unittest.TestCase):
    def setUp(self):
        self.saved = os.environ.pop("COMMITMENTS_ISSUE", None)

    def tearDown(self):
        os.environ.pop("COMMITMENTS_ISSUE", None)
        if self.saved is not None:
            os.environ["COMMITMENTS_ISSUE"] = self.saved

    def test_commitments_issue_sources(self):
        self.assertEqual(va.commitments_issue(), 2)
        self.assertEqual(
            json.loads((ROOT / "config" / "commitments.json").read_text()), {"commitments_issue": 2}
        )
        os.environ["COMMITMENTS_ISSUE"] = "9"
        self.assertEqual(va.commitments_issue(), 9)
        self.assertEqual(va.commitments_issue(5), 5)
        os.environ["COMMITMENTS_ISSUE"] = "x"
        with self.assertRaises(E):
            va.commitments_issue()

    def test_reveal_scope(self):
        out = va.submission_scope("reveal", ["proofs/oeis_A1.lean"],
                                  ["proofs/oeis_A1.lean", "credits/oeis_A1.json"], None)
        self.assertEqual(out["pid"], "oeis_A1")
        bad = [
            ([], []),
            (["proofs/a.lean", "proofs/b.lean"], ["proofs/a.lean", "proofs/b.lean"]),
            (["proofs/../x.lean"], ["proofs/../x.lean"]),
            (["proofs/Init.lean"], ["proofs/Init.lean"]),
            (["proofs/a.lean"], ["proofs/a.lean", "scripts/verify_attribution.py"]),
            (["proofs/a.lean"], ["proofs/a.lean", "credits/b.json"]),
            (["proofs/sub/a.lean"], ["proofs/sub/a.lean"]),
        ]
        for added, changed in bad:
            with self.subTest(added=added, changed=changed), self.assertRaises(E):
                va.submission_scope("reveal", added, changed, None)

    def test_claim_scope_reads_claim_from_head(self):
        blob = json.dumps(claim_data())
        out = va.submission_scope("claim", ["claims/math0-pr1.json"],
                                  ["claims/math0-pr1.json", "credits/oeis_A320099.json"],
                                  lambda path: blob)
        self.assertEqual(out, {"pid": "oeis_A320099", "path": "claims/math0-pr1.json",
                               "claim_id": "math0-pr1"})
        with self.assertRaises(E):
            va.submission_scope("claim", ["claims/x.json"], ["claims/x.json", ".github/x"],
                                lambda path: blob)

    def test_scope_cli_against_git(self):
        with tempfile.TemporaryDirectory() as tmp:
            repo = Path(tmp)
            git = ["git", "-c", "user.name=t", "-c", "user.email=t@t", "-C", str(repo)]
            subprocess.run(["git", "init", "-q", str(repo)], check=True)
            subprocess.run([*git, "commit", "-q", "--allow-empty", "-m", "base"], check=True)
            base = subprocess.run([*git, "rev-parse", "HEAD"], check=True, capture_output=True,
                                  text=True).stdout.strip()
            (repo / "claims").mkdir()
            (repo / "claims" / "math0-pr1.json").write_text(json.dumps(claim_data()))
            subprocess.run([*git, "add", "."], check=True)
            subprocess.run([*git, "commit", "-q", "-m", "claim"], check=True)
            # The working tree is not consulted: only the head commit's blob is.
            (repo / "claims" / "math0-pr1.json").write_text("garbage")
            old_root = va.REPO_ROOT
            va.REPO_ROOT = repo
            try:
                out = io.StringIO()
                with contextlib.redirect_stdout(out):
                    rc = va.main(["scope", "--kind", "claim", "--base", base, "--head", "HEAD"])
            finally:
                va.REPO_ROOT = old_root
            self.assertEqual(rc, 0)
            self.assertEqual(out.getvalue().split(), [
                "pid=oeis_A320099", "path=claims/math0-pr1.json", "claim_id=math0-pr1"])

    def test_extract_nonce(self):
        self.assertEqual(va.extract_nonce(f"Reveal.\r\nnonce: {NONCE}\r\n"), NONCE)
        for bad in ["", "nonce: abc", f"nonce: {NONCE.upper()}", f"x nonce: {NONCE}"]:
            with self.subTest(bad=bad), self.assertRaises(E):
                va.extract_nonce(bad)


class HttpAdapterTests(unittest.TestCase):
    def test_next_link(self):
        h = '<https://api.github.com/x?page=2>; rel="next", <https://api.github.com/x?page=5>; rel="last"'
        self.assertEqual(va.next_link(h), "https://api.github.com/x?page=2")
        self.assertIsNone(va.next_link('<https://api.github.com/x?page=1>; rel="prev"'))
        self.assertIsNone(va.next_link(None))

    def test_refuses_foreign_urls(self):
        with self.assertRaisesRegex(E, "non-API"):
            va.GitHubClient(None)._request("https://evil.example/x")


if __name__ == "__main__":
    unittest.main()
