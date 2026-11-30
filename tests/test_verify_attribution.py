"""Offline tests for scripts/verify_attribution.py. No network access."""

from __future__ import annotations

import contextlib
import copy
import hashlib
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
    }
    base.update(over)
    return {k: v for k, v in base.items() if v is not ...}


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
    }


class ValidationTests(unittest.TestCase):
    def test_problem_id_rejects_traversal_and_separators(self):
        for bad in ["../x", "a/b", "a.b", ".", "", "1abc", "a b", "a\x00", "x" * 129, None, 5]:
            with self.subTest(bad=bad), self.assertRaises(E):
                va.validate_problem_id(bad)
        self.assertEqual(va.validate_problem_id("oeis_A320099"), "oeis_A320099")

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

    def setUp(self):
        self.h = va.commitment_hash("p1", "alice", NONCE, self.SRC)
        self.token = va.commitment_token("p1", self.h)

    def gh(self, comments):
        return FakeGitHub({"/repos/o/r/issues/1/comments": comments})

    def reveal(self, gh, author="alice"):
        return va.verify_reveal(
            gh, repo="o/r", issue=1, pr_author=author, problem_id="p1",
            nonce=NONCE, source=self.SRC, kernel_expr_sha256=KH_A,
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

    def test_rejects_partial_token(self):
        gh = self.gh([comment(1, "alice", self.token + "ff", "2026-11-01T00:00:00Z")])
        with self.assertRaises(E):
            self.reveal(gh)


class PriorArtTests(unittest.TestCase):
    def test_resolves_pr_author_not_git_author(self):
        gh = FakeGitHub(math0_routes())
        ev = va.verify_prior_art(gh, va.parse_claim("c", claim_data()))
        self.assertEqual(ev.credit_holder, "abu-aska")
        self.assertEqual(va.format_ts(ev.verified_at), "2026-10-29T17:13:28Z")
        self.assertEqual(ev.commit_sha, EARLY)
        self.assertIn("/repos/Foundation-0/math0/pulls/1/commits", gh.calls)

    def test_head_commit_skips_commit_listing(self):
        gh = FakeGitHub(math0_routes(head_sha=HEAD))
        ev = va.verify_prior_art(gh, va.parse_claim("c", claim_data(commit_sha=HEAD)))
        self.assertEqual(ev.credit_holder, "abu-aska")
        self.assertNotIn("/repos/Foundation-0/math0/pulls/1/commits", gh.calls)

    def test_rejects_commit_not_in_pr(self):
        routes = math0_routes()
        routes["/repos/Foundation-0/math0/pulls/2"] = {
            "number": 2, "user": {"login": "mallory"}, "head": {"sha": "3" * 40}
        }
        routes["/repos/Foundation-0/math0/pulls/2/commits"] = [{"sha": "3" * 40}]
        with self.assertRaisesRegex(E, "not part of PR #2"):
            va.verify_prior_art(FakeGitHub(routes), va.parse_claim("c", claim_data(pr_number=2)))

    def test_falls_back_to_repo_owner(self):
        gh = FakeGitHub(math0_routes())
        ev = va.verify_prior_art(gh, va.parse_claim("c", claim_data(pr_number=...)))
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
                va.verify_prior_art(FakeGitHub(math0_routes(**over)), va.parse_claim("c", claim_data()))

    def test_missing_run_fails(self):
        routes = math0_routes()
        del routes["/repos/Foundation-0/math0/actions/runs/40919245873"]
        with self.assertRaisesRegex(E, "404"):
            va.verify_prior_art(FakeGitHub(routes), va.parse_claim("c", claim_data()))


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
        rc, out, _ = self.run_cli("verify-prior-art", str(self.claim), "--credits-dir", str(self.credits))
        self.assertEqual(rc, 0)
        self.assertEqual(json.loads(out)["credit_holder"], "abu-aska")
        self.assertFalse(self.credits.exists())

    def test_apply_then_check_then_replay_fails(self):
        base = ["verify-prior-art", str(self.claim), "--credits-dir", str(self.credits)]
        self.assertEqual(self.run_cli(*base, "--apply")[0], 0)
        rec = json.loads((self.credits / "oeis_A320099.json").read_text())
        self.assertEqual(rec["verified_at"], "2026-10-29T17:13:28Z")
        # Replaying the same evidence is not strictly earlier.
        rc, _, err = self.run_cli(*base, "--apply")
        self.assertEqual(rc, 2)
        self.assertIn("not earlier", err)

    def test_check_mode(self):
        base = ["verify-prior-art", str(self.claim), "--credits-dir", str(self.credits)]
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
                    "--base-ref", "HEAD"]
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
        rc, _, err = self.run_cli("verify-prior-art", str(bad), "--credits-dir", str(self.credits))
        self.assertEqual(rc, 2)
        self.assertIn("claim_id", err)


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
