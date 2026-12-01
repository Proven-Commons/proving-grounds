"""Offline tests for the platform layer: ingest mapping, registry validation,
credit chain, PR headers, submission scopes, and bundle export. No network."""

from __future__ import annotations

import hashlib
import importlib.util
import json
import re
import sys
import tempfile
import unittest
from datetime import datetime, timezone
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent


def _load(name: str, path: Path):
    spec = importlib.util.spec_from_file_location(name, path)
    mod = importlib.util.module_from_spec(spec)
    sys.modules[name] = mod
    spec.loader.exec_module(mod)
    return mod


va = _load("verify_attribution", ROOT / "scripts" / "verify_attribution.py")
ing = _load("ingest_problems", ROOT / "tools" / "ingest_problems.py")
cr = _load("check_registry", ROOT / "tools" / "check_registry.py")
eb = _load("export_bundle", ROOT / "tools" / "export_bundle.py")
bs = _load("build_site", ROOT / "tools" / "build_site.py")
pp = _load("promote_proposal", ROOT / "tools" / "promote_proposal.py")

E = va.VerificationError
KH_A = "a" * 64
KH_B = "b" * 64
NONCE = "0123456789abcdef0123456789abcdef"


def evidence(holder: str, at: str, kh: str = KH_A) -> va.Evidence:
    return va.Evidence(
        problem_id="p1",
        credit_holder=holder,
        verified_at=va.parse_ts(at),
        evidence_type="commit_reveal_comment",
        evidence_repo="o/r",
        evidence_url=f"https://example.invalid/{holder}",
        commit_sha=None,
        kernel_expr_sha256=kh,
    )


def problem_fixture(pid: str = "p1", **overrides) -> dict:
    p = {
        "schema": va.PROBLEM_SCHEMA,
        "id": pid,
        "title": "T",
        "statement": "S",
        "field": "F",
        "scores": {"note": "n"},
        "verification": {"contract": "lean-proof", "mode": "named-theorem",
                         "statement_decl": None, "type_sha256": None},
        "status": "open",
        "source": {"repo": "o/r", "path": "problems/p1.json", "commit": "0" * 40,
                   "license": "MIT", "url": "https://example.invalid/p1",
                   "authors": ["a"], "retrieved": "2026-11-30"},
    }
    p.update(overrides)
    return p


class IngestMappingTests(unittest.TestCase):
    def test_slug_to_id(self):
        self.assertEqual(ing.slug_to_id("uma_", "riemann-hypothesis"), "uma_riemann_hypothesis")
        self.assertEqual(ing.slug_to_id("lts_", "ComplexityTheory.P_ne_NP"),
                         "lts_ComplexityTheory_P_ne_NP")
        # hostile input is sanitized into a valid identifier, never used raw
        self.assertEqual(ing.slug_to_id("x_", "..bad/../etc"), "x_bad_etc")
        self.assertIsNone(ing.slug_to_id("x_", "..."))

    def test_norm_title_strips_articles_and_punctuation(self):
        self.assertEqual(ing.norm_title("The Riemann Hypothesis!"),
                         ing.norm_title("riemann  hypothesis"))
        self.assertEqual(ing.norm_title("abc conjecture"), ing.norm_title("ABC Conjecture?"))

    def test_uma_mapping_validates(self):
        rec = {"slug": "riemann-hypothesis", "title": "The Riemann Hypothesis",
               "statement_plain": "All nontrivial zeros have Re = 1/2.",
               "field": "Analytic Number Theory", "year_posed": 1859,
               "originators": ["Bernhard Riemann"], "millennium_prize": True,
               "status": "open", "difficulty": 99, "centrality": 100,
               "tractability": 8, "css": 89.9, "rank": 1, "tags": ["zeta"],
               "subfields": ["L-functions"]}
        p = ing.uma_to_problem(rec, "c" * 40, "2026-11-30")
        va.validate_problem(p)
        self.assertEqual(p["id"], "uma_riemann_hypothesis")
        self.assertEqual(p["prize"]["amount_usd"], 1_000_000)
        self.assertEqual(p["status"], "open")

    def test_mega_mapping_listed_for_non_lean_pillars(self):
        rec = {"id": "PHIL-001", "name": "Hard problem of consciousness",
               "macro_pillar": "Philosophy, Social & Humanities",
               "superdomain": "Philosophy", "subdomain": "Philosophy of Mind",
               "problem_type": "Paradox / Foundational Apory",
               "epistemic_class": "Normative-Philosophical",
               "year_formulated": 1990, "originator": "Chalmers",
               "status_2026": "Completely Open", "ai_verification_nov2026": "",
               "registry_source": "Philpapers", "core_question": "Why is there something?",
               "formal_expression": "", "difficulty_score": 10, "tractability_2050": 2,
               "civilizational_impact": 8, "interdisciplinarity_index": 9,
               "primary_bottleneck": "Conceptual", "competing_approaches": "",
               "closest_progress_2026": "", "raw_links": ["https://example.invalid/x"],
               "industries": "", "scale_regime": "Conceptual", "prize_or_initiative": "None",
               "verification_type": "Philosophical Consensus", "contrast_axis": ""}
        p = ing.mega_to_problem(rec, "d" * 40, "2026-11-30")
        va.validate_problem(p)
        self.assertEqual(p["id"], "mega_PHIL_001")
        self.assertEqual(p["verification"]["contract"], "listed")
        self.assertEqual(p["status"], "listed")

    def test_lts_mapping_kinds(self):
        base = {"fields": ["Number Theory"], "id": "ABC.abc", "prize": None,
                "solved": False, "title": "abc conjecture"}
        p = ing.lts_to_problem({**base, "kind": "open"}, "wikipedia", "e" * 40, "2026-11-30")
        va.validate_problem(p)
        self.assertEqual(p["status"], "open")
        self.assertEqual(p["id"], "lts_ABC_abc")
        p2 = ing.lts_to_problem({**base, "kind": "unformalized"}, "opg", "e" * 40, "2026-11-30")
        self.assertEqual(p2["status"], "needs-statement")


class ValidateProblemTests(unittest.TestCase):
    def test_good(self):
        va.validate_problem(problem_fixture())

    def test_pinned_mode_rules(self):
        bad = problem_fixture()
        bad["verification"] = {"contract": "lean-proof", "mode": "pinned-statement",
                               "statement_decl": "wrong_name", "type_sha256": KH_A}
        with self.assertRaisesRegex(E, "pinned-statement"):
            va.validate_problem(bad)
        good = problem_fixture()
        good["verification"] = {"contract": "lean-proof", "mode": "pinned-statement",
                                "statement_decl": "p1_target", "type_sha256": KH_A}
        va.validate_problem(good)

    def test_named_mode_rejects_statement_fields(self):
        bad = problem_fixture()
        bad["verification"]["type_sha256"] = KH_A
        with self.assertRaisesRegex(E, "named-theorem"):
            va.validate_problem(bad)

    def test_license_allowlist(self):
        bad = problem_fixture()
        bad["source"]["license"] = "GPL-3.0"
        with self.assertRaisesRegex(E, "license"):
            va.validate_problem(bad)

    def test_reserved_ids(self):
        for pid in ["index", "schema", "Init", "PGStatements"]:
            with self.subTest(pid=pid), self.assertRaisesRegex(E, "reserved"):
                va.validate_problem_id(pid)

    def test_listed_contract_must_be_listed_status(self):
        bad = problem_fixture()
        bad["verification"]["contract"] = "listed"
        with self.assertRaisesRegex(E, "listed"):
            va.validate_problem(bad)


class ChainTests(unittest.TestCase):
    def test_chain_links_and_head(self):
        rec = va.apply_evidence(None, evidence("alice", "2026-11-01T00:00:00Z"))
        va.verify_chain(rec)
        self.assertEqual(len(rec["chain"]), 1)
        self.assertIsNone(rec["chain"][0]["prev_sha256"])
        self.assertEqual(rec["head_sha256"], rec["chain"][0]["entry_sha256"])
        rec2 = va.apply_evidence(rec, evidence("bob", "2026-10-01T00:00:00Z", kh=KH_B))
        va.verify_chain(rec2)
        self.assertEqual(rec2["chain"][1]["prev_sha256"], rec["chain"][0]["entry_sha256"])
        self.assertEqual(rec2["head_sha256"], rec2["chain"][1]["entry_sha256"])
        self.assertEqual(rec2["history"][0]["previous_holder"], "alice")

    def test_tampered_chain_detected(self):
        rec = va.apply_evidence(None, evidence("alice", "2026-11-01T00:00:00Z"))
        bad = json.loads(json.dumps(rec))
        bad["chain"][0]["credit_holder"] = "mallory"
        with self.assertRaisesRegex(E, "hash mismatch"):
            va.verify_chain(bad)
        bad2 = json.loads(json.dumps(rec))
        bad2["head_sha256"] = "0" * 64
        with self.assertRaisesRegex(E, "head"):
            va.verify_chain(bad2)

    def test_old_schema_rejected(self):
        with self.assertRaisesRegex(E, "schema"):
            va.verify_chain({"problem_id": "p1", "chain": [], "head_sha256": "x"})
        with self.assertRaisesRegex(E, "chain schema"):
            va.apply_evidence({"problem_id": "p1", "credit_holder": "a",
                               "verified_at": "2026-11-01T00:00:00Z"},
                              evidence("b", "2026-10-01T00:00:00Z"))

    def test_submitted_by_recorded(self):
        ev = evidence("alice", "2026-11-01T00:00:00Z")
        ev = va.Evidence(**{**ev.__dict__, "agent": "claude-code", "model": "claude-x"})
        rec = va.apply_evidence(None, ev)
        self.assertEqual(rec["submitted_by"],
                         {"principal": "alice", "agent": "claude-code", "model": "claude-x"})


class HeaderTests(unittest.TestCase):
    def test_extract_headers(self):
        body = "Some text\nnonce: " + NONCE + "\nAgent: claude-code\nmodel: claude-fable-5-2\n"
        h = va.extract_headers(body)
        self.assertEqual(h, {"nonce": NONCE, "agent": "claude-code", "model": "claude-fable-5-2"})

    def test_missing_nonce(self):
        with self.assertRaisesRegex(E, "nonce"):
            va.extract_headers("agent: x\n")

    def test_duplicate_nonce(self):
        with self.assertRaisesRegex(E, "more than one"):
            va.extract_headers(f"nonce: {NONCE}\nnonce: {NONCE}\n")

    def test_bad_agent_chars(self):
        with self.assertRaisesRegex(E, "agent"):
            va.extract_headers(f"nonce: {NONCE}\nagent: bad`agent\n")


class ScopeTests(unittest.TestCase):
    def blob(self, path: str) -> str:
        if path.endswith(".lean"):
            return "theorem t : True := trivial\n"
        return json.dumps(problem_fixture("p1"))

    def test_problem_scope_allows_index_and_lock_and_statement(self):
        out = va.submission_scope(
            "problem",
            ["problems/p1.json", "problems/index.json", "statements/PGStatements/p1.lean"],
            ["problems/p1.json", "problems/index.json", "problems/sources.lock.json",
             "statements/PGStatements/p1.lean"],
            self.blob,
        )
        self.assertEqual(out["pid"], "p1")

    def test_problem_scope_rejects_extra(self):
        with self.assertRaisesRegex(E, "may only change"):
            va.submission_scope("problem", ["problems/p1.json"],
                                ["problems/p1.json", "scripts/verify_attribution.py"], self.blob)

    def test_index_and_schema_are_not_submissions(self):
        with self.assertRaisesRegex(E, "exactly one"):
            va.submission_scope("problem", ["problems/index.json"],
                                ["problems/index.json"], self.blob)

    def test_statement_scope(self):
        out = va.submission_scope(
            "statement",
            ["statements/PGStatements/p1.lean"],
            ["statements/PGStatements/p1.lean", "problems/p1.json", "problems/index.json"],
            self.blob,
        )
        self.assertEqual(out["pid"], "p1")

    def test_proposal_scope(self):
        out = va.submission_scope("proposal", ["problems/proposals/my-idea.json"],
                                  ["problems/proposals/my-idea.json"], self.blob)
        self.assertEqual(out["slug"], "my-idea")


class RegistryCheckTests(unittest.TestCase):
    def test_repo_registry_is_consistent(self):
        rc = cr.main(["--root", str(ROOT)])
        self.assertEqual(rc, 0)

    def test_detects_stale_index(self):
        with tempfile.TemporaryDirectory() as d:
            probs = Path(d) / "problems"
            probs.mkdir()
            (probs / "p1.json").write_text(json.dumps(problem_fixture("p1")))
            (probs / "index.json").write_text(json.dumps({"schema": ing.INDEX_SCHEMA,
                                                            "problems": []}))
            (probs / "sources.lock.json").write_text(json.dumps({"totals": {"imported": 1}}))
            rc = cr.main(["--root", d])
            self.assertEqual(rc, 2)


class PinnedStatementTests(unittest.TestCase):
    """Registry side of the pinned statements. The kexpr-v3 hashes themselves
    are recomputed with Lean by tests/pinned_statements_selftest.sh."""

    PINNED = {
        "uma_goldbach_conjecture":
            "34320845e043f22a687406922caef57d7fef5c0f5bc0c10b995d7010c10f85b3",
        "uma_twin_prime_conjecture":
            "dc18936266a20a6735b4d662b5f45623945a0973983088702385b29ced66a2d7",
        "uma_legendre_conjecture":
            "9d7e16dc086a980bd9f10ff88f7060dbfff7ceb80f9d58395fc4c4bb1652b66b",
    }

    def test_pins_recorded_in_registry_and_index(self):
        index = json.loads((ROOT / "problems" / "index.json").read_text(encoding="utf-8"))
        by_id = {e["id"]: e for e in index["problems"]}
        for pid, want in self.PINNED.items():
            with self.subTest(pid=pid):
                data = va.validate_problem(json.loads(
                    (ROOT / "problems" / f"{pid}.json").read_text(encoding="utf-8")))
                v = data["verification"]
                self.assertEqual(v["mode"], "pinned-statement")
                self.assertEqual(v["contract"], "lean-proof")
                self.assertEqual(v["statement_decl"], f"{pid}_target")
                self.assertEqual(v["type_sha256"], want)
                self.assertEqual(data["status"], "open")
                self.assertEqual(by_id[pid]["mode"], "pinned-statement")

    def test_statement_files_are_pure_init_and_pass_source_gate(self):
        for pid in self.PINNED:
            with self.subTest(pid=pid):
                path = ROOT / "statements" / "PGStatements" / f"{pid}.lean"
                text = path.read_text(encoding="utf-8")
                self.assertRegex(text, rf"(?m)^def {pid}_target : Prop :=")
                self.assertNotRegex(text, r"(?m)^\s*import\b")
                code = re.sub(r"(?s)/-.*?-/", " ", text)
                code = re.sub(r"--[^\n]*", " ", code)
                for banned in ("sorry", "axiom", "Classical", "Mathlib", "native_decide"):
                    self.assertNotIn(banned, code)
                va.check_source(text)

    def test_pins_present_in_registry(self):
        pinned = set()
        for path in (ROOT / "problems").glob("*.json"):
            if path.name in {"index.json", "sources.lock.json", "schema.json"}:
                continue
            if json.loads(path.read_text(encoding="utf-8"))["verification"]["mode"] \
                    == "pinned-statement":
                pinned.add(path.stem)
        self.assertLessEqual(set(self.PINNED), pinned)


class BundleTests(unittest.TestCase):
    def test_bundle_shape_and_links(self):
        problem = problem_fixture("p1")
        rec = va.apply_evidence(None, evidence("alice", "2026-11-01T00:00:00Z"))
        bundle = eb.build_bundle(problem, rec, [])
        self.assertEqual(bundle["format"], eb.BUNDLE_FORMAT)
        self.assertEqual(bundle["current_holder"], "alice")
        self.assertEqual(len(bundle["records"]), 1)
        r0 = bundle["records"][0]
        self.assertEqual(r0["kind"], "contribution.accepted")
        self.assertIsNone(r0["previous"])
        self.assertEqual(r0["id"], eb.record_id(r0))
        self.assertEqual(bundle["head"], r0["id"])
        # a dispute appends a contribution.disputed record linked to the head
        bundle2 = eb.build_bundle(problem, rec, [{
            "problem_id": "p1", "filed_by": "bob", "filed_at": "2026-11-02T00:00:00Z",
            "reason": "stolen", "evidence_url": "https://example.invalid/d"}])
        self.assertEqual(bundle2["records"][1]["kind"], "contribution.disputed")
        self.assertEqual(bundle2["records"][1]["previous"], r0["id"])

    def test_bundle_rejects_tampered_chain(self):
        problem = problem_fixture("p1")
        rec = va.apply_evidence(None, evidence("alice", "2026-11-01T00:00:00Z"))
        rec["chain"][0]["credit_holder"] = "mallory"
        with self.assertRaises(E):
            eb.build_bundle(problem, rec, [])


def rehash(record: dict) -> dict:
    """Recompute every entry hash and the head after editing chain entries."""
    prev = None
    for entry in record["chain"]:
        entry["prev_sha256"] = prev
        body = {k: v for k, v in entry.items() if k != "entry_sha256"}
        entry["entry_sha256"] = hashlib.sha256(va.canonical_json(body).encode()).hexdigest()
        prev = entry["entry_sha256"]
    record["head_sha256"] = prev
    return record


class AxiomProfileTests(unittest.TestCase):
    def test_profile_recorded_in_chain_entry(self):
        rec = va.apply_evidence(None, evidence("alice", "2026-11-01T00:00:00Z"))
        self.assertEqual(rec["chain"][0]["axiom_profile"], "default")
        ev = va.Evidence(**{**evidence("bob", "2026-10-01T00:00:00Z").__dict__,
                            "axiom_profile": "constructive"})
        rec2 = va.apply_evidence(rec, ev)
        va.verify_chain(rec2)
        self.assertEqual(rec2["chain"][1]["axiom_profile"], "constructive")
        self.assertEqual(va.entry_axiom_profile(rec2["chain"][1]), "constructive")

    def test_profile_is_hash_committed(self):
        rec = va.apply_evidence(None, evidence("alice", "2026-11-01T00:00:00Z"))
        bad = json.loads(json.dumps(rec))
        bad["chain"][0]["axiom_profile"] = "constructive"
        with self.assertRaisesRegex(E, "hash mismatch"):
            va.verify_chain(bad)

    def test_legacy_entry_without_profile_reads_as_default(self):
        rec = va.apply_evidence(None, evidence("alice", "2026-11-01T00:00:00Z"))
        legacy = json.loads(json.dumps(rec))
        del legacy["chain"][0]["axiom_profile"]
        rehash(legacy)
        va.verify_chain(legacy)
        self.assertEqual(va.entry_axiom_profile(legacy["chain"][0]), "default")
        # A new entry appends cleanly onto a legacy chain.
        rec2 = va.apply_evidence(legacy, evidence("bob", "2026-10-01T00:00:00Z", kh=KH_B))
        va.verify_chain(rec2)
        self.assertNotIn("axiom_profile", rec2["chain"][0])
        self.assertEqual(rec2["chain"][1]["axiom_profile"], "default")

    def test_unknown_profile_rejected(self):
        rec = va.apply_evidence(None, evidence("alice", "2026-11-01T00:00:00Z"))
        for value in ("classical", "", None, 1):
            bad = json.loads(json.dumps(rec))
            bad["chain"][0]["axiom_profile"] = value
            rehash(bad)
            with self.assertRaisesRegex(E, "axiom_profile must be one of"):
                va.verify_chain(bad)
        ev = va.Evidence(**{**evidence("alice", "2026-11-01T00:00:00Z").__dict__,
                            "axiom_profile": "classical"})
        with self.assertRaisesRegex(E, "axiom_profile"):
            va.apply_evidence(None, ev)

    def test_cli_flag(self):
        base = ["verify-reveal", "--repo", "o/r", "--pr-author", "a", "--problem-id", "p1",
                "--nonce", NONCE, "--file", "x.lean", "--kernel-expr-sha256", KH_A]
        self.assertEqual(va.build_parser().parse_args(base).axiom_profile, "default")
        args = va.build_parser().parse_args([*base, "--axiom-profile", "constructive"])
        self.assertEqual(args.axiom_profile, "constructive")
        with tempfile.TemporaryFile("w+") as err:
            saved, sys.stderr = sys.stderr, err
            try:
                with self.assertRaises(SystemExit):
                    va.build_parser().parse_args([*base, "--axiom-profile", "classical"])
            finally:
                sys.stderr = saved

    def test_verify_ledger_checks_profile(self):
        rec = va.apply_evidence(None, evidence("alice", "2026-11-01T00:00:00Z"))
        ev = va.Evidence(**{**evidence("bob", "2026-10-01T00:00:00Z").__dict__,
                            "axiom_profile": "constructive"})
        rec = va.apply_evidence(rec, ev)
        with tempfile.TemporaryDirectory() as d, tempfile.TemporaryFile("w+") as out:
            credits = Path(d) / "credits"
            credits.mkdir()
            (credits / "p1.json").write_text(va.render_record(rec))
            saved, sys.stdout, sys.stderr = (sys.stdout, sys.stderr), out, out
            try:
                ok = va._verify_ledger(credits, Path(d) / "no-problems")
                bad = json.loads(json.dumps(rec))
                bad["chain"][1]["axiom_profile"] = "classical"
                (credits / "p1.json").write_text(va.render_record(rehash(bad)))
                rc_bad = va._verify_ledger(credits, Path(d) / "no-problems")
            finally:
                sys.stdout, sys.stderr = saved
            out.seek(0)
            log = out.read()
        self.assertEqual(ok, 0)
        self.assertIn("axiom profile constructive", log)
        self.assertEqual(rc_bad, 2)
        self.assertIn("axiom_profile must be one of", log)


if __name__ == "__main__":
    unittest.main()


class ChainBindingTests(unittest.TestCase):
    def test_record_fields_must_match_last_accepted_entry(self):
        rec = va.apply_evidence(None, evidence("alice", "2026-11-01T00:00:00Z"))
        forged = json.loads(json.dumps(rec))
        forged["credit_holder"] = "mallory"
        with self.assertRaisesRegex(E, "does not match the last accepted"):
            va.verify_chain(forged)

    def test_unknown_entry_kind_rejected(self):
        rec = va.apply_evidence(None, evidence("alice", "2026-11-01T00:00:00Z"))
        bad = json.loads(json.dumps(rec))
        bad["chain"][0]["kind"] = "contribution.forged"
        body = {k: v for k, v in bad["chain"][0].items() if k != "entry_sha256"}
        bad["chain"][0]["entry_sha256"] = hashlib.sha256(
            va.canonical_json(body).encode()).hexdigest()
        bad["head_sha256"] = bad["chain"][0]["entry_sha256"]
        with self.assertRaisesRegex(E, "unknown kind"):
            va.verify_chain(bad)


class ScopeBindingTests(unittest.TestCase):
    def test_problem_scope_binds_filename_to_id(self):
        def blob(path):
            return json.dumps(problem_fixture("other"))
        with self.assertRaisesRegex(E, "declares id"):
            va.submission_scope("problem", ["problems/p1.json"], ["problems/p1.json"], blob)


class PromoteTests(unittest.TestCase):
    def _root(self, d: str) -> Path:
        root = Path(d)
        probs = root / "problems"
        (probs / "proposals").mkdir(parents=True)
        (root / "credits").mkdir()
        (root / "disputes").mkdir()
        (probs / "p1.json").write_text(json.dumps(problem_fixture("p1")))
        (probs / "proposals" / "idea.json").write_text(json.dumps(problem_fixture("p2")))
        (probs / "sources.lock.json").write_text(json.dumps({
            "sources": [{"repo": "o/r", "commit": "0" * 40, "stats": {"imported": 1}}],
            "totals": {"imported": 1},
        }))
        return root

    def test_promote_keeps_registry_consistent(self):
        with tempfile.TemporaryDirectory() as d:
            root = self._root(d)
            self.assertEqual(pp.main(["idea", "--root", str(root)]), 0)
            self.assertTrue((root / "problems" / "p2.json").exists())
            self.assertFalse((root / "problems" / "proposals" / "idea.json").exists())
            self.assertEqual(cr.main(["--root", str(root)]), 0)

    def test_promote_rejects_traversal_slug(self):
        with tempfile.TemporaryDirectory() as d:
            root = self._root(d)
            self.assertEqual(pp.main(["../p1", "--root", str(root)]), 2)
            self.assertTrue((root / "problems" / "p1.json").exists())


class RegistryHardeningTests(unittest.TestCase):
    def _root(self, d: str) -> Path:
        root = Path(d)
        probs = root / "problems"
        probs.mkdir()
        (root / "credits").mkdir()
        (root / "disputes").mkdir()
        (probs / "p1.json").write_text(json.dumps(problem_fixture("p1")))
        (probs / "sources.lock.json").write_text(json.dumps({
            "sources": [{"repo": "o/r", "commit": "0" * 40, "stats": {"imported": 1}}],
            "totals": {"imported": 1},
        }))
        return root

    def test_lock_commit_drift_detected(self):
        with tempfile.TemporaryDirectory() as d:
            root = self._root(d)
            lock = json.loads((root / "problems" / "sources.lock.json").read_text())
            lock["sources"][0]["commit"] = "f" * 40
            (root / "problems" / "sources.lock.json").write_text(json.dumps(lock))
            self.assertEqual(cr.main(["--root", str(root), "--no-index"]), 2)

    def test_statement_comment_does_not_count_as_definition(self):
        with tempfile.TemporaryDirectory() as d:
            root = self._root(d)
            p = problem_fixture("p1")
            p["verification"] = {"contract": "lean-proof", "mode": "pinned-statement",
                                 "statement_decl": "p1_target", "type_sha256": KH_A}
            (root / "problems" / "p1.json").write_text(json.dumps(p))
            stmt = root / "statements" / "PGStatements"
            stmt.mkdir(parents=True)
            (stmt / "p1.lean").write_text("-- def p1_target : Prop := True\n")
            self.assertEqual(cr.main(["--root", str(root), "--no-index"]), 2)

    def test_duplicate_proposal_ids_detected(self):
        with tempfile.TemporaryDirectory() as d:
            root = self._root(d)
            prop = root / "problems" / "proposals"
            prop.mkdir()
            (prop / "a.json").write_text(json.dumps(problem_fixture("p9")))
            (prop / "b.json").write_text(json.dumps(problem_fixture("p9")))
            self.assertEqual(cr.main(["--root", str(root), "--no-index"]), 2)


class SiteHardeningTests(unittest.TestCase):
    def _root(self, d: str) -> Path:
        root = Path(d)
        probs = root / "problems"
        probs.mkdir()
        (root / "credits").mkdir()
        (root / "disputes").mkdir()
        p = problem_fixture("p1")
        p["references"] = ["javascript:alert(1)", "https://example.invalid/x"]
        (probs / "p1.json").write_text(json.dumps(p))
        return root

    def test_non_https_references_render_as_text(self):
        with tempfile.TemporaryDirectory() as d:
            root = self._root(d)
            data = bs.load_all(root)
            page_html = bs.build_problem_page("p1", data["problems"]["p1"], data)
            self.assertNotIn("href='javascript:", page_html)
            self.assertIn("<li>javascript:alert(1)</li>", page_html)
            self.assertIn("href='https://example.invalid/x'", page_html)

    def test_orphan_credit_rejected(self):
        with tempfile.TemporaryDirectory() as d:
            root = self._root(d)
            rec = va.apply_evidence(None, evidence("alice", "2026-11-01T00:00:00Z"))
            rec["problem_id"] = "ghost"
            rec["chain"][0]["problem_id"] = "ghost"
            body = {k: v for k, v in rec["chain"][0].items() if k != "entry_sha256"}
            rec["chain"][0]["entry_sha256"] = hashlib.sha256(
                va.canonical_json(body).encode()).hexdigest()
            rec["head_sha256"] = rec["chain"][0]["entry_sha256"]
            (root / "credits" / "ghost.json").write_text(json.dumps(rec))
            with self.assertRaisesRegex(E, "not registered"):
                bs.load_all(root)


class IngestHardeningTests(unittest.TestCase):
    def test_uma_non_open_status_not_imported(self):
        rec = {"slug": "solved-one", "status": "solved", "title": "T",
               "statement_plain": "S", "field": "F"}
        self.assertIsNone(ing.uma_to_problem(rec, "0" * 40, "2026-11-30"))

    def test_bundle_rejects_mismatched_credit(self):
        rec = va.apply_evidence(None, evidence("alice", "2026-11-01T00:00:00Z"))
        with self.assertRaisesRegex(E, "different problem_id"):
            eb.build_bundle(problem_fixture("p2"), rec, [])

    def test_bundle_rejects_mismatched_dispute(self):
        with self.assertRaisesRegex(E, "different problem_id"):
            eb.build_bundle(problem_fixture("p1"), None, [{
                "problem_id": "p2", "filed_by": "bob",
                "filed_at": "2026-11-02T00:00:00Z", "reason": "r",
                "evidence_url": "https://example.invalid/e",
            }])
