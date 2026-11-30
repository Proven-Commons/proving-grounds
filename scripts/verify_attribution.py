#!/usr/bin/env python3
"""Attribution verifier for proving-grounds.

Every credit timestamp comes from a GitHub server-set field bound to an
immutable artifact: an unedited commitment comment (Pipeline A) or a completed
GitHub Actions run (Pipeline B). Git author/committer names and dates are never
read.

Pure logic (validation, normalization, hashing, evidence checks, ledger
updates) is separate from `GitHubClient`, the only code that does HTTP.

Standard library only. Python 3.11+.
"""

from __future__ import annotations

import argparse
import hashlib
import json
import os
import re
import subprocess
import sys
import urllib.error
import urllib.parse
import urllib.request
from dataclasses import dataclass
from datetime import datetime, timezone
from pathlib import Path
from typing import Any, Iterator, Protocol

REPO_ROOT = Path(__file__).resolve().parent.parent

# ---------------------------------------------------------------------------
# Data shapes
# ---------------------------------------------------------------------------


class VerificationError(Exception):
    """Evidence or input failed a check. Always fatal; never retried."""


@dataclass(frozen=True)
class Comment:
    """An issue comment as returned by the GitHub REST API."""

    id: int
    login: str
    body: str
    created_at: datetime
    updated_at: datetime
    html_url: str


@dataclass(frozen=True)
class ActionsRun:
    id: int
    repo_full_name: str
    status: str
    conclusion: str | None
    head_sha: str
    created_at: datetime
    html_url: str


@dataclass(frozen=True)
class PullRequest:
    number: int
    author: str
    head_sha: str


@dataclass(frozen=True)
class Claim:
    """A retroactive prior-art claim, `claims/<claim_id>.json`."""

    claim_id: str
    problem_id: str
    evidence_repo: str
    actions_run_id: int
    pr_number: int | None
    commit_sha: str
    kernel_expr_sha256: str


@dataclass(frozen=True)
class Evidence:
    """A verified attribution, ready to compare against the ledger."""

    problem_id: str
    credit_holder: str
    verified_at: datetime
    evidence_type: str
    evidence_repo: str
    evidence_url: str
    commit_sha: str | None
    kernel_expr_sha256: str
    commitment_sha256: str | None = None

    def to_record_fields(self) -> dict[str, Any]:
        fields: dict[str, Any] = {
            "problem_id": self.problem_id,
            "credit_holder": self.credit_holder,
            "verified_at": format_ts(self.verified_at),
            "evidence_type": self.evidence_type,
            "evidence_repo": self.evidence_repo,
            "evidence_url": self.evidence_url,
            "commit_sha": self.commit_sha,
            "kernel_expr_sha256": self.kernel_expr_sha256,
        }
        if self.commitment_sha256 is not None:
            fields["commitment_sha256"] = self.commitment_sha256
        return fields


EVIDENCE_ACTIONS_RUN = "github_actions_run"
EVIDENCE_COMMIT_REVEAL = "commit_reveal_comment"
STATUS_DUPLICATE = "superseded_duplicate"
STATUS_INDEPENDENT = "independent_proof"

# ---------------------------------------------------------------------------
# Validation
# ---------------------------------------------------------------------------

# problem_id doubles as a Lean module and declaration name, so it must be a
# plain identifier. No dots, slashes, or leading digits: no path traversal.
PROBLEM_ID_RE = re.compile(r"[A-Za-z][A-Za-z0-9_]{0,127}")
CLAIM_ID_RE = re.compile(r"[A-Za-z0-9][A-Za-z0-9_-]{0,127}")
REPO_RE = re.compile(r"[A-Za-z0-9](?:[A-Za-z0-9-]{0,38})/[A-Za-z0-9._-]{1,100}")
LOGIN_RE = re.compile(r"[A-Za-z0-9](?:[A-Za-z0-9-]{0,38})(?:\[bot\])?")
COMMIT_SHA_RE = re.compile(r"[0-9a-f]{7,40}")
FULL_SHA_RE = re.compile(r"[0-9a-f]{40}")
SHA256_RE = re.compile(r"[0-9a-f]{64}")
NONCE_RE = re.compile(r"[0-9a-f]{32,128}")

CLAIM_KEYS_REQUIRED = {
    "problem_id",
    "evidence_repo",
    "actions_run_id",
    "commit_sha",
    "kernel_expr_sha256",
}
CLAIM_KEYS_OPTIONAL = {"pr_number"}


def _check(pattern: re.Pattern[str], value: object, what: str) -> str:
    if not isinstance(value, str) or not pattern.fullmatch(value):
        raise VerificationError(f"invalid {what}: {value!r}")
    return value


def validate_problem_id(value: object) -> str:
    return _check(PROBLEM_ID_RE, value, "problem_id")


def validate_claim_id(value: object) -> str:
    return _check(CLAIM_ID_RE, value, "claim_id")


def validate_repo(value: object) -> str:
    repo = _check(REPO_RE, value, "repository")
    if repo.split("/")[1] in (".", ".."):
        raise VerificationError(f"invalid repository: {value!r}")
    return repo


def validate_login(value: object) -> str:
    return _check(LOGIN_RE, value, "GitHub login")


def validate_commit_sha(value: object) -> str:
    return _check(COMMIT_SHA_RE, value, "commit_sha (7-40 lowercase hex)")


def validate_sha256(value: object, what: str = "kernel_expr_sha256") -> str:
    return _check(SHA256_RE, value, f"{what} (64 lowercase hex)")


def validate_nonce(value: object) -> str:
    return _check(NONCE_RE, value, "nonce (32-128 lowercase hex)")


def _positive_int(value: object, what: str) -> int:
    if isinstance(value, bool) or not isinstance(value, int) or value <= 0:
        raise VerificationError(f"invalid {what}: {value!r}")
    return value


def parse_claim(claim_id: str, data: object) -> Claim:
    validate_claim_id(claim_id)
    if not isinstance(data, dict):
        raise VerificationError("claim must be a JSON object")
    keys = set(data)
    missing = CLAIM_KEYS_REQUIRED - keys
    unknown = keys - CLAIM_KEYS_REQUIRED - CLAIM_KEYS_OPTIONAL
    if missing:
        raise VerificationError(f"claim missing keys: {sorted(missing)}")
    if unknown:
        raise VerificationError(f"claim has unknown keys: {sorted(unknown)}")
    pr_number = data.get("pr_number")
    return Claim(
        claim_id=claim_id,
        problem_id=validate_problem_id(data["problem_id"]),
        evidence_repo=validate_repo(data["evidence_repo"]),
        actions_run_id=_positive_int(data["actions_run_id"], "actions_run_id"),
        pr_number=None if pr_number is None else _positive_int(pr_number, "pr_number"),
        commit_sha=validate_commit_sha(data["commit_sha"]),
        kernel_expr_sha256=validate_sha256(data["kernel_expr_sha256"]),
    )


def load_claim(path: Path) -> Claim:
    if path.suffix != ".json":
        raise VerificationError(f"claim file must end in .json: {path}")
    try:
        data = json.loads(path.read_text(encoding="utf-8"))
    except (OSError, json.JSONDecodeError) as exc:
        raise VerificationError(f"cannot read claim {path}: {exc}") from exc
    return parse_claim(path.stem, data)


# ---------------------------------------------------------------------------
# Timestamps
# ---------------------------------------------------------------------------


def parse_ts(value: object) -> datetime:
    """Parse an ISO-8601 timestamp that carries an explicit UTC offset."""
    if not isinstance(value, str):
        raise VerificationError(f"timestamp must be a string: {value!r}")
    text = value[:-1] + "+00:00" if value.endswith("Z") else value
    try:
        ts = datetime.fromisoformat(text)
    except ValueError as exc:
        raise VerificationError(f"invalid timestamp: {value!r}") from exc
    if ts.tzinfo is None:
        raise VerificationError(f"timestamp lacks a UTC offset: {value!r}")
    return ts.astimezone(timezone.utc)


def format_ts(ts: datetime) -> str:
    return ts.astimezone(timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ")


# ---------------------------------------------------------------------------
# Lean source normalization and commitments
# ---------------------------------------------------------------------------

_IDENT_CHAR_RE = re.compile(r"[\w.'!?]")
_CHAR_LIT_RE = re.compile(r"'(?:\\(?:x[0-9a-fA-F]{2}|u[0-9a-fA-F]{4}|.)|[^\\'\n])'")
_RAW_STR_RE = re.compile(r'r(#*)"')


def normalize_lean(source: str) -> str:
    """Strip `--` and nested `/- -/` comments; collapse whitespace outside literals.

    String, raw-string, char literals and «guillemet» names are copied
    verbatim, so comment markers inside them survive. Each removed comment
    becomes a single space.
    """
    out: list[str] = []
    i, n = 0, len(source)

    def prev_is_ident() -> bool:
        return i > 0 and bool(_IDENT_CHAR_RE.match(source[i - 1]))

    def space() -> None:
        if out and out[-1] != " ":
            out.append(" ")

    while i < n:
        c = source[i]
        if source.startswith("--", i):
            j = source.find("\n", i)
            i = n if j < 0 else j
            space()
        elif source.startswith("/-", i):
            depth, j = 1, i + 2
            while j < n and depth:
                if source.startswith("/-", j):
                    depth, j = depth + 1, j + 2
                elif source.startswith("-/", j):
                    depth, j = depth - 1, j + 2
                else:
                    j += 1
            if depth:
                raise VerificationError("unterminated block comment")
            i = j
            space()
        elif c == "r" and not prev_is_ident() and (m := _RAW_STR_RE.match(source, i)):
            end = source.find('"' + m.group(1), m.end())
            if end < 0:
                raise VerificationError("unterminated raw string literal")
            j = end + 1 + len(m.group(1))
            out.append(source[i:j])
            i = j
        elif c == '"':
            j = i + 1
            while j < n and source[j] != '"':
                j += 2 if source[j] == "\\" else 1
            if j >= n:
                raise VerificationError("unterminated string literal")
            out.append(source[i : j + 1])
            i = j + 1
        elif c == "'" and not prev_is_ident() and (m := _CHAR_LIT_RE.match(source, i)):
            out.append(m.group(0))
            i = m.end()
        elif c == "«":
            j = source.find("»", i)
            if j < 0:
                raise VerificationError("unterminated «name»")
            out.append(source[i : j + 1])
            i = j + 1
        elif c.isspace():
            while i < n and source[i].isspace():
                i += 1
            space()
        else:
            out.append(c)
            i += 1
    return "".join(out).strip(" ")


def commitment_hash(problem_id: str, handle: str, nonce: str, source: str) -> str:
    """H = SHA-256(problem_id \\n handle.lower() \\n nonce \\n normalized_source)."""
    validate_problem_id(problem_id)
    validate_login(handle)
    validate_nonce(nonce)
    payload = "\n".join([problem_id, handle.lower(), nonce, normalize_lean(source)])
    return hashlib.sha256(payload.encode("utf-8")).hexdigest()


def commitment_token(problem_id: str, digest: str) -> str:
    return f"commit:{problem_id}:{digest}"


# ---------------------------------------------------------------------------
# Evidence checks (pure)
# ---------------------------------------------------------------------------


def find_reveal_comment(
    comments: list[Comment], pr_author: str, problem_id: str, digest: str
) -> Comment:
    """Earliest unedited comment by `pr_author` that carries the commitment token."""
    token = commitment_token(problem_id, digest)
    author = pr_author.lower()
    matches = [c for c in comments if c.login.lower() == author and token in c.body.split()]
    unedited = [c for c in matches if c.updated_at == c.created_at]
    if not unedited:
        if matches:
            raise VerificationError(
                f"commitment {token} by {pr_author} exists only in edited comments"
            )
        raise VerificationError(f"no comment by {pr_author} carries {token}")
    return min(unedited, key=lambda c: (c.created_at, c.id))


def check_run(run: ActionsRun, claim: Claim) -> str:
    """Validate the run against the claim; return the run's full head SHA."""
    if run.id != claim.actions_run_id:
        raise VerificationError(f"run id mismatch: {run.id} != {claim.actions_run_id}")
    if run.repo_full_name.lower() != claim.evidence_repo.lower():
        raise VerificationError(
            f"run belongs to {run.repo_full_name}, not {claim.evidence_repo}"
        )
    if run.status != "completed":
        raise VerificationError(f"run status is {run.status!r}, not 'completed'")
    if run.conclusion != "success":
        raise VerificationError(f"run conclusion is {run.conclusion!r}, not 'success'")
    if not FULL_SHA_RE.fullmatch(run.head_sha):
        raise VerificationError(f"run head_sha is not a full SHA: {run.head_sha!r}")
    if not run.head_sha.startswith(claim.commit_sha):
        raise VerificationError(
            f"commit_sha {claim.commit_sha} does not match run head_sha {run.head_sha}"
        )
    return run.head_sha


def check_commit_in_pr(pr: PullRequest, pr_commit_shas: list[str], full_sha: str) -> None:
    if pr.head_sha == full_sha or full_sha in pr_commit_shas:
        return
    raise VerificationError(f"commit {full_sha} is not part of PR #{pr.number}")


def evidence_from_run(
    claim: Claim, run: ActionsRun, full_sha: str, credit_holder: str
) -> Evidence:
    return Evidence(
        problem_id=claim.problem_id,
        credit_holder=validate_login(credit_holder),
        verified_at=run.created_at,
        evidence_type=EVIDENCE_ACTIONS_RUN,
        evidence_repo=claim.evidence_repo,
        evidence_url=run.html_url,
        commit_sha=full_sha,
        kernel_expr_sha256=claim.kernel_expr_sha256,
    )


# ---------------------------------------------------------------------------
# Ledger
# ---------------------------------------------------------------------------


def apply_evidence(existing: dict[str, Any] | None, ev: Evidence) -> dict[str, Any]:
    """Return the credit record after `ev`, or raise if `ev` is not strictly earlier."""
    fields = ev.to_record_fields()
    if existing is None:
        return {**fields, "history": []}
    if existing.get("problem_id") != ev.problem_id:
        raise VerificationError("existing credit record is for a different problem_id")
    current_at = parse_ts(existing.get("verified_at"))
    if ev.verified_at >= current_at:
        raise VerificationError(
            f"evidence at {format_ts(ev.verified_at)} is not earlier than current credit "
            f"({existing.get('credit_holder')} at {format_ts(current_at)})"
        )
    same_proof = existing.get("kernel_expr_sha256") == ev.kernel_expr_sha256
    archived = {
        "previous_holder": existing.get("credit_holder"),
        "verified_at": existing.get("verified_at"),
        "evidence_url": existing.get("evidence_url"),
        "commit_sha": existing.get("commit_sha"),
        "kernel_expr_sha256": existing.get("kernel_expr_sha256"),
        "status": STATUS_DUPLICATE if same_proof else STATUS_INDEPENDENT,
    }
    history = list(existing.get("history") or [])
    return {**fields, "history": [*history, archived]}


def render_record(record: dict[str, Any]) -> str:
    return json.dumps(record, indent=2) + "\n"


def credit_path(credits_dir: Path, problem_id: str) -> Path:
    return credits_dir / f"{validate_problem_id(problem_id)}.json"


def read_record_from_dir(credits_dir: Path, problem_id: str) -> dict[str, Any] | None:
    path = credit_path(credits_dir, problem_id)
    if not path.exists():
        return None
    return json.loads(path.read_text(encoding="utf-8"))


def read_record_from_ref(ref: str, problem_id: str, cwd: Path) -> dict[str, Any] | None:
    """Read `credits/<problem_id>.json` at a git ref; None if absent there."""
    spec = f"{ref}:credits/{validate_problem_id(problem_id)}.json"
    proc = subprocess.run(
        ["git", "cat-file", "-e", spec], cwd=cwd, capture_output=True, check=False
    )
    if proc.returncode != 0:
        return None
    blob = subprocess.run(
        ["git", "show", spec], cwd=cwd, capture_output=True, check=True, text=True
    )
    return json.loads(blob.stdout)


# ---------------------------------------------------------------------------
# GitHub HTTP adapter
# ---------------------------------------------------------------------------


class GitHub(Protocol):
    def get(self, path: str) -> Any: ...
    def get_paginated(self, path: str) -> Iterator[Any]: ...


_LINK_NEXT_RE = re.compile(r'<([^>]+)>;\s*rel="next"')


def next_link(header: str | None) -> str | None:
    if not header:
        return None
    m = _LINK_NEXT_RE.search(header)
    return m.group(1) if m else None


class GitHubClient:
    """Read-only GitHub REST client. Token is optional (public repos)."""

    def __init__(self, token: str | None, api: str = "https://api.github.com") -> None:
        self.token = token
        self.api = api.rstrip("/")

    def _request(self, url: str) -> tuple[Any, str | None]:
        if not url.startswith(self.api + "/"):
            raise VerificationError(f"refusing to follow non-API URL: {url}")
        req = urllib.request.Request(url)
        req.add_header("Accept", "application/vnd.github+json")
        req.add_header("X-GitHub-Api-Version", "2022-11-28")
        req.add_header("User-Agent", "proving-grounds-verifier")
        if self.token:
            req.add_header("Authorization", f"Bearer {self.token}")
        try:
            with urllib.request.urlopen(req, timeout=30) as resp:
                return json.load(resp), resp.headers.get("Link")
        except urllib.error.HTTPError as exc:
            raise VerificationError(f"GitHub API {exc.code} for {url}") from exc
        except urllib.error.URLError as exc:
            raise VerificationError(f"GitHub API unreachable: {exc.reason}") from exc

    def get(self, path: str) -> Any:
        return self._request(self.api + path)[0]

    def get_paginated(self, path: str) -> Iterator[Any]:
        sep = "&" if "?" in path else "?"
        url: str | None = f"{self.api}{path}{sep}per_page=100"
        while url:
            page, link = self._request(url)
            if not isinstance(page, list):
                raise VerificationError(f"expected a list from {url}")
            yield from page
            url = next_link(link)


def _obj(data: object, what: str) -> dict[str, Any]:
    if not isinstance(data, dict):
        raise VerificationError(f"unexpected {what} payload")
    return data


def fetch_comments(gh: GitHub, repo: str, issue: int) -> list[Comment]:
    out = []
    for raw in gh.get_paginated(f"/repos/{validate_repo(repo)}/issues/{issue}/comments"):
        c = _obj(raw, "comment")
        out.append(
            Comment(
                id=int(c["id"]),
                login=str(_obj(c.get("user"), "comment user")["login"]),
                body=str(c.get("body") or ""),
                created_at=parse_ts(c["created_at"]),
                updated_at=parse_ts(c["updated_at"]),
                html_url=str(c["html_url"]),
            )
        )
    return out


def fetch_run(gh: GitHub, repo: str, run_id: int) -> ActionsRun:
    r = _obj(gh.get(f"/repos/{validate_repo(repo)}/actions/runs/{run_id}"), "run")
    return ActionsRun(
        id=int(r["id"]),
        repo_full_name=str(_obj(r.get("repository"), "run repository")["full_name"]),
        status=str(r["status"]),
        conclusion=r.get("conclusion"),
        head_sha=str(r["head_sha"]),
        created_at=parse_ts(r["created_at"]),
        html_url=str(r["html_url"]),
    )


def fetch_pr(gh: GitHub, repo: str, number: int) -> PullRequest:
    p = _obj(gh.get(f"/repos/{validate_repo(repo)}/pulls/{number}"), "pull request")
    return PullRequest(
        number=int(p["number"]),
        author=str(_obj(p.get("user"), "PR user")["login"]),
        head_sha=str(_obj(p.get("head"), "PR head")["sha"]),
    )


def fetch_pr_commit_shas(gh: GitHub, repo: str, number: int) -> list[str]:
    path = f"/repos/{validate_repo(repo)}/pulls/{number}/commits"
    return [str(_obj(c, "PR commit")["sha"]) for c in gh.get_paginated(path)]


def fetch_repo_owner(gh: GitHub, repo: str) -> str:
    r = _obj(gh.get(f"/repos/{validate_repo(repo)}"), "repository")
    return str(_obj(r.get("owner"), "repository owner")["login"])


# ---------------------------------------------------------------------------
# Pipelines
# ---------------------------------------------------------------------------


def verify_prior_art(gh: GitHub, claim: Claim) -> Evidence:
    run = fetch_run(gh, claim.evidence_repo, claim.actions_run_id)
    full_sha = check_run(run, claim)
    if claim.pr_number is not None:
        pr = fetch_pr(gh, claim.evidence_repo, claim.pr_number)
        if pr.head_sha != full_sha:
            check_commit_in_pr(
                pr, fetch_pr_commit_shas(gh, claim.evidence_repo, pr.number), full_sha
            )
        holder = pr.author
    else:
        holder = fetch_repo_owner(gh, claim.evidence_repo)
    return evidence_from_run(claim, run, full_sha, holder)


def verify_reveal(
    gh: GitHub,
    *,
    repo: str,
    issue: int,
    pr_author: str,
    problem_id: str,
    nonce: str,
    source: str,
    kernel_expr_sha256: str,
) -> Evidence:
    digest = commitment_hash(problem_id, pr_author, nonce, source)
    comment = find_reveal_comment(fetch_comments(gh, repo, issue), pr_author, problem_id, digest)
    return Evidence(
        problem_id=problem_id,
        credit_holder=validate_login(pr_author),
        verified_at=comment.created_at,
        evidence_type=EVIDENCE_COMMIT_REVEAL,
        evidence_repo=validate_repo(repo),
        evidence_url=comment.html_url,
        commit_sha=None,
        kernel_expr_sha256=validate_sha256(kernel_expr_sha256),
        commitment_sha256=digest,
    )


# ---------------------------------------------------------------------------
# CLI
# ---------------------------------------------------------------------------


def _read_source(path: str) -> str:
    try:
        return Path(path).read_text(encoding="utf-8")
    except OSError as exc:
        raise VerificationError(f"cannot read {path}: {exc}") from exc


def _settle(args: argparse.Namespace, ev: Evidence) -> int:
    """Compare evidence against the ledger; print, write, or check the result."""
    credits_dir = Path(args.credits_dir)
    if args.base_ref:
        existing = read_record_from_ref(args.base_ref, ev.problem_id, REPO_ROOT)
    else:
        existing = read_record_from_dir(credits_dir, ev.problem_id)
    record = apply_evidence(existing, ev)
    path = credit_path(credits_dir, ev.problem_id)
    if args.check:
        actual = read_record_from_dir(credits_dir, ev.problem_id)
        if actual != record:
            sys.stderr.write(
                f"{path} does not match the verified record; expected:\n"
                + render_record(record)
            )
            return 1
        print(f"ok {path} matches verified evidence")
    elif args.apply:
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_text(render_record(record), encoding="utf-8")
        print(f"wrote {path}")
    else:
        sys.stdout.write(render_record(record))
    return 0


def _client() -> GitHubClient:
    return GitHubClient(os.environ.get("GITHUB_TOKEN") or None)


def _add_ledger_flags(p: argparse.ArgumentParser) -> None:
    p.add_argument("--credits-dir", default=str(REPO_ROOT / "credits"))
    p.add_argument("--base-ref", help="read the existing record from this git ref")
    mode = p.add_mutually_exclusive_group()
    mode.add_argument("--apply", action="store_true", help="write credits/<problem_id>.json")
    mode.add_argument("--check", action="store_true", help="require credits file to match")


def build_parser() -> argparse.ArgumentParser:
    ap = argparse.ArgumentParser(prog="verify_attribution.py", description=__doc__.split("\n")[0])
    sub = ap.add_subparsers(dest="cmd", required=True)

    p = sub.add_parser("normalize", help="print normalized Lean source")
    p.add_argument("--file", required=True)

    p = sub.add_parser("hash-commitment", help="print the commitment hash H")
    p.add_argument("--problem-id", required=True)
    p.add_argument("--handle", required=True)
    p.add_argument("--nonce", required=True)
    p.add_argument("--file", required=True)

    p = sub.add_parser("verify-reveal", help="Pipeline A: commit-reveal")
    p.add_argument("--repo", required=True, help="owner/repo holding the Commitments issue")
    p.add_argument("--issue", type=int, default=1)
    p.add_argument("--pr-author", required=True)
    p.add_argument("--problem-id", required=True)
    p.add_argument("--nonce", required=True)
    p.add_argument("--file", required=True)
    p.add_argument("--kernel-expr-sha256", required=True)
    _add_ledger_flags(p)

    p = sub.add_parser("verify-prior-art", help="Pipeline B: retroactive prior art")
    p.add_argument("claim", help="path to claims/<claim_id>.json")
    _add_ledger_flags(p)
    return ap


def main(argv: list[str] | None = None, gh: GitHub | None = None) -> int:
    args = build_parser().parse_args(argv)
    try:
        if args.cmd == "normalize":
            print(normalize_lean(_read_source(args.file)))
            return 0
        if args.cmd == "hash-commitment":
            print(commitment_hash(args.problem_id, args.handle, args.nonce, _read_source(args.file)))
            return 0
        client = gh or _client()
        if args.cmd == "verify-reveal":
            ev = verify_reveal(
                client,
                repo=args.repo,
                issue=_positive_int(args.issue, "issue"),
                pr_author=args.pr_author,
                problem_id=args.problem_id,
                nonce=args.nonce,
                source=_read_source(args.file),
                kernel_expr_sha256=args.kernel_expr_sha256,
            )
        else:
            ev = verify_prior_art(client, load_claim(Path(args.claim)))
        return _settle(args, ev)
    except VerificationError as exc:
        sys.stderr.write(f"verify_attribution: {exc}\n")
        return 2


if __name__ == "__main__":
    sys.exit(main())
