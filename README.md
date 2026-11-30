# proving-grounds

A public ledger of who proved what first. Each accepted Lean 4 proof has a credit
record naming its holder, and anyone can later move that credit to an earlier proof
by pointing at GitHub evidence. Everything here runs on Python 3.11+ standard library,
Lean 4 core, and GitHub Actions. There are no other dependencies.

## Layout

| Path | Purpose |
| --- | --- |
| `credits/<problem_id>.json` | Current credit holder plus every earlier holder in `history` |
| `claims/<claim_id>.json` | Prior-art claims, added by PR |
| `proofs/<problem_id>.lean` | Accepted proofs. Each declares a theorem named `<problem_id>` |
| `lean/KernelHash.lean` | Prints a canonical form of a compiled proof term |
| `scripts/verify_attribution.py` | Verifier: input checks, hashing, GitHub evidence, ledger updates |
| `tools/commit_proof.sh` | Posts a sealed commitment before a proof goes public |
| `tests/` | Offline unit tests, KernelHash fixtures, and self-test scripts |
| `.github/workflows/` | `ci`, `verify-reveal` (Pipeline A), `verify-prior-art` (Pipeline B) |

A `problem_id` is a plain identifier (`[A-Za-z][A-Za-z0-9_]*`) because it is also the
Lean module and theorem name.

## Trust model

Every credit time is a GitHub server timestamp tied to something that cannot be
changed later. Git author names, committer names and commit dates are never read,
because anyone can set them before pushing.

| Evidence | API call | Checks |
| --- | --- | --- |
| Commitment comment | `GET /repos/{repo}/issues/1/comments` | Posted by the PR author, carries `commit:<problem_id>:<H>`, never edited (`updated_at == created_at`) |
| Actions run | `GET /repos/{repo}/actions/runs/{id}` | Same repo, `completed`, `success`, `head_sha` matches the claim. Time is the run's `created_at` |
| Pull request | `GET /repos/{repo}/pulls/{n}` and `/pulls/{n}/commits` | The commit belongs to the PR. Credit goes to the PR author; with no PR, to the repo owner |

The commitment hash binds the solver's handle:
`H = SHA-256(problem_id \n handle.lower() \n nonce \n normalized_source)`.
Normalization drops Lean comments and collapses whitespace outside string literals,
so copying someone's comment gives the copier nothing.

## Pipeline A: commit, then reveal

1. Before publishing, run `tools/commit_proof.sh --problem-id ID --file proof.lean`.
   It prints a 128-bit nonce (keep it private) and posts `commit:ID:H` to issue #1,
   the pinned Commitments issue. Do not edit that comment.
2. Open a PR adding `proofs/ID.lean` and the credit file, with `nonce: <hex>` on its
   own line in the PR body. Create the credit file with
   `scripts/verify_attribution.py verify-reveal ... --apply`.
3. `verify-reveal` compiles the proof, hashes its kernel term, finds your unedited
   comment, and checks that the credit file matches. The credit time is the comment's
   `created_at`.

## Pipeline B: prior art

Add `claims/<claim_id>.json`:

```json
{
  "problem_id": "oeis_A320099",
  "evidence_repo": "Foundation-0/math0",
  "actions_run_id": 40919245873,
  "pr_number": 1,
  "commit_sha": "140e4fff5d48610895364a48ea923ec5c8406a4c",
  "kernel_expr_sha256": "<64 hex>"
}
```

Then run `scripts/verify_attribution.py verify-prior-art claims/<claim_id>.json --apply`
and commit both files. Credit goes to the original PR author, never to whoever files
the claim. The claim must be strictly earlier than the current holder. The earlier
holder moves to `history` as `superseded_duplicate` when the kernel hashes match, or
`independent_proof` when they differ. A claim that is not earlier fails.

## Kernel hash

`lake exe kernel-hash <Module> <Decl> | sha256sum` gives `kernel_expr_sha256`. The tool
loads the compiled module, reads the declaration's proof term, and prints it as an
S-expression with binder names and metadata removed. Lean stores bound variables by
position, so renaming `n` to `k` or reformatting the file does not change the output.
Universe parameters are also written by position. `--type` prints the statement
instead. A declaration that depends on `sorry` anywhere, even through a helper, exits 3.

## Local commands

```sh
PYTHONDONTWRITEBYTECODE=1 python3 -I -B tests/test_verify_attribution.py
PYTHONDONTWRITEBYTECODE=1 python3 -I -O -B tests/test_verify_attribution.py
PYTHONDONTWRITEBYTECODE=1 python3 -I -B -W error tests/test_verify_attribution.py
lake build && tests/kernel_hash_selftest.sh
tests/commit_proof_selftest.sh
scripts/verify_attribution.py verify-prior-art claims/X.json   # dry run, prints the record
```

`verify-*` subcommands read `GITHUB_TOKEN` if set. Without one, GitHub allows 60
requests an hour. Add `--apply` to write the credit file, or `--check` to compare it.

## Repository settings

The workflows run on `pull_request` with a read-only token, and they run the verifier
from the base branch. A PR can still edit the workflow files themselves, so protect
`main`: require the `ci` and `verify-*` checks and a maintainer review for changes to
`.github/`, `scripts/` and `lean/`.
