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
| `config/commitments.json` | Number of the pinned Commitments issue (`2`) |
| `lean/KernelHash.lean` | Checks a compiled proof's axioms and prints its canonical form |
| `scripts/verify_attribution.py` | Verifier: input checks, hashing, GitHub evidence, ledger updates |
| `tools/commit_proof.sh` | Posts a sealed commitment before a proof goes public |
| `tools/sandbox_compile.sh` | Compiles one untrusted `.lean` file with no network and no surviving processes |
| `tests/` | Offline unit tests, KernelHash fixtures, and self-test scripts |
| `.github/workflows/` | `ci`, `verify-reveal` (Pipeline A), `verify-prior-art` (Pipeline B) |

A `problem_id` is a plain identifier (`[A-Za-z][A-Za-z0-9_]*`) because it is also the
Lean module and theorem name. `Init`, `Std`, `Lean`, `Lake`, `KernelHash` and
`PGFixtures` are reserved.

## Trust model

Every credit time is a GitHub server timestamp tied to something that cannot be
changed later. Git author names, committer names and commit dates are never read,
because anyone can set them before pushing.

| Evidence | API call | Checks |
| --- | --- | --- |
| Commitment comment | `GET /repos/{repo}/issues/2/comments` | Posted by the PR author, carries `commit:<problem_id>:<H>`, never edited (`updated_at == created_at`) |
| Actions run | `GET /repos/{repo}/actions/runs/{id}` | Same repo, `completed`, `success`, `head_sha` matches the claim. Time is the run's `created_at` |
| Proof at that commit | `GET /repos/{repo}/contents/{proof_path}?ref={head_sha}` | The file exists, and compiling it gives the claimed kernel hash |
| Pull request | `GET /repos/{repo}/pulls/{n}` and `/pulls/{n}/commits` | The commit belongs to the PR. Credit goes to the PR author; with no PR, to the repo owner |

The commitment hash binds the solver's handle:
`H = SHA-256(problem_id \n handle.lower() \n nonce \n normalized_source)`.
Copying someone's comment gives the copier nothing.

Two limits of the commitment check:

- Normalization drops comments and collapses every whitespace run to one space. Lean
  tactic blocks depend on layout, so one `H` covers every layout of the same tokens.
  Only the committer knows the nonce, so only the committer can use this.
- "Never edited" compares `created_at` and `updated_at`, which have one-second
  resolution. An edit within the same second as posting is not detected.

## Compiling untrusted proofs

Lean can run code while it compiles a file: `#eval`, `run_cmd`, custom `elab`,
`native_decide`, and string interpolation that hides any of these inside a string.
Four layers keep that code away from the verdict:

1. `verify_attribution.py check-source` refuses source that uses known compile-time
   code features: any `#` command, interpolated strings (`s!"..."` and friends), raw
   strings, syntax quotations, metaprogramming keywords, `native_decide` and other
   compiled-code evaluation (`ofReduceBool`, `+native`), `IO` and `unsafe*IO` names,
   attributes outside a small allowlist, and imports outside `Init` and `Std`. It is
   a token-level denylist, not a proof that compiling runs no code.
2. The compile job copies the one `.lean` file into an empty directory, deletes the
   repository checkouts, and runs `tools/sandbox_compile.sh`. That compiles in new
   network, PID and mount namespaces: only a down loopback interface, no tokens or
   `GITHUB_*`, `ACTIONS_*` or `RUNNER_*` variables, `$HOME` read-only, the workflow
   command-file directory and workspace hidden, no capabilities, and no way to gain
   root through sudo. When the compiler exits the kernel kills every process it
   started. If the namespaces cannot be created the script refuses to compile.
3. Right after the namespace is gone the job hashes the `.olean` and publishes that
   sha256 as a job output next to the artifact.
4. The verify job runs on a fresh runner with only the base branch checked out. It
   checks the artifact against that sha256, re-derives every input from git and the
   event, re-checks the `.olean` with `leanchecker --fresh` and hashes it with the
   base `kernel-hash` (both without workflow command files), and runs the base
   verifier.

Code that gets past step 1 and runs during the compile can still write the `.olean`
before the compiler exits, since it shares the sandbox directory. It cannot reach
the network, the token or any other proof, and the kernel re-check in step 4 still
rejects an `.olean` that does not type-check. `tests/sandbox_compile_selftest.sh` shows each attack
working without the sandbox and failing inside it.

## Pipeline A: commit, then reveal

1. Before publishing, run `tools/commit_proof.sh --problem-id ID --file proof.lean`.
   It prints a 128-bit nonce (keep it private) and posts `commit:ID:H` to issue #2,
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
  "proof_path": "lean/Proofs/A320099.lean",
  "decl_name": "oeis_A320099",
  "kernel_expr_sha256": "<64 hex>"
}
```

`decl_name` defaults to `problem_id`. `verify-prior-art` compiles `proof_path` from
`evidence_repo` at the run's commit and requires its kernel hash to equal
`kernel_expr_sha256`, so an unrelated green run cannot carry someone else's proof.
Credit goes to the original PR author, never to whoever files the claim. The claim
must be strictly earlier than the current holder. The earlier holder moves to
`history` as `superseded_duplicate` when the kernel hashes match, or
`independent_proof` when they differ. A claim that is not earlier fails.

## Kernel hash

`lake exe kernel-hash <Module> <Decl> | sha256sum` gives `kernel_expr_sha256`. The tool
loads the compiled module without running any of its code (`loadExts := false`, no
initializers), then:

- fails with exit 3 if anything the declaration uses, directly or through helpers,
  depends on an axiom other than `propext`, `Classical.choice` and `Quot.sound`
  (this covers `sorry` and `native_decide`), is `unsafe`, or is a local `opaque`,
  `partial`, `@[implemented_by]` or `@[extern]` constant;
- prints the proof term as an S-expression with binder names, metadata and universe
  names removed, followed by the full bodies of every local helper it uses.

Renaming variables or helpers, or reformatting the file, does not change the hash.
Changing a helper's proof does. `--type` prints the statement instead.

## Local commands

```sh
PYTHONDONTWRITEBYTECODE=1 python3 -I -B tests/test_verify_attribution.py
PYTHONDONTWRITEBYTECODE=1 python3 -I -O -B tests/test_verify_attribution.py
PYTHONDONTWRITEBYTECODE=1 python3 -I -B -W error tests/test_verify_attribution.py
lake build && tests/kernel_hash_selftest.sh
tests/commit_proof_selftest.sh
tests/sandbox_compile_selftest.sh
scripts/verify_attribution.py verify-prior-art claims/X.json --computed-kernel-hash H
scripts/verify_attribution.py verify-prior-art claims/X.json --allow-unverified-hash
```

`verify-*` subcommands read `GITHUB_TOKEN` if set. Without one, GitHub allows 60
requests an hour. Add `--apply` to write the credit file, or `--check` to compare it.
`--allow-unverified-hash` checks only the run and attribution, and works only as a dry
run. The Commitments issue number comes from `--issue`, then `$COMMITMENTS_ISSUE`,
then `config/commitments.json`.

## Repository settings

The workflows run on `pull_request` with a read-only token. GitHub takes workflow
definitions from the PR itself, so a PR can still rewrite them. Protect `main`:
require the `ci` and `verify-*` checks and a maintainer review for changes to
`.github/`, `config/`, `scripts/`, `tools/` and `lean/`.
