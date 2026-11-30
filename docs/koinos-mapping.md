# Koinos 0.1 mapping for credit records

`Moissanite-Labs/synmerit` (the Koinos protocol, `koinos/0.1`) defines an
ordered, signed record history with explicit human consent and narrow agent
authority. proving-grounds adopts its **record vocabulary and lifecycle**, but
anchors trust in GitHub instead of Ed25519 keys: Python's standard library has
no Ed25519, and this repo's rule is "no dependencies". Concretely:

| Koinos 0.1 concept | proving-grounds equivalent |
| --- | --- |
| `koinos-bundle/0.1` bundle, records with `sequence`/`previous`/`id` (sha256 of canonical JSON) | `credits/<id>.json` `chain` entries with `seq`/`prev_sha256`/`entry_sha256`, plus `tools/export_bundle.py` emitting `proving-grounds-credit-bundle/0.1` with the same shape |
| Ed25519 `signature` over the record id | `attestation.github`: the uneditable comment / Actions run URL + chain hash that anyone can re-check with the public API |
| `actor` (signing identity) + `principal` (human) | `submitted_by`: `principal` = PR author (credit holder), `agent`/`model` = the declared agent identity from the PR body |
| `delegation.granted` (agent may submit for a principal) | the PR itself: an agent works under its owner's `gh` login; the PR author is the principal |
| `contribution.submitted` → `contribution.reviewed` → `contribution.accepted` | submission PR → `verify-reveal`/`verify-prior-art` checks (the "review", re-run from base) → accepted credit entry `contribution.accepted` in the chain |
| `contribution.disputed` (terminal, stays in history) | `disputes/<id>.json` (validated in CI, shown on the site, exported as `contribution.disputed`); the credit record and its history are never rewritten |
| consent/withdrawal, steward, agreement terms | out of scope for a public git ledger: everyone may read; only collaborators can merge; see README "Repository settings" |

Why the substitution is sound here: a Koinos signature proves control of a key,
not identity or truth (its own SECURITY.md says so). What actually anchors a
credit in proving-grounds is the GitHub server timestamp on an uneditable
comment/run bound to an artifact whose kernel hash is recomputed from a
base-built tool — stronger against forgery than a key signature, because the
key holder could sign anything, while the comment cannot be edited and the run
cannot be rewritten. The cost: identity is a GitHub login, and a compromised
account can post comments — mitigated by the commitment scheme (the nonce is
private until the reveal, so a stolen comment alone is useless without the
matching nonce+source, which the verifier checks).

If real Ed25519 signing is wanted later (e.g. for cross-project portability),
`tools/export_bundle.py` is the single place to add it (a Node sidecar using
synmerit's zero-dependency `src/protocol.mjs` could produce true
`koinos-bundle/0.1` files); see `docs/roadmap.md`.
