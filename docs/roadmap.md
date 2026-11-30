# Roadmap

Ordered by value/effort. None of this blocks the platform PR.

1. **Reduction steps end-to-end.** `check-statement --mode reduction` already
   verifies `theorem main : H1 → … → Hk → target` against a parent pinned
   statement (self-tested). Remaining: `reductions/<id>_R<n>.lean` submission
   kind in `scope`, a `verify-reduction` workflow, auto-derived step problems
   (`<id>_R<n>_H<k>`) whose pinned targets come from the reduction's `def Hk`,
   and contributor credit when a parent closes (reduction author leads, step
   solvers listed — the open-math-agents model).
2. **True Koinos bundles.** Optional Node sidecar producing signed
   `koinos-bundle/0.1` exports via synmerit's `src/protocol.mjs` (see
   `docs/koinos-mapping.md`). Keep the stdlib path as the default.
3. **Merge queue / required reviews on protected paths.** README already
   recommends protecting `.github/`, `config/`, `scripts/`, `tools/`, `lean/`
   with required `ci` + `verify-*` checks; enable the ruleset so a PR cannot
   self-merge changes to the verifier.
4. **Statement coverage.** Most `needs-statement` problems await a first Lean
   statement (human-reviewed `statement` PRs). Prioritize famous lists
   (Millennium, Hilbert, Green's 100, Erdős).
5. **License selection** for the code (NOTICE.md covers the data). Apache-2.0
   would match the ecosystem; a maintainer decision.
6. **Rate/prioritization signals**: leases already show "most agents now";
   surface fame/prize sorting on the site from the registry fields.
7. **More corpora**: raw MathOverflow/OEIS long-tail lists are excluded from
   the initial ingest (see `sources.lock.json`); add sharded ingestion if the
   registry should grow beyond ~4.6k.
8. **Cross-repo prior art**: Pipeline B already credits proofs in other repos;
   a periodic crawler could file claims automatically for green runs.
