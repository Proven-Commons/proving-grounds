# NOTICE — third-party problem data

The `problems/` registry contains problem statements, titles, metadata and scores
ingested from the following sources. Each `problems/<id>.json` repeats its own
attribution in the `source` field; `problems/sources.lock.json` pins the exact
source commits. Scores are the source authors' curated editorial estimates, not
measurements.

| Source | License | Author / maintainer | Used for |
| --- | --- | --- | --- |
| [0thernes/unsolved-mathematics](https://github.com/0thernes/unsolved-mathematics) (`data/problems.json`, commit pinned in `sources.lock.json`) | CC BY 4.0 | Alexander S. Donahue (@0thernes, ORCID 0009-0006-8168-9648) | 120 curated problems (`uma_*`) |
| [0thernes/unsolved-problems-mega-atlas](https://github.com/0thernes/unsolved-problems-mega-atlas) (`src/v2_data/`, commit pinned in `sources.lock.json`) | CC BY 4.0 (data) | Alexander S. Donahue (@0thernes, ORCID 0009-0006-8168-9648) | 2,012 records (`mega_*`) |
| [lefttosolve2/open-math-agents](https://github.com/lefttosolve2/open-math-agents), curated program lists mirrored in `0thernes/unsolved-mathematics` at `data/external/lefttosolve/items/` | CC BY-SA 4.0 | lefttosolve.com contributors; mirror by Alexander S. Donahue | curated lists only (`lts_*`); raw Q&A dumps excluded |

CC BY 4.0 and CC BY-SA 4.0 require attribution and, for BY-SA, share-alike of
adaptations of the data. This file, the per-problem `source` fields, and
`sources.lock.json` provide the attribution; the problem texts are carried
unmodified (only reformatted into JSON fields and truncated in long free-text
`notes` fields of the mega-atlas, marked with "…"). If you believe a use here is
not compliant, open an issue.

Code in this repository (scripts, tools, Lean, workflows, tests) is original to
the proving-commons project. No license has been selected for the code yet; see
`docs/roadmap.md`.
