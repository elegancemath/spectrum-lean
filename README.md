# Spectrum — Lean formalization

Reproduction materials for **An explicit upper bound for the irrationality exponent of e + π**, Oleg Shumar, 28 December 2026.

- [Published article (Hexagon 2612.10603v1)](https://hexagonmath.org/2612.10603v1)
- [ELEGANCE Research Lab](https://elegancemath.com/)
- [Original public source archive](https://elegancemath.com/papers/spectrum-lean-2026-12-28.zip)
- Original archive SHA-256: `a5fbfe68078d085f785e526b9a4ad470204911b3b914200bd4f71186745dca1c`

This initial repository snapshot preserves the 499 files of the original public archive, including all 398 mathematical source modules, verification records, reproduction scripts and manuscript source. The archived theorem gives the explicit finite bound `2 ≤ μ(e + π) ≤ C`, where `C = 2^(3 × 2^38 × 10^2782) < 2^(2^9282)`. The denominator threshold is existential. The exact value of μ(e + π) remains open.

## Reproduction and scope

Start with [the full reproduction instructions](anc/README.md), [the mathematical statement](anc/src/Printed.lean), [the main proof](anc/src/Paper.lean), and [the Lean4Lean replay documentation](anc/lean4lean/README.md). The archived native checks use Lean 4.34.1 and pinned Mathlib. The recorded kernel checks do not establish scholarly priority or constitute external peer review. No closed ELEGANCE engine is included or required by the proof.

## Provenance and licensing

The manuscript credits Oleg Shumar for research direction and OpenAI Astra 6.3 Max, OpenAI Dot and Codex for AI-assisted research and formalization. ELEGANCE supported exploratory parameter screening. See [the original attribution and licence scope](anc/NOTICE.md) and [the upstream licence](anc/LICENSE). The original source files and notices have not been modified. This mirror grants no additional licence to the manuscript.
