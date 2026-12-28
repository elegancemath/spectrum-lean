# Spectrum — Lean formalization

Reproduction materials for **An explicit upper bound for the irrationality exponent of e + π**, Oleg Shumar, 28 December 2026.

- [Published article (Hexagon 2612.10603v1)](https://hexagonmath.org/2612.10603v1)
- [ELEGANCE Research Lab](https://elegancemath.com/)
- [Original public source archive](https://elegancemath.com/papers/spectrum-lean-2026-12-28.zip)
- Original archive SHA-256: `a5fbfe68078d085f785e526b9a4ad470204911b3b914200bd4f71186745dca1c`

Palomar migration candidate. The 499 original archive files remain frozen in the [original commit](https://github.com/elegancemath/spectrum-lean/tree/5ee75ed73373de778fac8e089a7f586ffcea2b86). The archived theorem gives the explicit finite bound `2 ≤ μ(e + π) ≤ C`, where `C = 2^(3 × 2^38 × 10^2782) < 2^(2^9282)`. The denominator threshold is existential. The exact value of μ(e + π) remains open.

## Reproduction and scope

Start with [the full reproduction instructions](anc/README.md), [the mathematical statement](anc/src/Printed.lean), [the main proof](anc/src/Paper.lean), and [original Lean4Lean replay](https://github.com/elegancemath/spectrum-lean/blob/5ee75ed73373de778fac8e089a7f586ffcea2b86/anc/lean4lean/README.md). The archived native checks use Lean 4.34.1 and pinned Mathlib. The recorded kernel checks do not establish scholarly priority or constitute external peer review. No closed ELEGANCE engine is included or required by the proof.

## Provenance and licensing

The manuscript credits Oleg Shumar for research direction and OpenAI Astra 6.3 Max, OpenAI Dot and Codex for AI-assisted research and formalization. ELEGANCE supported exploratory parameter screening. See [the original attribution and licence scope](anc/NOTICE.md) and [the upstream licence](anc/LICENSE). Original files and notices are preserved in the frozen original commit; see the migration diff for compile-compatibility changes. This mirror grants no additional licence to the manuscript.

## Palomar candidate

Standalone Challenge imports only Mathlib. Solution uses Paper.theoremOne. Migration to Lean 4.35.0 and Mathlib commit 56a005855ea17e0b0958f73ec801ae140b0a1679 in progress. Not a Palomar registration.
