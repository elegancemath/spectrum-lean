# Spectrum — Palomar-compatible formalization

**An explicit upper bound for the irrationality exponent of e + π**, Oleg Shumar, 28 December 2026.

- [Published article (Hexagon 2612.10603v1)](https://hexagonmath.org/2612.10603v1)
- [ELEGANCE Research Lab](https://elegancemath.com/)
- [Original public source archive](https://elegancemath.com/papers/spectrum-lean-2026-12-28.zip), SHA-256 `a5fbfe68078d085f785e526b9a4ad470204911b3b914200bd4f71186745dca1c`
- [Frozen original commit](https://github.com/elegancemath/spectrum-lean/tree/5ee75ed73373de778fac8e089a7f586ffcea2b86) (Lean 4.34.1 and original Lean4Lean verification)

## Mathematical claim

Let X = e + π and C = 2^(3 × 2^38 × 10^2782). Theorem 1 proves that there exists a natural Q ≥ 2 such that |X − p/q| ≥ q^(−C) for every integer p and every natural q ≥ Q. It proves irrationality, 2 ≤ μ(X) ≤ C, and 2^(2^9281) < C < 2^(2^9282). The threshold Q is not computed. The exponent uses reduced rational approximations at arbitrarily large denominators. The endpoint estimate applies even to unreduced fractions.

The quantitative proof specializes a finite column obstruction from arithmetic tensor geometry to a polynomial witness. Fourier decomposition of Taylor transport on a logarithmic loop gives a common denominator; the reference error and localization rank are bounded separately. The result concerns an explicit numerical upper bound, not the exact irrationality exponent, which remains open in this work. Neither the formal verification nor the preprint establishes scientific priority or external peer review.

## Verification

[Standalone Challenge](anc/src/SpectrumChallenge.lean) imports only Mathlib. [Solution](anc/src/SpectrumSolution.lean) proves the same claim by `Paper.theoremOne`. The intentional Challenge placeholder is not a premise of the Solution. The verified theorem depends only on `propext`, `Classical.choice`, and `Quot.sound`.

A fresh hosted GitHub Actions build at [commit 52375f1](https://github.com/elegancemath/spectrum-lean/tree/52375f1bd9a5cde0649c60bfb62d6e605a325ca2) completed on 29 December 2026 (Israel local time). [Run 8](https://github.com/elegancemath/spectrum-lean/actions/runs/52406686816) records:

| Check | Outcome |
|---|---|
| Full Lean 4.35.0 build | PASS |
| Sandboxed Comparator | ACCEPTED |
| Lean default | ACCEPTED |
| Lean paranoid | ACCEPTED |
| Lean4Lean | ACCEPTED; 107,941 declaration additions |
| NanoDa | ACCEPTED |
| con-leche | ACCEPTED; 107,944 declarations |
| con-ron | ACCEPTED; 107,944 declarations |

Lean4Lean initially exhausted its default recursion budget at the same declaration documented in the original archive. The successful run used its stock `--config:recDepth=2000000` option and the archived stack budget; no proof or checker rules were changed to obtain acceptance. All six checking modes/implementations ran with Comparator sandboxing enabled. The nine dependency revisions in the committed manifest matched the successful run. This verification is not Palomar registration or human peer review.

For reproduction see [instructions](anc/README.md), [Comparator](comparator.json) (the configuration to submit to Palomar), [all-kernel local configuration](comparator-all.json), and [metadata](formalization.yaml). The original proof and manuscript remain in the frozen original commit and public archive. This candidate snapshot only changes compatibility, standalone comparison, verification configuration and documentation.

## Provenance and licensing

Oleg Shumar formulated the objective and guided, evaluated and selected results. ChatGPT Astra 6.3 Max and OpenAI Dot contributed substantially to mathematical exploration, proof development, critical review, Lean formalization and manuscript preparation. Codex contributed to Lean programming and verification. ELEGANCE supported exploration and screening of parameter choices; its output is not a proof premise.

The Lean formalization and its verification scripts are provided under [Apache-2.0](LICENSE). Third-party notices and licensing remain intact; see [attribution](anc/NOTICE.md). The paper, published PDF, and proprietary ELEGANCE engine are not licensed by this grant; no manuscript or closed-engine source is included in this candidate snapshot. The original public archive and article are unchanged.

**Status:** verified candidate for Palomar; not submitted or registered.
