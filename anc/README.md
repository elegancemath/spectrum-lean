# An explicit upper bound for the irrationality exponent of e + pi

Oleg Shumar · Article I · 28 December 2026

This directory is the reproducible Lean companion to the article. The entry point is `src/Paper.lean`. Read `src/Printed.lean` first. It imports Mathlib alone and fixes the irrationality exponent and the proposition proved by `Paper.theoremOne`. In particular the endpoint estimate allows all integer numerators, while the supremum uses arbitrarily large denominators in reduced fractions. The constant is 2 raised to the natural exponent 3 × 2^38 × 10^2782. The threshold is existential.

## Start with the statements

| File in src | Role |
| --- | --- |
| Printed.lean | Theorem 1 and the extended-real definition of the exponent |
| Finite25/Statement.lean and Finite25/Certificate.lean | Endpoint and upper bound in the parameters of the construction |
| Compact29.lean | Decimal calibration, Dirichlet lower bound and strict bracket |
| Exact.lean | Construction of the specified common denominator and exact cut for the same spectrum |
| Challenge.lean | Alternative positive-power formulation, with unrestricted numerator and nonzero error in the auxiliary rate |
| Timeline.lean | Strict brackets for the seven exact constants, including the factor of 1024 in the last binary exponent |
| Paper.lean | Both concluding arguments, obstruction, Fourier results and the simultaneous seven-bound corollary |

The exact declaration map in `check/crosswalk.tsv` is indexed by section of the article. A step can have several entries. Each entry is checked against the local declarations reached in kernel replay. The independent replay and its eight additional targets are documented separately in lean4lean/. The human-readable text is a guide to the formal proof. The mapping does not assert that prose or a literature comparison was checked by Lean.

The seven rows of Table 3 correspond in order to origin/stages.tsv and evidence/indices.tsv. The last bound is C. For the exact point where the continuation estimates meet, see Lemma 7 and check/interfaces.tsv. This second index records source paths relative to src/, one-based lines and names present in the replay. The line ranges for the cited public sources are in origin/references.tsv.

## Reproduce the checks in Section 11

All commands in this section start in the extracted `anc` directory. The source package has one top-level TeX file, `main.tex`, and this directory. Nothing in `anc` is required by pdfLaTeX. The 398 files under `src/` are identical to those checked on 28 December 2026.

| Command | Scope |
| --- | --- |
| `bash check.sh quick` | Verify hashes, arithmetic, source tables, archived logs, axiom lists and the line index for all 22 targets. No Lean process runs. |
| `bash check.sh both "$ml" "$work/both"` | Build the project and the second checker. Replay the 14 article targets in Lean, then use Lean4Lean for the 22-target closure, the negative control and all imports of Paper. The output path must be new. |
| `bash check.sh full "$ml" "$work/native"` | Original native-kernel procedure, including the extra comparison of the two proof routes and the separately authored statement. This optional mode requires an existing empty directory. |

### Inspect the published run

On Linux use Bash, GNU coreutils and Python 3.10 or later. No network access is needed for the quick check.

```bash
bash check.sh quick
```

It should finish with `PASS`. Use [lean4lean/targets.tsv](lean4lean/targets.tsv) to locate specific theorems in the logs. Read [lean4lean/README.md](lean4lean/README.md) for the counts, the intentional type error, execution limits, the four import-only axioms and instructions for an offline checker build. A matching log establishes consistency of the supplied records. To execute the proof check again, follow the next section.

### Rebuild from sources

Use 64-bit Linux, elan, Git, curl, tar, gzip, a C toolchain and the tools above. Lean 4.34.1 has commit `5045d0056413266e57c625dcd7c365b10e377c52`. Allow several gigabytes for the toolchain, Mathlib, temporary files and the generated proof images. Keep the source tree unchanged and use a separate working directory.

```bash
export ELAN_TOOLCHAIN=leanprover/lean4:v4.34.1
elan toolchain install "$ELAN_TOOLCHAIN"
work=$(mktemp -d)
ml="$work/mathlib4"
git clone https://github.com/leanprover-community/mathlib4.git "$ml"
git -C "$ml" checkout --detach d13f23b723b8a846827a245b89c10fc7d3f11612
(cd "$ml" && lake exe cache get)
JOBS=3 bash check.sh both "$ml" "$work/both"
```

The combined check verifies the two checker source downloads against `lean4lean/tools/checker.sha256`. It ends with `PASS` in `$work/both/logs/crosscheck.log`. The control run must exit with a specific type mismatch at `Paper.theoremOne`. The other replays must return zero. Set `JOBS=1` if memory is tight. All verification scripts are outside the mathematical source tree.

To reproduce the archived route comparison and the independent restatement from 27 December as well, run the following optional commands in the same shell.

```bash
mkdir "$work/native"
JOBS=3 bash check.sh full "$ml" "$work/native"
```

Both procedures accept a prebuilt matching Mathlib directory. If the cache is unavailable, build the pinned Mathlib checkout with its dependencies. Both compare the manifest and 2,739 Mathlib source hashes. Those hashes identify source files and do not certify binaries obtained from a cache. The independent checker replays the proof terms, including the imported dependencies, from an empty environment.

## What the checks establish

* `check/Replay.lean` checks the type of the paper theorem, follows types and proof values from 14 roots, rejects unsafe or partial dependencies and unlisted axioms, then replays the collected declarations with Lean.Replay in an empty kernel environment. It checks the types again and requires all targets to be present. It allows only propext, Classical.choice and Quot.sound. A use of sorryAx would fail.
* `check/Routes.lean` traces the two concluding arguments separately. The first uses Compact29.checked and ELEGANCEMu.verified. The second goes through Review.viaExact and must avoid Finite25.Result, Finite25.Certificate and Compact29. Both use the underlying column obstruction and quantitative continuation estimates. These routes share 109,457 declarations and use the same Lean implementation.
* `check/calibrate.py` uses integer powers and rational inequalities. It never materializes either of the two large exponentials. Its table has fields descriptive stage, odd multiplier, binary shift, decimal exponent, and strict upper tower index.
* The checks for each earlier constant use Theorem 1 and monotonicity. They do not require the six earlier proof trees. In particular stage 5 has strict upper index 55267.
* The verification covers the recorded formal claims. The priority discussion, editorial assessment and historical comparisons remain outside the formal proof. The denominator threshold is existential.

## Evidence files

| File in evidence | Interpretation |
| --- | --- |
| kernel.log.txt | All 14 targets, 109,554 declarations across 3,275 modules, and the three axioms |
| modules.tsv | Each module and the count of its declarations in the combined closure |
| project.tsv | Module and declaration for each local member of that closure |
| special.tsv | All matches of five case-insensitive strings in the full dependency names. They occur only in Mathlib for Kummer polynomials and covering spaces. This search alone does not prove independence. |
| routes.tsv and routes.log.txt | Per-declaration membership for local names and totals including dependencies outside the project |
| indices.tsv | Exact numerical calibration of Section 10 |
| build.tsv and paper.txt | Fresh compilation record per source and printed statements with axiom reports |
| reproduction/ | Separate build transcript, statement check and matched dependency tables. See its README.md. |
| revision/ | Build and replay of the frozen proof at manuscript revision, plus the statement check run separately on that build. The four dependency tables and printed main contract again matched the originals. |
| lean-version.txt | Compiler identification used for this release |

Provenance and the license of the upstream sources are given in NOTICE.md and LICENSE. The file SHA256SUMS covers the contents of this directory except itself. The article is typeset independently from the top-level main.tex. With a standard pdfLaTeX installation, run pdflatex three times to resolve references. Do not put the PDF in the source archive. The submission metadata is separate from this directory.
