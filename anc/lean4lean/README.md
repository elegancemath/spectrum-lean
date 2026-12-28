# Lean4Lean audit of the bound for the irrationality exponent of e + π

The formal target is `Paper.theoremOne : Paper.TheoremOne`. The definitions are in [Printed.lean](../src/Printed.lean). The inequality holds for every integer numerator beyond one common denominator threshold. The definition of the exponent uses reduced fractions. The source of the alternative supremum formula and its comparison proof is [ReviewChecks.lean](check/ReviewChecks.lean).

## Reproduce the run

From the directory containing the article's `main.tex`, first check the archived evidence. This requires Bash, GNU coreutils and Python 3.10 or later.

```bash
bash anc/check.sh quick
```

To execute both checkers, use a prepared Mathlib tree and a new output path. [The parent README](../README.md) gives the complete installation commands.

```bash
export ELAN_TOOLCHAIN=leanprover/lean4:v4.34.1
ml=/absolute/path/to/mathlib4
work=$(mktemp -d)
JOBS=3 bash anc/check.sh both "$ml" "$work/audit"
```

Use 64-bit Linux with an allowed process stack of 1,048,576 KiB. The script sets this soft limit using Bash. The Mathlib revision is `d13f23b723b8a846827a245b89c10fc7d3f11612`. No prior Spectrum package, ELEGANCE installation, or precompiled proof image is required. If the output directory already exists, use a new one.

The combined procedure builds the checker, compiles all 398 article modules, verifies the 14 article targets with the Lean kernel and compares the project, module and keyword tables. It then compiles the eight review targets in a separate directory. The paper sources and the review module are inputs to both runs through the same Lean toolchain. The two type checkers share the runtime and serialized representation.

The exact positive invocations, with the checker and object search paths supplied by `reproduce.sh`, are

```bash
lean4lean --fresh -v --config:recDepth=2000000 SpectrumProof
lean4lean --fresh -v --config:recDepth=2000000 Paper
```

The second invocation includes all imports of the project, even declarations irrelevant to the theorem. Both start with an empty checking environment. The checker uses its own typing rules with comparison against Lean disabled. Use the default settings of the supplied script to run both scopes. The optional environment variable `WHOLE=0` skips the broader Paper run.

A final packaging check rebuilt the checker with the supplied build script, verified that its executable was byte-identical to the original one and repeated the proof-specific replay on the same image. The extra recheck trace documents that additional run. The reproduction script executes each scope once.

The script runs stages sequentially. The recorded checks overlapped, so process times cannot be added to recover wall time. The file `logs/quick.log.txt` records the pre-integration source check. Its original bibliography count predates the addition of reference [15]. The 398 proof modules are unchanged. Stored transcripts have the suffix `.log.txt` to distinguish them from temporary TeX files. Generated transcripts have the suffix `.log`. All positive replay transcripts are byte-identical to the recorded output. The two negative-control logs have one path substitution described below. The companion JSON files give the arguments, UTC timestamps, exit codes and peak resident sizes in KiB.

## Read the evidence

| Check | Observed outcome | Records in this directory |
| --- | --- | --- |
| Lean kernel replay | 14 targets, 109,554 records | [Native log](logs/lean-standard.log.txt) |
| Lean4Lean, proof closure | 22 targets, 109,565 records, 107,233 successful additions | [Extraction](logs/extract.log.txt), [trace](logs/fresh.log.txt), [exit status](logs/fresh.json) |
| Rebuilt checker, same proof image | Same 107,233 additions in the same order | [Second trace](logs/recheck.log.txt), [exit status](logs/recheck.json) |
| Lean4Lean, full Paper environment | 14 article targets, 566,134 successful additions | [Inventory](logs/scopes.log.txt), [trace](logs/whole.log.txt), [exit status](logs/whole.json) |
| Negative control | Exit 1 with the required type mismatch | [Mutation](logs/mutate.log.txt), [trace](logs/control.log.txt), [exit status](logs/control.json) |
| Individual axiom checks | 21 targets use all three allowed axioms. FinalReview.decimal uses only propext. | [Printed statements](logs/describe.log.txt), [axiom origins](logs/axioms-scope.txt) |
| Dependency comparison | All checks passed | [Recorded cross-check](logs/crosscheck.log.txt), [target index](targets.tsv) |

The one-based line numbers in [targets.tsv](targets.tsv) point to the start of each declaration in the saved verbose traces. Acceptance also requires a zero exit status and the final counter. A dash in the Paper column marks a review theorem compiled downstream of the paper. The header uses the original log names. Independent declarations may occur in a different order in a new run.

### Counts and trust boundary

[Extract.lean](check/Extract.lean) follows types, proof bodies and inductive families. It rejects missing names, unsafe or partial definitions and every axiom outside the three-name allowlist. It checks the type of the main theorem, writes an import-free object and compares the records and names after reading it back. This step uses no kernel replay. The stock Lean4Lean executable reads that object in isolation.

The four columns of [closure.tsv](stage/closure.tsv) give the scope, kind, original module and name. The main theorem contributes 109,500 records. The other 13 article targets add 54 and the eight review targets add 11. Of the resulting 109,565 records, 1,866 are constructors and 466 are recursors. Lean4Lean regenerates and compares them when checking the inductive families. This leaves 107,233 declaration additions.

[Inventory.lean](check/Inventory.lean) counts 584,848 records in the full Paper environment. The checker skips 4,632 unsafe or partial records. Of the remaining 580,216 records, 14,051 are regenerated constructors or recursors. Grouping mutually inductive types reduces the count by 31 more, yielding 566,134 additions.

The proof graph contains only `propext`, `Classical.choice` and `Quot.sound` as axioms. Four other axioms occur in the broader import environment. They are `Lean.trustCompiler`, `Lean.ofReduceBool` and `Lean.ofReduceNat` from Init/Core.lean, and `sorryAx` from Init/Prelude.lean. None occurs in the dependencies of the 22 targets. [Describe.lean](check/Describe.lean) obtains separate axiom reports for all of them.

### Limits and negative control

The first runs at the default recursion limit of 50,000 stopped at `OAI.NumberTheory.Transcendence.Finite25.One.Data.config._proof_2`. Their logs are in [logs/defaults/](logs/defaults/). The diagnostic run on [Finite25.Base](logs/basepilot.log.txt) tested the new limit with imports already loaded. Both successful fresh runs used the standard option `--config:recDepth=2000000`. The checker code and proof were unchanged.

[AttackControl.lean](check/AttackControl.lean) changes the value of `Paper.theoremOne` to `True.intro` in a separate test image and preserves its declared type. The check requires the specific error at that theorem. A generic nonzero exit is insufficient. The raw printer in the error report shows the inferred type True and the requested type Paper.TheoremOne. The two large images are regenerated by the script. Their recorded hashes are in [images.sha256](logs/images.sha256). Object hashes and timings may vary across builds.

### Diagnostic before error formatting

When formatting the expected rejection in the negative test, the Lean diagnostic printer attempts to read missing environment extension state. The trace records a printer panic and a fallback to raw output. The final error reports the declaration type mismatch. The successful fresh replays show no such diagnostic.

[RawControl.lean](check/RawControl.lean) inspects the return value of `Lean4Lean.addDecl` directly. It loads the already checked proof image and tries the original and modified terms separately under the same unused name. The original term succeeds. The second application must return the exception constructor `declTypeMismatch`, with inferred type `True` and expected type `Paper.TheoremOne`. This diagnostic uses a loaded environment solely to identify the reason for the rejection. The fresh replays run separately. See [raw-control.txt](logs/raw-control.txt).

In the two negative-control stack traces only, the local directory prefix is printed as `$WORKSPACE`. All lines, the executable names, the error text and the addresses have been retained. Original digests before this path substitution follow.

- Original `control.log` SHA-256 `234d0e188b8c15bbc17cf379991e9b74350db819148ab996e2f0dcc5517f7515`
- Original `defaults/control.log` SHA-256 `f87154e02d41ef612a8ebbdd4b47a811dd4f712e6ef46852814892b99e854627`

## Checker sources

The recorded run used a stock build of [Lean4Lean](https://github.com/digama0/lean4lean/commit/0985461090fdbfc0d69aaf3454bbf9fc25679431) with the pinned [Batteries](https://github.com/leanprover-community/batteries/commit/f2effa3d803fda822b1f97b806c47cf2adfbcbc2) source. The checkout names Lean v4.34.0. The script selects v4.34.1 to match the proof objects, including a Lake path override for the same Batteries revision. The archive contains the [source digests](tools/checker.sha256) and [build script](check/build_checker.sh). The script fetches the two source archives over HTTPS and checks them before extraction. See [provenance](logs/provenance.log.txt).

For a build without network access, preinstall the Lean toolchain and the matching Mathlib tree and set `CHECKER_SOURCES` to a directory containing the following two files with the recorded hashes.

- [lean4lean.tar.gz](https://codeload.github.com/digama0/lean4lean/tar.gz/0985461090fdbfc0d69aaf3454bbf9fc25679431)
- [batteries-f2effa3d803fda822b1f97b806c47cf2adfbcbc2.tgz](https://codeload.github.com/leanprover-community/batteries/tar.gz/f2effa3d803fda822b1f97b806c47cf2adfbcbc2)

The methodological precedent for a fresh replay is the [MIT verification of upstream results](https://math.mit.edu/~drew/schanuel/). The present check was performed locally on this article. The two mathematical arguments share significant dependencies. The checks certify the formal statements under the listed assumptions. They do not certify the prose, historical priority or peer review.
