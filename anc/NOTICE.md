# Spectrum. Source attribution, 28 December 2026

This is the companion to *An explicit upper bound for the irrationality exponent of e + pi*, by Oleg Shumar. The article explains the human direction, AI assistance and ELEGANCE parameter work. This package is a derivative research project. Neither the upstream authors nor the maintainers of Lean, Mathlib or external verification projects are claimed to have checked or endorsed this extension.

## Formal mathematics

The formal development uses OpenAI's [openai/math Lean sources](https://github.com/openai/math/tree/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI), commit 0a7d702ba75db81ba09de7600adeefcd637588c1, under the Apache License 2.0 reproduced in LICENSE. For the original authors and notices see the headers of the source files. Of the 323 files under src/OAI, 298 match the upstream copies supplied with the original Spectrum package byte for byte. Another 24 adapt those sources. The remaining file, OAI/MinimalColumn.lean, assembles the needed earlier column lemmas. Each modified OAI file carries a notice. The changes specialize column, braid, readout, lift and continuation estimates. The scalar packet in Finite25/Packet.lean is adapted from the formula in Exponential/Displacement/Contradiction.lean. The column argument here does not require the later obstruction to packets.

Mathlib's Diophantine approximation development is used in MuAdd/Dirichlet.lean, with its original author and license notice. Mathlib and Lean are external prerequisites. The version pins in README.md are part of the reproduction instructions.

## Revision trail

The formal sources were taken unchanged from the audited source bundle with SHA-256 6ea07b5cdb8a78e6c35dd87520a7ce75850bb290e88fdda4caf5d7a2b7980714. Its predecessor was the Spectrum bundle with SHA-256 65281550245ebae8da310e064dbc4ae7bcd468ade6bf3f21ed1088bf9b72e094. The quantitative inputs came from the seven-stage ELEGANCE collection with SHA-256 faada53eb3f936e073314fbad9d77c361166fff4aa9ace344bd5e198cb3608ff. None of those archives is required to build this release.

The paper, numerical comparison and stage index now use seven descriptive stages. Original source comments, declaration names, third-party attribution and the source diff are preserved for bytewise reproduction. The file names in a proof trace are identifiers in the source tree.

The origin directory contains

* sources.tsv with a path, upstream digest where applicable, research snapshot digest where applicable, and current digest for each source. A dash means there was no counterpart.
* upstream.diff with the changes to the 24 directly modified upstream files. Paths refer to the two Lean source roots.
* interface-changes.md summarizing the transition from the research code to the paper.
* stages.tsv recording the descriptive stage, the archived manifest and replay digests, and historical counts. The current proof uses the last construction.
* mathlib.sha256 with fingerprints of the Mathlib source modules represented in the replay.
* references.tsv with the bibliographic destinations. The two Lean4Lean references were added on 28 December 2026 to the index of 27 December. Git object identifiers refer to the pinned files or the indicated project commit.

The Apache license included here covers upstream material under that license. It does not set the author's distribution license for the manuscript. No ELEGANCE solver installation or search data is required.

## Additional verification on 28 December 2026

The 398 mathematical modules under src/ are byte-identical to those used for the native and Lean4Lean runs. The new audit directory is lean4lean/. The recorded transcripts have a final .txt extension to distinguish them from temporary TeX files. The original successful replay transcripts are unchanged. Two negative-control backtraces abbreviate the local working directory as documented in lean4lean/README.md. New checks can be run without the earlier article archive or the original review supplement.

Lean4Lean and Batteries are external open-source dependencies. The script in lean4lean/check/build_checker.sh downloads the archived upstream sources at the pinned commits, checks both digests and builds in a separate directory. Each project distributes its own license in the upstream tree.

## Palomar candidate, 29 December 2026

The above counts and fingerprints refer to the frozen original archive; the migration diff records subsequent Lean 4.35.0 compatibility changes. The owner authorizes Apache-2.0 for the Spectrum Lean formalization and its verification scripts in this candidate. Existing third-party copyright notices and licences remain intact. The manuscript and closed ELEGANCE engine are excluded; the manuscript source is retained in the frozen original commit, not in this candidate snapshot. Neither a publication licence for the paper nor an ELEGANCE engine licence is granted here.

The exact mathematical statement is unchanged. See the root README and the public successful verification run for the new toolchain.
