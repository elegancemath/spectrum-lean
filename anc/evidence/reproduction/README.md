# Separate reproduction of the formal result

The author supplied an automated audit on 27 December 2026. It concerned the earlier manuscript with PDF digest 892660d126d56c272cfbc303bbff6f55b08cd8be8cac8b514078b00b46e9ca8c and the source bundle identified in NOTICE.md. The 398 source modules in src/ are identical to that build. The revised prose, interface index and bibliography postdate the audit.

The separate build used the same Lean 4.34.1 implementation and the pinned Mathlib cache. It was a reproduction of the proof in another environment. Journal peer review and checking by a distinct kernel implementation are outside its scope.

* cold_build.log.txt is the unedited transcript. Its old crosswalk count refers to that build. kernel.log.txt and routes.log.txt are the two transcripts from that run.
* IndependentStatement.lean was written separately and restates the theorem with its own definition of the exponent. It checks the final proposition by direct application of Paper.theoremOne. The file independent_statement.log.txt is its output. The wrapper is outside the 398 project modules and the 14 replay targets.
* Four dependency tables and the printed contract in the separate check matched the files in the parent directory byte for byte. To avoid duplicates, matched.sha256 gives the hashes of these common files. Run (cd evidence && sha256sum -c reproduction/matched.sha256) from anc/.
* upstream_audit.tsv records the comparison to the 322 source files from the pinned upstream repository. ADAPTED refers to local changes relative to those sources.
* The numerical check and log carry the descriptive stage labels of Section 10. Only the labels have changed. To rerun, use Python 3.11 or later and compare the output of python3 -ISB independent_numeric.py with independent_numeric.log.txt. Its two decimal approximations are explanatory. The stage brackets use rational enclosures.

The reproduction archive supplied by the author has SHA-256 d9fcb175969e24855b2cf25dd9d46c3645fbce65879412c8601eb3fe3c8951b9. The accompanying private correspondence and literature-search export are omitted.
