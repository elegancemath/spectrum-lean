# Verification during manuscript revision

On 27 December 2026 we compiled all 398 modules of the audited source tree in a fresh directory, using Lean 4.34.1 and the pinned Mathlib dependencies. The entire src/ tree is byte-identical to the one in this package. The log starts with the integrity check of the audited input. Its crosswalk count describes that input. The added interface and reference checks belong to the revised package.

The transcript build_and_replay.log.txt ends with successful kernel replay and route comparison. The files kernel.log.txt, routes.log.txt, modules.tsv, project.tsv, special.tsv, routes.tsv and paper.txt at the parent level matched the new output byte for byte. The file independent_statement.log.txt records a separate invocation on this same build of the restatement in reproduction/. The revised check.sh runs this last step automatically after the route comparison.

This repeats verification with the same kernel implementation and compiled Mathlib dependencies. The human-readable article was revised independently of the frozen Lean modules.
