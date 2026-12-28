# Reproduce the Spectrum Palomar candidate

Use 64-bit Linux with Lean 4.35.0 (the exact toolchain is in `lean-toolchain`), pinned dependencies from `lake-manifest.json`, Python 3, and bubblewrap. A fresh GitHub Actions run on Ubuntu 22.04 passed all checks. Ubuntu 24.04 rejected bubblewrap's user namespace setup on the original hosted runner; the verification was moved without disabling the sandbox.

From the repository root:

```bash
MATHLIB_NO_CACHE_ON_UPDATE=1 lake update
git diff --exit-code -- lake-manifest.json
mapfile -t modules < <(python3 scripts/palomar-cache-roots.py)
lake exe cache get "${modules[@]}"
lake build SpectrumChallenge
lake build SpectrumSolution
lake comparator --config comparator.json
ulimit -s 1048576
lake comparator --config comparator-all.json
```

The all-kernel configuration runs the same bundled checkers as the toolchain's paranoid mode, using the published stock Lean4Lean recursion-budget option. The default Comparator remains the Palomar submission configuration. Both commands use the sandbox; do not disable it.

[Successful hosted run](https://github.com/elegancemath/spectrum-lean/actions/runs/52406686816); [original 4.34.1 archive and logs](https://github.com/elegancemath/spectrum-lean/tree/5ee75ed73373de778fac8e089a7f586ffcea2b86). The original attribution tables under origin/ describe the original snapshot, not new post-migration file hashes.
