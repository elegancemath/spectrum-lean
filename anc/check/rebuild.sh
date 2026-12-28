#!/usr/bin/env bash
# Article I. Inputs are a built mathlib checkout and a new, empty work directory.
set -euo pipefail
root=$(cd "$(dirname "$0")/.." && pwd)
ml=$(cd "${1:?Built Mathlib checkout required}" && pwd)
w=$(cd "${2:?Empty work directory required}" && pwd)
test -z "$(ls -A "$w")" || { echo "Use an empty scratch directory" >&2; exit 2; }
cd "$w"
export LEAN_SYSROOT=$(lean --print-prefix)
export LEAN_NUM_THREADS=3
lean --version | tee lean-version.txt
grep -q 5045d0056413266e57c625dcd7c365b10e377c52 lean-version.txt
test -f "$ml/.lake/build/lib/lean/Mathlib/Analysis/SpecialFunctions/Pow/Real.olean"
cmp "$root/check/mathlib-manifest.json" "$ml/lake-manifest.json"
if [ -e "$ml/.git" ]; then
  test "$(git -C "$ml" rev-parse HEAD)" = d13f23b723b8a846827a245b89c10fc7d3f11612
fi
libs="$ml/.lake/build/lib/lean"
for p in "$ml"/.lake/packages/*; do libs="$libs:$p/.lake/build/lib/lean"; done
cp -r "$root/src" build
mkdir verified build/log
export LEAN_PATH="$w/build:$libs"
cd build
python3 -ISB "$root/check/build.py" Paper | tee "$w/build.txt"
if grep -R -E 'sorryAx|uses .sorry.|declaration uses .sorry.' log; then exit 3; fi
cd "$w"
cp "$root/check/Replay.lean" .
lean -j2 -c Replay.c Replay.lean
leanc -O2 -o Replay Replay.c
./Replay verified 2>&1 | tee verified/kernel.log
grep -qx 'OK' verified/kernel.log
