#!/usr/bin/env bash
# Linux. The output directory must be new. Run from any working directory.
set -euo pipefail
ulimit -s 1048576
export ELAN_TOOLCHAIN=leanprover/lean4:v4.34.1
here=$(cd "$(dirname "$0")" && pwd)
anc=$(cd "$here/.." && pwd)
ml=$(cd "${1:?built, pinned mathlib4 directory}" && pwd)
out=${2:?new working directory}
mkdir "$out"
out=$(cd "$out" && pwd)
exe=$out/checker/lean4lean/.lake/build/bin/lean4lean
lean --version | grep -F 5045d0056413266e57c625dcd7c365b10e377c52
export LEAN_SYSROOT=$(lean --print-prefix) LEAN_NUM_THREADS=4 JOBS=${JOBS:-5}
bash "$anc/check.sh" quick
bash "$here/check/build_checker.sh" "$out/checker" 2>&1 | tee "$out/lean4lean-build.log"
(cd "$ml";cmp lake-manifest.json "$anc/check/mathlib-manifest.json";sha256sum --check --quiet "$anc/origin/mathlib.sha256")
libs="$ml/.lake/build/lib/lean"
for p in "$ml"/.lake/packages/*; do libs="$libs:$p/.lake/build/lib/lean"; done
cd "$out"
mkdir stage logs build baseline
cp -r "$here/check" .
cp -r "$anc/src" build/
mkdir build/src/log baseline/verified
export LEAN_PATH="$out/build/src:$libs"
run(){ python3 "$out/check/run.py" "$out/logs/$1" "${@:2}"; }
(cd build/src; python3 -ISB "$anc/check/build.py" Paper |tee "$out/logs/build.log")
grep -Fx 'success 398 pending 0 failed []' logs/build.log
if grep -rE 'sorryAx|uses .sorry.|declaration uses .sorry.' build/src/log;then exit 1; fi
(cd baseline
 cp "$anc/check/Replay.lean" .
 lean -j2 -c Replay.c Replay.lean
 leanc -O2 -o Replay Replay.c
 run lean-standard ./Replay verified
 for name in project.tsv modules.tsv special.tsv;do cmp verified/"$name" "$anc/evidence/$name";done)
(cd stage
 cp ../check/ReviewChecks.lean .
 export LEAN_PATH="$PWD:$LEAN_PATH"
 run review lean -j2 -s65536 -o ReviewChecks.olean ReviewChecks.lean
 (cd "$out" && run describe lean -j2 -s65536 check/Describe.lean)
 run extract lean -j2 -s65536 --run ../check/Extract.lean
 # Check the extracted proof closure in isolation, with no project or Mathlib search path.
 export LEAN_PATH="$PWD"
 run fresh "$exe" --fresh -v --config:recDepth=2000000 SpectrumProof
 run mutate lean -j2 -s65536 --run ../check/AttackControl.lean
 sha256sum SpectrumProof.olean WrongProof.olean > ../logs/images.sha256
 if run control "$exe" --fresh -v --config:recDepth=2000000 WrongProof;then echo "Invalid proof accepted";exit 1;fi
 ck="$out/checker/lean4lean"
 LEAN_PATH="$PWD:$ck/.lake/build/lib/lean:$ck/.lake/packages/batteries/.lake/build/lib/lean" \
   lean -j2 -s65536 --run "$out/check/RawControl.lean" |tee "$out/logs/raw-control.txt")
python3 check/crosscheck.py "$anc"
if [[ "${WHOLE:-1}" == 1 ]];then
  cp check/Inventory.lean .
  lean -j2 -c Inventory.c Inventory.lean
  leanc -O2 -o Inventory Inventory.c
  ./Inventory > logs/scopes.log
  run whole "$exe" --fresh -v --config:recDepth=2000000 Paper
  python3 check/crosscheck.py "$anc" --whole |tee logs/crosscheck.log
fi
