#!/usr/bin/env bash
set -euo pipefail
root=$(cd "$(dirname "$0")" && pwd)
case "${1:-quick}" in
  quick) mode=quick ;;
  both) exec bash "$root/lean4lean/reproduce.sh" "${2:?Provide a built Mathlib directory}" "${3:?Provide a new output directory}" ;;
  full) mode=full; ml=$(cd "${2:?Please specify the built mathlib4 directory}" && pwd)
        work=$(cd "${3:?Please specify an empty directory}" && pwd) ;;
  *) echo 'Usage: bash check.sh quick OR bash check.sh full MATHLIB EMPTY-DIR OR bash check.sh both MATHLIB NEW-DIR' >&2;exit 2;;
esac
cd "$root"
sha256sum --check --quiet SHA256SUMS
python3 -ISB check/verify.py
python3 -ISB lean4lean/check/crosscheck.py "$root" --whole
if [ "$mode" = quick ]; then exit; fi
(cd "$ml"; sha256sum --check --quiet "$root/origin/mathlib.sha256")
bash check/rebuild.sh "$ml" "$work"
for name in project.tsv modules.tsv special.tsv; do
  cmp "evidence/$name" "$work/verified/$name"
done
cd "$work"
libs="$ml/.lake/build/lib/lean"
for p in "$ml"/.lake/packages/*; do libs="$libs:$p/.lake/build/lib/lean"; done
export LEAN_SYSROOT=$(lean --print-prefix)
export LEAN_PATH="$work/build:$libs" LEAN_NUM_THREADS=3
cp "$root/check/Routes.lean" .
lean -j2 -c Routes.c Routes.lean
leanc -O2 -o Routes Routes.c
./Routes verified/routes.tsv 2>&1 | tee verified/routes.log
grep -qx 'OK' verified/routes.log
cmp "$root/evidence/routes.tsv" verified/routes.tsv
cp "$root/evidence/reproduction/IndependentStatement.lean" .
lean -j2 -s65536 -DautoImplicit=false -o IndependentStatement.olean IndependentStatement.lean 2>&1 | tee verified/independent_statement.log
cmp "$root/evidence/reproduction/independent_statement.log.txt" verified/independent_statement.log
echo "Restatement, type and axioms OK"
echo "Full Lean build, kernel replay and dependency checks OK"
