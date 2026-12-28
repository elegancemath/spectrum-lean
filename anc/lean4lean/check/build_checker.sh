#!/usr/bin/env bash
# Build the stock checker in a new directory. Source archives are verified before extraction.
set -euo pipefail
export ELAN_TOOLCHAIN=leanprover/lean4:v4.34.1
lean --version | grep -F 5045d0056413266e57c625dcd7c365b10e377c52
base=$(cd "$(dirname "$0")"/.. && pwd)
work=${1:?Supply a new directory for the checker build}
if [[ -n "${CHECKER_SOURCES:-}" ]];then
  localdir=$(cd "$CHECKER_SOURCES" && pwd)
fi
mkdir "$work"
cd "$work"
getsrc(){
  if [[ -n "${localdir:-}" ]]; then
    cp "$localdir/$2" "$2"
  else
    curl --fail --silent --show-error --location --retry 3 --proto '=https' --proto-redir '=https' "https://codeload.github.com/$1" -o "$2"
  fi
}
getsrc digama0/lean4lean/tar.gz/0985461090fdbfc0d69aaf3454bbf9fc25679431 lean4lean.tar.gz
getsrc leanprover-community/batteries/tar.gz/f2effa3d803fda822b1f97b806c47cf2adfbcbc2 batteries-f2effa3d803fda822b1f97b806c47cf2adfbcbc2.tgz
sha256sum --check "$base/tools/checker.sha256"
mkdir lean4lean
tar xzf lean4lean.tar.gz --strip-components=1 -C lean4lean
cd lean4lean
mkdir -p .lake/packages/batteries
tar xzf ../batteries-f2effa3d803fda822b1f97b806c47cf2adfbcbc2.tgz --strip-components=1 -C .lake/packages/batteries
python3 - <<'PY'
import json,pathlib
p=pathlib.Path
d=json.loads(p("lake-manifest.json").read_text())
pkg,=d['packages']
assert pkg['name']=='batteries' and pkg['rev']=='f2effa3d803fda822b1f97b806c47cf2adfbcbc2'
out=dict(name='batteries',type='path',scope=pkg.get('scope',''),dir=str(p('.lake/packages/batteries').resolve()),configFile=pkg['configFile'],manifestFile=pkg['manifestFile'],inherited=pkg.get('inherited',False))
p('paths.json').write_text(json.dumps(dict(version=d['version'],packages=[out])))
PY
lake --packages=paths.json build lean4lean
