#!/bin/sh
# This expects the pinned package and its SingleTest imports to be built.
set -eu
if [ "$#" -ne 1 ]; then
  echo "Usage: sh run.sh /path/to/AxiomaticTruth" >&2
  exit 2
fi
here=$(CDPATH='' cd -- "$(dirname -- "$0")" && pwd -P)
cd "$1/PropSnd_Lean4"
unset LEAN_PATH
case "$(lake env lean --version)" in
  *"4.24.0"*"797c613eb9b6"*) ;;
  *) echo "Expected the pinned Lean 4.24.0 toolchain." >&2; exit 1 ;;
esac
if [ ! -f .lake/build/lib/lean/PropSnd/Rigidity/SingleTest.olean ]; then
  echo "First run lake build +PropSnd.Rigidity.SingleTest:olean in PropSnd_Lean4." >&2
  exit 1
fi
tmp=$(mktemp -d)
trap 'rm -rf -- "$tmp"' EXIT
cp "$here"/RigidityConsequences.lean "$here"/Check.lean "$tmp"/
export LEAN_PATH="$(lake env printenv LEAN_PATH):$tmp"
runner=$(lake env which lean)
cd "$tmp"
"$runner" --version
for name in RigidityConsequences Check; do
  printf '%s\n' "$name.lean"
  "$runner" -j1 -M3800 -DwarningAsError=true -o "$name.olean" "$name.lean"
done
