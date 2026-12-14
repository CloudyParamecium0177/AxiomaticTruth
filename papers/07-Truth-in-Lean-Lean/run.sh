#!/bin/sh
# Use the 4.36 environment of the specified checkout. Write only in a temporary directory.
set -eu
if [ "$#" -ne 1 ]; then
    echo "Usage: sh run.sh /path/to/AxiomaticTruth" >&2
    exit 2
fi
here=$(CDPATH='' cd -- "$(dirname -- "$0")" && pwd -P)
cd "$1/TruthLib"
case "$(lake env lean --version)" in
  *"4.36.0"*"611c117bfaf7"*) ;;
  *) echo "Expected the pinned Lean 4.36.0 toolchain." >&2; exit 1 ;;
esac
tmp=$(mktemp -d)
trap 'rm -rf -- "$tmp"' EXIT
cp "$here"/SegmentCover.lean "$here"/InductionUnion.lean "$here"/BooleanTruth.lean "$here"/NativeBoolean.lean "$here"/BoundedElementarity.lean "$tmp"/
export LEAN_PATH="$(lake env printenv LEAN_PATH):$tmp"
runner=$(lake env which lean)
cd "$tmp"
for name in SegmentCover InductionUnion BooleanTruth NativeBoolean BoundedElementarity; do
    printf '%s\n' "$name.lean"
    "$runner" -j1 -DwarningAsError=true -o "$name.olean" "$name.lean"
done
