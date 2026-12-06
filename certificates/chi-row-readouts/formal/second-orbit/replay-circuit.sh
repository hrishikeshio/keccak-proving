#!/usr/bin/env bash
set -euo pipefail
if [[ $# != 2 ]]; then
  printf 'usage: %s /path/to/pinned-mathlib /path/to/output\n' "$0" >&2
  exit 2
fi
here=$(cd "$(dirname "$0")" && pwd)
mathlib=$(cd "$1" && pwd)
mkdir -p "$2"
out=$(cd "$2" && pwd)
bash "$here/../rotations/replay.sh" "$mathlib" "$out"
cd "$mathlib"
lean=$(lake env which lean)
mathpath=$(lake env printenv LEAN_PATH)
export LEAN_PATH="$out:$mathpath"
for module in Numeric Logic Functional Geometry11 SecondCost SecondOrbit; do
  "$lean" --trust=0 -j1 -s 65536 --root="$here" -o "$out/$module.olean" "$here/$module.lean" 2>&1 | tee "$out/$module.log"
done
