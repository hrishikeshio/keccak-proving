#!/usr/bin/env bash
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
mathlib=$(cd "${1:?path to the pinned Mathlib checkout}" && pwd)
mkdir -p "${2:?path to the output directory}"
out=$(cd "$2" && pwd)
formal=${3:-"$here/.."}
python3 -B "$here/stage.py" "$out" --formal-root "$formal"
cd "$mathlib"
test "$(git rev-parse HEAD)" = fc4f59e577feb1a4956671bc04ac18aaaf8cd842
version=$(lake env lean --version)
[[ $version == *'version 4.36.0,'*611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9* ]]
printf '%s\n' "$version"
lean=$(lake env which lean)
mathpath=$(lake env printenv LEAN_PATH)
export LEAN_PATH="$out:$mathpath"
for m in Shared CatalogueData Catalogue CatalogueFips LinearGates SpaceLower Semantics FiniteBridge; do
  "$lean" --trust=0 -j1 -s 65536 --root="$out" -o "$out/$m.olean" "$out/$m.lean" 2>&1 | tee "$out/$m.log"
  python3 -B "$here/check-axioms.py" "$out/$m.log"
done
