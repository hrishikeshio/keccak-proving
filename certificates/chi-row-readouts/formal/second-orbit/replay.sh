#!/usr/bin/env bash
set -euo pipefail

if [[ $# != 1 ]]; then
  printf 'Usage: bash replay.sh /path/to/pinned-mathlib\n' >&2
  exit 2
fi
src=$(cd -- "$(dirname -- "$0")" && pwd)
mathlib=$(cd -- "$1" && pwd)
work=$(mktemp -d)
trap 'rm -rf -- "$work"' EXIT

test "$(git -C "$mathlib" rev-parse HEAD)" = fc4f59e577feb1a4956671bc04ac18aaaf8cd842
cd -- "$mathlib"
version=$(lake env lean --version)
printf '%s\n' "$version"
[[ $version == *'version 4.36.0,'* && $version == *'611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9'* ]]
mathpath=$(lake env printenv LEAN_PATH)
lake env lean -j1 --trust=0 --root="$src" -o "$work/Numeric.olean" "$src/Numeric.lean"
LEAN_PATH="$work:$mathpath" lake env lean -j1 -s 65536 --trust=0 --root="$src" "$src/Logic.lean"
