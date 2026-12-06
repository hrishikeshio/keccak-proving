#!/usr/bin/env bash
set -euo pipefail
if [[ $# != 2 ]]; then
  printf 'usage: %s /path/to/mathlib /path/to/output\n' "$0" >&2
  exit 2
fi
here=$(cd "$(dirname "$0")" && pwd)
mathlib=$(cd "$1" && pwd)
mkdir -p "$2"
out=$(cd "$2" && pwd)
python3 -B "$here/assemble.py" "$out/Combined.lean"
cd "$mathlib"
test "$(git rev-parse HEAD)" = fc4f59e577feb1a4956671bc04ac18aaaf8cd842
version=$(lake env lean --version)
[[ $version == *'version 4.36.0,'*611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9* ]]
printf '%s\n' "$version"
lean=$(lake env which lean)
export LEAN_PATH=$(lake env printenv LEAN_PATH)
ulimit -c 0
if [[ -w /proc/self/coredump_filter ]]; then
  printf '0\n' > /proc/self/coredump_filter
fi
"$lean" --trust=0 -j1 -s 65536 --root="$out" -o "$out/Combined.olean" "$out/Combined.lean" 2>&1 | tee "$out/compiler.log"
