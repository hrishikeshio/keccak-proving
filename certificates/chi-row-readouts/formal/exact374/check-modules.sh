#!/usr/bin/env bash
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
mathlib=$(cd "${1:?path to Mathlib}" && pwd)
out=$(cd "${2:?path to prepared output}" && pwd)
shift 2
cd "$mathlib"
test "$(git rev-parse HEAD)" = fc4f59e577feb1a4956671bc04ac18aaaf8cd842
lean=$(lake env which lean)
mathpath=$(lake env printenv LEAN_PATH)
export LEAN_PATH="$out:$mathpath"
for module in "$@"; do
  "$lean" --trust=0 -j1 -s 65536 --root="$out" -o "$out/$module.olean" "$out/$module.lean" 2>&1 | tee "$out/$module.log"
  python3 -B "$here/check-axioms.py" "$out/$module.log"
done
