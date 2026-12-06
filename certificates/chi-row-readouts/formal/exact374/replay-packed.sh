#!/usr/bin/env bash
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
mathlib=$(cd "${1:?path to Mathlib}" && pwd)
out=$(cd "${2:?path to prepared output}" && pwd)
test -s "$out/FiniteBridge.olean"
python3 -B "$here/write-rows.py" "$here/data/packed.json" "$out"
workers=${CHI_REPLAY_JOBS:-2}
[[ $workers =~ ^[1-8]$ ]] || { echo "CHI_REPLAY_JOBS must be between 1 and 8" >&2; exit 2; }
for path in "$out"/Packed[0-3][0-9].lean; do basename "$path" .lean; done |
  xargs -r -P "$workers" -n1 bash "$here/check-modules.sh" "$mathlib" "$out"
