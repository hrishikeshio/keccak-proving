#!/usr/bin/env bash
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
mathlib=$(cd "${1:?path to pinned Mathlib}" && pwd)
mkdir -p "${2:?path to output directory}"
out=$(cd "$2" && pwd)
formal=${3:-"$here/.."}
bash "$here/replay-listed.sh" "$mathlib" "$out" "$formal"
bash "$here/check-modules.sh" "$mathlib" "$out" MaskKey ClosureCore Translation CoverageBatch{0..7} ClosureCheck Coverage Assembly Complete AllReadouts
