#!/usr/bin/env bash
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
mathlib=$(cd "${1:?path to pinned Mathlib}" && pwd)
mkdir -p "${2:?path to output}"
out=$(cd "$2" && pwd)
formal=${3:-"$here/.."}
bash "$here/replay-common.sh" "$mathlib" "$out" "$formal"
bash "$here/replay-packed.sh" "$mathlib" "$out"
bash "$here/check-modules.sh" "$mathlib" "$out" MaskEncoding Cardinality CostRule Association DimensionLink KeyShape AllResults ListedExact ListedRule
