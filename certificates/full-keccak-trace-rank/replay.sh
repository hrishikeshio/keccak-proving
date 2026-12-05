#!/usr/bin/env bash
set -euo pipefail
: "${M4RI_PREFIX:?Set M4RI_PREFIX to the installed prefix with include/m4ri and lib/libm4ri.so.}"
here=$(cd "$(dirname "$0")" && pwd)
prefix=$(cd "$M4RI_PREFIX" && pwd)
out=$(mktemp -d)
trap 'rm -f -- "$out/reference" "$out/rank-m4ri" "$out/matrix.bin"; rmdir -- "$out"' EXIT

ulimit -c 0
ulimit -v 630000
export OMP_NUM_THREADS=1

g++ -std=c++20 -O2 -Wall -Wextra -pedantic "$here/reference.cpp" -o "$out/reference"
gcc -std=c11 -O2 -Wall -Wextra -pedantic "$here/rank_m4ri.c" \
  -isystem "$prefix/include" -L"$prefix/lib" -Wl,-rpath,"$prefix/lib" -lm4ri -o "$out/rank-m4ri"

cd "$out"
timeout 60 ./reference > matrix.bin
test "$(stat -c %s matrix.bin)" = 200320000
sha256sum -c "$here/matrix.sha256"
read -r library_sha _ < <(sha256sum < "$prefix/lib/libm4ri.so")
printf 'M4RI library SHA-256 %s\n' "$library_sha"
LC_ALL=C /usr/bin/time -v timeout 360 ./rank-m4ri < matrix.bin
