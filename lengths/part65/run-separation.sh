#!/usr/bin/env bash
set -euo pipefail
ulimit -c 0
cd "$(dirname "$0")"
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
gmp=${GMP_LIB:--lgmp}
for name in separate replay; do
    "${CXX:-c++}" -std=c++17 -O3 -ffp-contract=off -Wall -Wextra "$name.cpp" "$gmp" -o "$tmp/$name"
done
python3 controls.py "$tmp/separate" "$tmp/replay"
"$tmp/separate" 5 16383 2 dump | "$tmp/replay"
