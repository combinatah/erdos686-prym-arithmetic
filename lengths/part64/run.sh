#!/usr/bin/env bash
# From this directory run bash run.sh. Set GMP_LIB to a path to a
# static library if the default linker cannot find -lgmp.
set -euo pipefail
cd "$(dirname "$0")"
out=$(mktemp -d)
trap 'rm -rf "$out"' EXIT
export PYTHONDONTWRITEBYTECODE=1
for x in upper replay_upper; do
  "${CXX:-c++}" -O3 -Wall -Wextra -std=c++17 -ffp-contract=off \
    "$x.cpp" "${GMP_LIB:--lgmp}" -o "$out/$x"
done
python3 cubic.py
python3 controls.py "$out"
lower() {
  python3 lower.py "$1" "$2" 1 --save "$out/rows" >> "$out/ver_$3.txt"
  python3 replay_lower.py "$1" "$2" 1 < "$out/rows" >> "$out/v$3"'64.txt'
}
upper() {
  "$out/upper" "$1" "$2" "$3" "$4" 1 |
    "$out/replay_upper" "$1" "$2" "$3" "$4" >> "$out/ver_$5.txt"
}
lower 5 16384 l
for k in 32768 65536 131072 262144 524288 1048576; do
  lower "$k" "$k" lp
  upper "$k" "$k" 1 0 p
done
upper 6 16384 2 0 e
upper 5 16383 2 65536 o
python3 report.py "$out"
