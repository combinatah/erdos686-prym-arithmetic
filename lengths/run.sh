#!/usr/bin/env bash
set -eu
d=$(mktemp -d)
trap 'rm -rf "$d"' EXIT
g++ -O3 -std=c++17 search.cpp -lgmpxx -lgmp -o "$d/check"
python3 roots.py > "$d/roots"
pids=()
for i in {0..7}; do
    "$d/check" "$i" 8 < "$d/roots" > "$d/out$i" &
    pids+=("$!")
done
for p in "${pids[@]}"; do wait "$p"; done
sort -n "$d"/out? > "$d/table"
awk '($1!=NR+2 || NF!=4){bad=1} {n+=$3; e+=$4} END{if(bad||NR!=1022)exit 1; printf "%.0f coefficient pairs, %.0f direct tests\n",n,e}' "$d/table" >&2
cat "$d/table"
