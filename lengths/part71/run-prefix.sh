#!/usr/bin/env bash
# Reuse the checked source bundle from Part LXX without changing it.
set -euo pipefail
cd "$(dirname "$0")"
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
python3 ../part70/verify686.py --extract "$tmp/src"
cd "$tmp"
python3 src/lower.py 9 9 2 --save rows.txt
python3 src/replay_lower.py 9 9 2 < rows.txt | tee lower.log
grep -qx 'CHECK 9 108 44 5' lower.log
sed 's/65536 : Math/1048577 : Math/' src/upper.cjs > upper.cjs
node upper.cjs 9 9 write data
node src/check-high.cjs 9 9 data | tee upper.log
grep -q '^PASS 9 42 1048577 17 ' upper.log
echo 'PASS through 2y=2^1048577'
