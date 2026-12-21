#!/usr/bin/env bash
# Part LXIX: new even-length certificates with the unmodified Part LXIV
# generators and replays. From this directory:
#   bash extend.sh 16386 32766 4 outA &  bash extend.sh 16388 32768 4 outB
#   python3 join_report.py 16386 32768 2 outA/replay_lower.txt outB/replay_lower.txt \
#       -- outA/replay_upper.txt outB/replay_upper.txt
set -euo pipefail
F=$1; L=$2; S=$3; O=$(mkdir -p "$4" && cd "$4" && pwd)
here=$(cd "$(dirname "$0")" && pwd)
P64="$here/../part64"
B=$(mktemp -d); trap 'rm -rf "$B"' EXIT
for x in upper replay_upper; do
  "${CXX:-c++}" -O3 -Wall -Wextra -std=c++17 -ffp-contract=off \
    "$P64/$x.cpp" "${GMP_LIB:--lgmp}" -o "$B/$x"
done
cd "$P64"
export PYTHONDONTWRITEBYTECODE=1
python3 lower.py "$F" "$L" "$S" --save "$O/rows" > "$O/gen_lower.txt"
python3 replay_lower.py "$F" "$L" "$S" < "$O/rows" > "$O/replay_lower.txt"
"$B/upper" "$F" "$L" "$S" 0 1 | "$B/replay_upper" "$F" "$L" "$S" 0 > "$O/replay_upper.txt"
rm -f "$O/rows"
echo "DONE $F $L $S"
