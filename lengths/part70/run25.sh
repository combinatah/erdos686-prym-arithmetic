#!/usr/bin/env bash
# Part LXX certificate for the quotient 25. From this directory:  bash run25.sh
set -euo pipefail
cd "$(dirname "$0")"
g++ -O3 -std=c++17 search_sq.cpp -lgmpxx -lgmp -o check_sq
python3 roots25.py 25 6 1024 2 1024 > roots_even.txt   # even: b from the Part IX bound
python3 roots25.py 25 5 1023 2 1024 > roots_odd.txt    # odd: b = 1024
./check_sq 25 0 2 6 1024 2 < roots_even.txt > even0.txt & ./check_sq 25 1 2 6 1024 2 < roots_even.txt > even1.txt
wait
./check_sq 25 0 2 5 1023 2 < roots_odd.txt > odd0.txt & ./check_sq 25 1 2 5 1023 2 < roots_odd.txt > odd1.txt
wait
python3 roots25.py 25 5 21 2 65536 > roots_hi.txt && ./check_sq 25 0 1 5 21 2 < roots_hi.txt > hi_5_21.txt
python3 - <<'PY' > root3.txt
from flint import arb, ctx
b=65536; ctx.prec=2*b+100
print(3, b, hex(int((arb(25).root(3)*2**(2*b+4)).ceil().unique_fmpz()))[2:])
PY
./check_sq 25 0 1 3 3 1 < root3.txt > hi3.txt
for f in even0 even1 odd0 odd1; do diff -q $f.txt results/$f.txt; done
echo "certificate complete"
