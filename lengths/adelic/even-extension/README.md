# Additional even lengths 16386–16410

Exact lower and upper interval certificates, covering each even length from 16386 through 16410 at all positive starts under the disjoint-block convention. This is a computational extension relying on the earlier written inequalities in [Part LXIV](../../part64/Quadratic-Recovery.tex) and the [Part IX Runge cutoff](../../part9/Positive-Runge-Tails.tex), not an independent proof of those analytic inputs or a uniform impossibility theorem.

The raw lower streams, raw upper streams, generator, and independent Python rational/integer replay are included. Upper streams were also regenerated using BigInt arithmetic and the corresponding exact integer replay during the repository synchronization; matching Git blob hashes are checked against the original local streams.

Replay from this directory (Python 3.9+, do not use -O):

~~~sh
sha256sum -c SHA256SUMS
for k in $(seq 16386 2 16410); do
  python3 lower_replay.py "$k" "lower_$k.txt" || exit 1
  python3 verify_upper.py "$k" "upper_$k.txt" || exit 1
done
~~~

Optional generator (requires C++ and GMP):

~~~sh
g++ -O3 -ffp-contract=off upper_gen.cpp -lgmpxx -lgmp -o upper_gen
./upper_gen 16410 > upper_16410.generated.txt
python3 verify_upper.py 16410 upper_16410.generated.txt
python3 lower_replay.py 16410 lower_16410.generated.txt --generate
~~~

The lower chains terminate at 2^77; the upper chains begin at 2^76 and terminate at or above the required Runge cutoff. The terminal exponents and counts are in coverage.txt. The new k=16410 replay returned LOWER CHECK 16410 388484196 77 3 and UPPER CHECK 16410 76 139486 14.

All interval checks are exact arithmetic; proposal generation may use floating-point operations. The analytic estimates and final exclusion inference have not been independently re-established in this synchronization and are not fully Lean-kernel-verified.
