# Part LXXIII · A larger exclusion at length nine and the critical approximation exponent

[Research draft (PDF)](Critical-Exponent.pdf) · [LaTeX source](Critical-Exponent.tex) · [Checksums](SHA256SUMS)

**The isolated solution is still open.** This part addresses the quotient-four equation for disjoint positive blocks. For odd length $k$, write $y=n+(k+1)/2$ for the earlier centre and $x=m+(k+1)/2$ for the later centre.

## What the draft establishes

1. **Exclusion at length nine.** The new interval calculation excludes $2^{24}\le\log_2 y\le 2^{27}$. Combining this with the earlier [Part LXXI, Section 2](../part71/Erdos686-Nonic.pdf) excludes $y\le 2^{134217728}$. This uses only the finite portion of that work. The proof in Sections 1–2 does not require a uniqueness theorem or an effective Roth or $abc$ theorem.
2. **A necessary prime-factor inequality.** Any remaining length-nine point has $\gcd(x,y)>y^{0.1093}$. If $x/y=p/q$ is reduced, the primitive triple proportional to $(p^9,4q^9-p^9,4q^9)$ must satisfy $c>2^{268000}\operatorname{rad}(abc)^{37/36}$. Section 5 compares this with the optimal-multiplier statement from [OpenAI](https://math.mit.edu/~drew/abc/) and the reduced-fibre argument in the [explicit treatment of Elkies’s inequality](https://hexagonmath.org/pdf/2612.00908v1). The necessary upper bound on the multiplier has not been proved here.
3. **A smaller upper bound at every odd length.** Section 3 imports [Alpöge–Anonymous–Claude’s effective Roth theorem](https://math.mit.edu/~drew/alpoge-anon-claude/project-11/index.html) and the [height estimates of Part XLV](../part45/Height-Separation.tex). A fractional linear change of coordinates chosen for the candidate height absorbs the error at the critical exponent. For a bound written as $\ln(2y)<2^B$, the exponent $B$ decreases from [Part LVI](../part56/Effective-Exceptions.tex) by a factor greater than 126 at nine, and greater than 9,886 at seven using shifted squares. Both bounds remain far beyond the finite calculations.
4. **A sharp bound for all targets at length nine.** Following [Julsgaard’s septic argument](https://aixiv.online/pdf/2612.03214), Section 4 proves $9T/N\le 9/4$ for every nonconstant rational function over $\mathbb Q$ on the nonic, with $N$ its degree and $T$ its contact order at the real infinity. Equality holds for the slope. [Part LXXII](../part72/) treated specified targets. This bounds the exponent from contact and degree alone.

## Reproduction

Use Python 3.10 or later with NumPy, Node.js 22 or later, and a C++17 compiler supporting AVX2 and OpenMP. Leave assertions enabled. The tested environment used Python 3.12, NumPy 2.3.5, Node.js 24 and MSVC. Run in this directory.

~~~sh
python constants.py
node --max-old-space-size=3600 nine.cjs
~~~

Compare standard output with [constants.txt](constants.txt) and [nine.txt](nine.txt). Timing information goes to standard error. The interval test works with very large integers. A quick smoke test is `node nine.cjs 16 17`. Only the default run covers the stated interval. The small test concerns the numerical inequalities alone. The lower bound on the central gcd is used only on the full interval.

The root bracket is checked by two directed-rounding calculations. Two linearly independent rows exclude each closed interval. The program verifies both a shorter bracket test and the full-bracket inequalities, and it recomputes each determinant exactly. Low limbs in the output are comparison aids. The full integers are regenerated during the run.

Compile the rank sieve with one of the following commands. The Windows command assumes an x64 Visual Studio developer shell.

~~~sh
g++ -O3 -std=c++17 -mavx2 -fopenmp sieve.cpp -o sieve
~~~

~~~powershell
cl.exe /O2 /std:c++17 /arch:AVX2 /EHsc /openmp sieve.cpp
~~~

Then run the complete test.

~~~sh
python replay.py
~~~

Compare standard output with [ranks.txt](ranks.txt). The program builds binary matrices and writes candidate lists locally. Regenerating the full calculation takes several minutes on a multicore machine. The transcript gives a SHA-256 digest per binary matrix. The point selection in `systems.py` uses seeded Python shuffling and modular pivoting. The proof requires the tested ranks, independent evaluation conditions and zero unresolved classes.

| Check | Scope |
| --- | --- |
| [constants.py](constants.py) | Integer and rational parameter checks, explicit bounds and the residual discriminant |
| [nine.cjs](nine.cjs) | Interval construction and integer verification |
| [systems.py](systems.py) | Power-series jets, projection, cross-checks with the original equations |
| [sieve.cpp](sieve.cpp) | Enumeration of target classes, ranks by modular elimination |
| [replay.py](replay.py) | Regeneration, transcript checks and second systems for all 189 survivors |

The rank test uses prime 7 only for orders four through nine. It uses prime 13 for two, three and ten through twenty-nine. These are reductions of linear systems. No smooth model at 7 is needed. The proof imports the characteristic-zero smoothness calculation from [Part LXXII](../part72/check_maps.py).

The LaTeX build command is `tectonic -X compile Critical-Exponent.tex`. Verify the distributed checksums before rebuilding with `sha256sum -c SHA256SUMS` on an LF checkout. The numerical checks do not formalize the proof. The draft awaits independent review.

## Further verification

The first formalization target is the interval lemma. Its inputs are two integer rows, the endpoint powers of two, the integer root bracket and the two bounds on the slope and reduced denominator. The two integer linear combinations must vanish because each has absolute value less than one. A nonzero determinant then contradicts the positive denominator. This splits the numerical certificate from the interpolation lemma.

For the map argument the separate targets are the dimension bound on the pair space, invariance of its rank under a change of target, and the enumeration by coprime polynomial pairs of degree at most four. An independent exact implementation can then verify the reported modular ranks. The external height and effective Roth theorems are explicit dependencies of Section 3 only.
