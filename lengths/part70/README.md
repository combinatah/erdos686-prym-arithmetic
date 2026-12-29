# Part LXX. At most one disjoint quotient-four pair at length seven

[Manuscript (PDF)](Erdos686-Septic.pdf) · [LaTeX source](Erdos686-Septic.tex) · [Audit results](audit.log) · [Checksums](SHA256SUMS)

29 December 2026. AI-assisted research draft for Elijah Jasper. The proofs await independent review and have not been formalized.

For $F_k(n)=\prod_{i=1}^k(n+i)$, consider $F_k(m)=4F_k(n)$ with $n\ge0$ and $m\ge n+k$. At odd length the earlier centre is $y=n+(k+1)/2$.

| Scope | Proposed conclusion | Main inputs |
| --- | --- | --- |
| $k=7$ at every height | At most one pair $(m,n)$ | Sections 1–7, the [Part XLV search](../part45/Height-Separation.tex) and fifteen rank tests |
| Each odd $k\ge 7$ with $\log y\ge k^{240}$ | At most one pair in this range | Sections 8–11, a tensor product of polynomial spaces, height estimates and a trace of differentials |
| All heights as odd $k$ grows | A counting estimate conditional on two project results | Section 12, [Part LX](../part60/Power-Gaps.tex) and [Part LXI](../part61/Modular-Gaps.tex) |

**An isolated solution remains possible.** Page 12 explains why substituting the same point twice forces a polynomial identity. The two rational approximation estimates on that page assume the existence of a solution and have denominator thresholds depending on its height. The general theorem uses natural logarithms. Sections 1–7 specify where base two is used.

## Quick checks

From the repository root, change to `lengths/part70`. Run all commands below there with assertions enabled. The first four Python commands require Python 3.10 or later. The last requires NumPy. The recorded runs used Python 3.12.16.

```sh
sha256sum -c SHA256SUMS
python3 audit.py
python3 bounds.py
python3 rankcheck.py
python3 rankcheck.py 953
python3 cross.py
```

- The audit checks continuity, margins and totals in the transcripts. Regenerate the transcripts below to check the actual search.
- The bounds script recomputes the smoothness resultant, polynomial expansion, analytic constants and the parameter budgets at seven.
- The two split-prime runs compute all fifteen contact systems independently over each prime field. One successful prime suffices per matrix. See ranks.log and ranks953.log.
- The cross-check builds the same maps in a power basis modulo 1009. It uses the matrix routines in locate.py. Only the fixed parameters in rankcheck.py enter the proof. The optional search in locate.py uses floating point to suggest test intervals and is not called by cross.py. See ranks1009.log.
- The proofs of the analytic estimates, the geometric arguments and the general theorem are mathematical arguments in the paper. No machine proof of them is claimed.

## Reproducing the lower range at seven

Use the original [prefix script](../part45/prefix.py) and [large-window verifier](../part45/windows.c). The prefix imports a reduction routine from [Part XLIII](../part43/verify_five.py). The full replay reaches $y^2-4\le 2^{268435458}$, which includes $n\le 2^{134217728}$.

```sh
python3 ../part45/prefix.py > fresh-prefix.log
gcc -O3 -std=c11 ../part45/windows.c "$(gcc -print-file-name=libgmp.a)" -o windows
./windows > fresh-windows.log
diff -u prefix.log fresh-prefix.log
diff -u run45.log fresh-windows.log
```

The C generator requires Linux or a compatible LP64 system with 64-bit GMP 6.x limbs, a static GMP library and matching private half-gcd ABI. It ran here on x86-64 with GCC 14.2.0. The generator calls private GMP internals. The verifier uses public mpz operations to check the bracket, determinant and approximation inequalities. Different builds may select different valid witnesses. The full replay can require substantial memory and many minutes.

To verify only the lower cutoff needed by the main theorem, use this shorter run. This retains the first sixteen bands. The optional 200/99 corollary on page 12 uses all twenty. The original --quick option alone is insufficient.

```sh
sed 's/long cap=268435458;/long cap=37281767;/' ../part45/windows.c > needed.c
gcc -O3 -std=c11 needed.c "$(gcc -print-file-name=libgmp.a)" -o needed
./needed
```

## Supplementary interval calculation

The separate [launcher](verify686.py) packages the lower tests from [Part LXIV](../part64/Quadratic-Recovery.tex), a BigInt implementation of the upper tests, a separate upper checker and cut tests. This computation does not enter the two proposed uniqueness proofs.

| Lengths | Count | Lower intervals | Upper intervals | Cut tests |
| --- | ---: | ---: | ---: | ---: |
| Even, 32,770 through 36,000 | 1,616 | 4,848 | 23,432 | 0 |
| Odd, 5 through 1,023 | 510 | 1,684 | 6,630 | 130,815 |

The even calculation continues [Part LXIX](../part69/Independent-Replay.tex). To pass from intervals to all heights it uses the two exclusion tests of Part LXIV and [Part IX, Theorem 2](../part9/Positive-Runge-Tails.tex). For the doubled centre $Y=2n+k+1$, the launcher checks that its endpoint $2^B$ satisfies

$$
\nu B\ge k+1+(k/2+\nu-1)\lceil\log_2 k\rceil,
$$

where $\nu=2$ for $4\mid k$ and $\nu=1$ otherwise. This covers the Runge upper bound. At odd lengths the upper intervals stop at $Y=2^{65536}$. Cut tests give additional arithmetic restrictions. They do not exclude all larger heights.

The recorded run used Python 3.12.16 and Node.js 24.24.0. Use Node.js 22 or later. The first command runs a sample, the second writes the source programs into a new directory, and the last regenerates the full [transcript](all.log).

```sh
python3 verify686.py --jobs 2
python3 verify686.py --extract components
python3 verify686.py --full --jobs 6 > fresh-all.log
```

The launcher regenerates the witnesses and reads them back with separate checks. Each row gives the length, lower and upper interval counts, number of cut tests and SHA-256 digest of the corresponding upper certificate. The launcher discards temporary JSON files. Different valid witnesses can change digests.

## Provenance

The manuscript cites the [project snapshot](https://github.com/combinatah/erdos686-prym-arithmetic/tree/56991b5a101d9f8e6fd71f8bbab932445a53feb9) used for this calculation. The repository [license](../../LICENSE) applies. The checksum manifest covers every other tracked file in this directory. To rebuild the paper, run `pdflatex Erdos686-Septic.tex` twice using a recent TeX Live distribution with Latin Modern, AMS packages, mathtools, booktabs, geometry, fancyhdr and hyperref.
