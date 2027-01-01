# Part LXXIV · Primes outside the blocks and height comparisons across lengths

[Research draft (PDF)](External-Primes.pdf) · [LaTeX](External-Primes.tex) · [Exact checker](check.py) · [Transcript](checks.txt) · [Checksums](SHA256SUMS)

**Status.** These are proposed necessary conditions and a counting result for the quotient-four case of Erdős problem 686. An isolated solution remains possible. The mathematical proofs await independent review.

For odd length $k=2h+1$, define $x=m+h+1$, $y=n+h+1$ and $P_k(t)=\prod_{i=-h}^h(t-i)$. We require $P_k(x)=4P_k(y)$ with $y>h$ and $x\ge y+k$. Call a prime external if it divides neither block product. Write $S(D)$ for the product of the external primes occurring exactly once in $D$.

## What a single representation would require

| Length | Bound on the product of primes occurring exactly once |
| --- | --- |
| $7$ | $S(16(y^2-4)^7-(x^2-4)^7)>y^{0.11}$ |
| $9$ | $S(4y^9-x^9)>y^{0.22}$ |

For each pair of offsets let $D_{ij}=(x-i)^k-4(y-j)^k$. The draft gives a squarefree external divisor for each $D_{ij}$. Its primes occur in no other difference. At seven and nine these primes have exponent one or two in their own difference. Each divisor exceeds $y^{0.96}$ or $y^{1.66}$ respectively. This uses the following inputs.

- OpenAI's [spectral height theorem](https://github.com/openai/math/tree/a2bbc6fd79ca59f967fa6599169d1e688ca75185/preprints/Absolute-spectral-height-inequalities-on-the-projective-line-December-14-2026) and local calculations for the [dihedral cover](https://github.com/openai/math/tree/a2bbc6fd79ca59f967fa6599169d1e688ca75185/preprints/Beals-conjecture-and-primes-of-order-three-December-14-2026). Sections 1–3 change the orders of the frequency intervals and allow simple and double primes in the difference.
- The earlier finite exclusions in [Part LXX](../part70/) and [Part LXXIII](../part73/), and the common-divisor bounds in [Part LXXII](../part72/). No upper bound of one representation per length is used.

For odd $k\ge11$ and $\log y\ge3000 k^4\log k$, the spectral argument and the geometry alone give $k^2$ such divisors, each exceeding $y^{k/100}$ and containing only primes occurring exactly once in its difference. The prime bounds concern auxiliary integers and are compatible with their sizes.

## Two independent arguments

- **Intersections, page 8.** For every odd $k\ge3$, lines of slopes $u^k=4$ through distinct grid points cannot meet on the affine curve. The argument uses the degree over a cyclotomic field and inversion of a line missing zero. This bounds prime overlap by a nonzero integer independent of $x,y$. The proof also treats other sets of rational offsets.
- **Comparing lengths, Section 7.** Let $k,l\ge7$ be odd with $g=\gcd(k,l)>1$, $b=l/g$, and earlier centres $y\le v$. If $\log y\ge C_g k^2b^2\log(2\max(k,l))$, then $\log v<1000kb\log y$. Here $C_g=30000$ for $g\ge7$ and $1000000$ otherwise. The proof uses interpolation at conjugate points at infinity and a Wronskian. It is independent of the spectral theorem and all previous project estimates.

Using the separation, packing and counting results of [Part LX](../part60/), the comparison gives $O_\eta(T/\log T)$ representations with $T\le k<2T$ and $\log(2n+k+1)\ge T^\eta$ for each fixed $\eta>0$. Every representation counts. At $k=7,9$ the earlier finite exclusions imply that a point of centre $y$ forces every point at $3k$ to have centre below $y^{3000k}$. Section 8 also gives an explicit ceiling via the [Alpöge–Anonymous–Claude effective Roth theorem](https://math.mit.edu/~drew/alpoge-anon-claude/project-11/index.html) and Part LXXIII.

## Reproduction

Run these commands from this directory with Python 3.10 or later. The checker uses only the standard library. Keep assertions enabled.

~~~sh
python check.py > replay.txt
diff -u checks.txt replay.txt
sha256sum -c SHA256SUMS
~~~

The checker encloses logarithms by rational intervals, integrates each piece of the six profiles, tests the numerical margins and checks 282,672 incidences over two finite fields. These incidence checks are independent of the all-length geometric argument. The checker does not establish the spectral inequality, the analytic or geometric arguments, or the earlier project results. The cited external formal proofs were not rerun.

The PDF was built with Tectonic. To rebuild the manuscript, run the following command. A new PDF can differ in metadata.

~~~sh
tectonic -X compile External-Primes.tex
~~~
