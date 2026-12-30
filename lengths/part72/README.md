# Part LXXII · Arithmetic constraints on a single solution at lengths seven and nine

[Research draft (PDF)](Single-Point.pdf) · [LaTeX source](Single-Point.tex) · [Checksums](SHA256SUMS)

**The existence of an isolated solution remains open.** The argument starts with one positive disjoint pair satisfying $B(x)=4B(y)$, where $B(T)=\prod_{i=-h}^h(T-i)$, $k=2h+1$ and $x\ge y+k$. It assumes $\log_2 y\ge 2^{24}$. The finite exclusions in [Part LXX](../part70/) and [Part LXXI](../part71/) cover the lower range. No uniqueness theorem, effective $abc$ theorem or equality of least common multiples is assumed in the large-height proof.

## What a single pair would force

For each of the $k^2$ pairs of entries, Section 4 constructs a divisor $F_{ij}$ of $\gcd(x-i,y-j)$. These divisors are pairwise coprime. Write $\omega$ for the number of distinct prime factors.

| Length | Bound for every $F_{ij}$ | Minimum $\omega(B(y))$ | Minimum $\omega$ of each entry and each of $x-y,x+y$ |
| --- | --- | --- | --- |
| 7 | $y^{2/15}<F_{ij}<y^{0.1465}$ | 49 | 7 |
| 9 | $y^{1/10}<F_{ij}<y^{0.115}$ | 81 | 9 |

The proof uses interpolation on the row and column through each pair, omitting their intersection. The resulting upper bound on the product of the other gcds forces a large divisor at the intersection even after removing a fixed factor for small primes.

A weighted product of the block entries gives a reduced positive fraction $P/Q$. Write $R=\operatorname{rad}(PQ)$ for the product of the distinct prime divisors of $PQ$.

| Length | Required gap | Prime restriction | Minimum $\omega(P)$ and $\omega(Q)$ each |
| --- | --- | --- | --- |
| 7 | $Q^{6.04}<4Q^7-P^7<Q^{6.06}$ | $R^6<Q^5$ | 18 |
| 9 | $Q^{2.87}<4Q^3-P^3<Q^{23/8}$ | $R^{26}<Q^3$ | 32 |

At nine, every prime above seven in $PQ$ has exponent at least three. Section 4 gives an inverse rounding rule for the two centres. The gap and radical constraints alone are necessary conditions. A reconstructed pair must still satisfy the original equation.

## Relation to earlier work

[Thomas Julsgaard, Proposition 10.2 and Theorem 10.6](https://aixiv.online/pdf/2612.03214) treats the 49 matches for equal least common multiples at length seven and the limit of rational functions there. Section 6 adapts the geometric argument to length nine for specified targets, including every irrational element of $\mathbb Q(\sqrt[3]{2})$. For those cubic targets the approximation exponent from contact order and map degree is strictly less than $9/4$. This is insufficient to contradict [Voutier’s estimate](https://doi.org/10.5802/jtnb.586) with exponent $2.4325$ using only the leading height. The statement concerns fixed rational functions and the specified values at infinity.

## Reproduce the calculations

Use Python 3.10 or later with assertions enabled. Only the map check needs NumPy. The four commands below write to standard output.

~~~sh
python check_bounds.py
python check_patterns.py
python check_maps.py 1009
python check_maps.py 1657
~~~

- [Bounds](check_bounds.py) checks the eight integer interpolation inequalities, the denominator and radical estimates, the growth of the individual divisors, the recovery constants and the power gaps. Compare [bounds.txt](bounds.txt).
- [Patterns](check_patterns.py) enumerates 877 and 21,147 partitions using exact rational arithmetic. It finds three and two lines of weights respectively for the criterion in Section 5. Compare [patterns.txt](patterns.txt).
- [Maps](check_maps.py) checks smoothness and 119 full column ranks over each prime field. The case labelled `geometric` in [maps1009.txt](maps1009.txt) and [maps1657.txt](maps1657.txt) has a separate proof in Section 6. Either prime suffices for the rank certificates. Both runs use the same implementation.

The draft was built with `tectonic -X compile Single-Point.tex`. To verify the distributed files in a checkout with LF line endings use `sha256sum -c SHA256SUMS` before rebuilding. The checksums refer to the distributed PDF. The numerical checks cover the stated finite calculations and do not formalize the proof. The draft awaits independent review.
