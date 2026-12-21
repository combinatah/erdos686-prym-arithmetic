"""Exact test of Part IX, Theorem 1 and the coefficient bound used in Theorem 2.
For k=2h, sqrt(F(T)) = T^h * g(1/T^2) with g(s)^2 = prod_i (1-(2i-1)^2 s).
E = P - sqrt(F) has Laurent coefficient a_l = -g_j at T^(-l-1), l = 2j-h-1, j > h/2.
Claim: a_l > 0 for every such j, and a_l <= (4/pi) M k^l with M = 2^(h-1) sqrt((k-1)!).
We check exactly (rational arithmetic) for j up to h/2 + EXTRA."""
from fractions import Fraction
from math import factorial, pi, sqrt, log
import sys
EXTRA = int(sys.argv[2]) if len(sys.argv) > 2 else 40
HMAX = int(sys.argv[1]) if len(sys.argv) > 1 else 40
worst = float("-inf")
for h in range(1, HMAX+1):
    k = 2*h
    f = [Fraction(1)]
    for i in range(1, h+1):
        c = (2*i-1)**2
        f = [ (f[n] if n < len(f) else 0) - c*(f[n-1] if n >= 1 else 0) for n in range(len(f)+1)]
    J = h//2 + EXTRA
    g = [Fraction(1)]
    for n in range(1, J+1):
        fn = f[n] if n < len(f) else 0
        g.append((fn - sum(g[i]*g[n-i] for i in range(1, n)))/2)
    logM = (h-1)*log(2) + 0.5*sum(log(t) for t in range(1, k))
    for j in range(h//2+1, J+1):
        a = -g[j]
        l = 2*j-h-1
        assert a > 0, (h, j, a)
        # compare logs to avoid overflow: log a <= log(4/pi) + log M + l log k
        r = log(a.numerator) - log(a.denominator) - (log(4/pi) + logM + l*log(k))
        worst = max(worst, r)
    # integrality of 2^h * P
    for j in range(0, h//2+1):
        assert (g[j] * 2**h).denominator == 1, (h, j)
print(f"h=1..{HMAX}: all tail coefficients positive (j up to h/2+{EXTRA}); "
      f"2^h P integral; max log(a_l / bound) = {worst:.3f} (must be <= 0)")
