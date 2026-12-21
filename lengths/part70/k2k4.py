"""Complete decision of F_k(m) = s^2 F_k(n), m >= n+k, n >= 0, for k = 2 and k = 4.
k=2: X=2m+3, Y=2n+3, (sY-X)(sY+X) = s^2-1.
k=4: A=X^2-5, B=Y^2-5 with X=2m+5, Y=2n+5, (sB-A)(sB+A) = 16(s^2-1),
     since (T^2-1)(T^2-9) = (T^2-5)^2-16.
Every solution gives a factorisation d*e of the right side with 1 <= d < e, so the
divisor scan below is exhaustive. Usage: python3 k2k4.py SMAX"""
import sys
from math import isqrt
def divisors(n):
    out = []
    for d in range(1, isqrt(n)+1):
        if n % d == 0: out.append(d)
    return out
def sols_k2(s):
    res = []
    M = s*s-1
    for d in divisors(M):
        e = M//d
        if (d+e) % (2*s) or (e-d) % 2: continue
        Y, X = (d+e)//(2*s), (e-d)//2
        if Y % 2 == 1 and X % 2 == 1 and Y >= 3 and X >= Y+4:
            n, m = (Y-3)//2, (X-3)//2
            assert (m+1)*(m+2) == s*s*(n+1)*(n+2)
            res.append((n, m))
    return res
def sols_k4(s):
    res = []
    M = 16*(s*s-1)
    for d in divisors(M):
        e = M//d
        if (d+e) % (2*s) or (e-d) % 2: continue
        B, A = (d+e)//(2*s), (e-d)//2
        if A+5 < 0 or B+5 < 0: continue
        X, Y = isqrt(A+5), isqrt(B+5)
        if X*X != A+5 or Y*Y != B+5 or X % 2 == 0 or Y % 2 == 0: continue
        if Y >= 5 and X >= Y+8:
            n, m = (Y-5)//2, (X-5)//2
            F = lambda x: (x+1)*(x+2)*(x+3)*(x+4)
            assert F(m) == s*s*F(n)
            res.append((n, m))
    return res
S = int(sys.argv[1])
fam = lambda s: s % 4 == 2 and s >= 6
k2 = {s: sols_k2(s) for s in range(2, S+1)}
k4 = {s: sols_k4(s) for s in range(2, S+1)}
# the identity family is found by the exhaustive scan
assert all(k2[s] for s in range(2, S+1) if fam(s))
print("k=2 solutions outside the family s = 2 mod 4:")
for s in range(2, S+1):
    if k2[s] and not fam(s): print("  s=%d" % s, k2[s])
print("k=2 solutions with s = 2 mod 4 beyond the identity (n,m) = (t-1, 4t^2+4t-1):")
for s in range(2, S+1):
    if fam(s):
        t = (s-2)//4
        extra = [p for p in k2[s] if p != (t-1, 4*t*t+4*t-1)]
        if extra: print("  s=%d" % s, extra)
print("k=4 solutions:", {s: v for s, v in k4.items() if v} or "none")
print("no k=2 or k=4 representation:", [s for s in range(2, 26) if not k2[s] and not k4[s]], "... (s<=25 shown)")
