"""Construct inexact disjoint blocks for the finite-local-test addendum.
All comparisons, including the algebraic slope check, use integers.
"""
from fractions import Fraction
from itertools import count
from math import gcd, isqrt, prod


def combine(modulus, m0, n0, power, m1, n1):
    mul = pow(modulus, -1, power)
    m0 += modulus * (((m1-m0)*mul) % power)
    n0 += modulus * (((n1-n0)*mul) % power)
    return modulus*power, m0, n0


def primes(start):
    for p in count(start):
        if all(p % t for t in range(2, isqrt(p)+1)):
            yield p


def floor_root(a, k):
    x = 1 << ((a.bit_length()+k-1)//k)
    while True:
        y = ((k-1)*x + a//x**(k-1))//k
        if y >= x:
            assert x**k <= a < (x+1)**k
            return x
        x = y


def approximation(Q, k):
    for e in (13, 17, 24):
        bound = Q**e
        D = 1 << (2*bound.bit_length()+16)
        r = Fraction(floor_root(4*D**k, k), D).limit_denominator(bound)
        p, q = r.numerator, r.denominator
        if q >= Q**11 and (p*q-1)**k < 4*q**(2*k) < (p*q+1)**k:
            return p, q
    raise ArithmeticError("Increase the finite test's convergent budget")


def construct(k, t, e):
    base = {2: 3, 3: 2, 5: 1, 7: 1}
    M, m0, n0 = 1, 0, 0
    for p, f in base.items():
        a = f + k.bit_length()
        M, m0, n0 = combine(M, m0, n0, p**(a+f), -1+4*p**a, -1+p**a)
    der = {i: prod(h-i for h in range(1, k+1) if h != i)
           for i in range(1, k+1)}
    stream = primes(max(k+1, 11))
    assignments = {}
    for i in der:
        for j in der:
            for _ in range(t):
                p = next(stream)
                pe = p**e
                w = (4*der[j]*pow(der[i], -1, pe)) % pe
                M, m0, n0 = combine(M, m0, n0, pe*pe, -i+pe*w, -j+pe)
                assignments[p] = i, j
    assert len(assignments) == t*k*k
    X0, Y0 = 2*m0+k+1, 2*n0+k+1
    p, q = approximation(M, k)
    # (lambda Y0 - X0)/(2M), evaluated using p/q with error < 2/q^2.
    w = round(Fraction(p*Y0-q*X0, 2*M))-6
    v = q + (-w*pow(p, -1, q)) % q
    u = (w+v*p)//q
    assert q*u-v*p == w and q <= v < 2*q
    m, n = m0+M*u, n0+M*v
    X, Y = 2*m+k+1, 2*n+k+1
    assert n >= 0 and m >= n+k
    assert (q*X+6*M)**k <= 4*(q*Y)**k <= (q*X+18*M)**k
    A, B = (prod(x+i for i in der) for x in (m, n))
    err = 4*B-A
    assert err > 0 and err**4 * Y**7 < B**4  # epsilon = 1/4
    common = gcd(A, B)
    for prime, f in base.items():
        assert (B//common) % prime and (err//common) % prime**f == 0
    for prime, (i, j) in assignments.items():
        assert (B//common) % prime and (err//common) % prime**e == 0
        for z in (m+i, n+j):
            assert z % prime**e == 0 and z % prime**(e+1)
    assert (m+k)**k < 4*(n+k)**k and (m+1)**k > 4*(n+1)**k
    return k, t, e, len(assignments), M.bit_length(), Y.bit_length()


if __name__ == "__main__":
    print("k  t  e  grid_primes  CRT_bits  centre_bits")
    for k, t, e in [(3, 2, 2), (4, 2, 2), (5, 2, 1), (6, 1, 1),
                    (7, 1, 1), (8, 1, 1), (9, 1, 1)]:
        print(*construct(k, t, e))
    print("All constructed ratios strictly below 4, with error < Y^(-7/4).")
