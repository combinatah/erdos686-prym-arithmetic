"""Ratio s^2 = R. For each k print: k b hex(A), A = ceil(R^(1/k) 2^(2b+4)).
Even k: b is the least integer with 2^(2*nu*b) > R*4^k*k^(2nu-2)*(k-1)!, nu = 1 + (k%4==0)
(Part IX, Theorem 2: Y^nu < s 2^k k^(nu-1) sqrt((k-1)!)). Odd k: b = BODD (bounded search only).
Usage: python3 roots25.py R KMIN KMAX STEP BODD"""
import sys
from math import factorial
from flint import arb, ctx
R, kmin, kmax, step, bodd = map(int, sys.argv[1:])
for k in range(kmin, kmax+1, step):
    if k % 2 == 0:
        nu = 1 + (k % 4 == 0)
        rhs = R * 4**k * k**(2*nu-2) * factorial(k-1)
        b = 1
        while 2**(2*nu*b) <= rhs: b += 1
    else:
        b = bodd
    ctx.prec = 2*b + 100
    a = (arb(R).root(k) * 2**(2*b+4)).ceil().unique_fmpz()
    assert a is not None
    print(k, b, hex(int(a))[2:])
