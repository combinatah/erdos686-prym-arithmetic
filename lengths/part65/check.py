"""Exact finite controls for Part LXV. Python >= 3.9, standard library only."""
from fractions import Fraction
from itertools import combinations
from math import gcd, lcm, prod, comb
from random import Random

rng = Random(68665)


def residual(a, factors):
    return a // gcd(a, prod(factors))


def identities():
    cases = 0
    need_square = None
    for _ in range(20000):
        k = rng.randrange(2, 50)
        x, y = rng.randrange(1, 100000), rng.randrange(1, 100000)
        i, h = rng.sample(range(1, k + 1), 2)
        a, t = x+i, x+h
        b, f = rng.sample(range(y+1, y+k+1), 2)
        d, g = rng.sample(range(y+1, y+k+1), 2)
        c = lcm(residual(a, (b, f)), residual(t, (d, g)))
        z, r = divmod(c*(t*b-a*d)*(t*f-a*g), a*t)
        assert r == 0 and z == t*(c*b*f//a)+a*(c*d*g//t)-c*(b*g+f*d)
        def polynomial(v):
            return c*(t*(b+v)-a*(d+v))*(t*(f+v)-a*(g+v))-z*a*t
        assert polynomial(0) == 0
        assert polynomial(2)-2*polynomial(1) == 2*c*(h-i)**2
        B = rng.randrange(y+1, y+k+1)
        e, w = rng.sample(range(x+1, x+k+1), 2)
        C = lcm(residual(a, (b, f)), residual(B, (e, w)))
        val = C*(e*b-a*B)*(w*f-a*B)
        assert (C*val) % (a*B) == 0
        if val % (a*B) and need_square is None:
            need_square = a, B, b, f, e, w, C
        P = lcm(residual(a, (B, f)), residual(B, (a, w)))
        assert P**2*(w*f-a*B) % (a*B//gcd(a, B)**2) == 0
        cases += 1
    assert need_square is not None
    print("Same-side, opposite-side and mutual divisibility cases each", cases)
    print("One common multiplier can fail on opposite sides (A,B,b,f,e,w,C)", need_square)


def integer_kernel(matrix):
    """One integral null vector by rational echelon reduction."""
    mat = [[Fraction(v) for v in row] for row in matrix]
    width = len(mat[0])
    pivots = []
    for j in range(width):
        r = len(pivots)
        h = next((h for h in range(r, len(mat)) if mat[h][j]), None)
        if h is None:
            continue
        mat[r], mat[h] = mat[h], mat[r]
        mat[r] = [x / mat[r][j] for x in mat[r]]
        for h in range(r+1, len(mat)):
            if mat[h][j]:
                mat[h] = [x-mat[h][j]*y for x, y in zip(mat[h], mat[r])]
        pivots.append(j)
    free = [j for j in range(width) if j not in pivots]
    assert free
    v = [Fraction(0)]*width
    for j in free:
        v[j] = Fraction(rng.randint(1, 10))
    for j, row in reversed(list(zip(pivots, mat))):
        v[j] = -sum(x*y for x, y in zip(row, v))
    multiple = lcm(*(x.denominator for x in v))
    z = [int(x*multiple) for x in v]
    assert any(z) and all(sum(a*b for a, b in zip(z, r)) == 0 for r in matrix)
    return z


def jets():
    checks = 0
    cases = [
        [(1, 1)], [(2, 1)]*2, [(3, 1)]*4, [(4, 2)]*5,
        [(2, 3), (3, 2), (4, 2)], [(1, 2), (3, 1), (4, 1)],
        [(2, 1), (2, 2), (3, 1)], [(1, 1), (2, 2), (2, 3)]]
    for k, data in enumerate(cases, 7):
        D = sum(u for _, u in data)
        assert sum(t*u*(u+1) for t, u in data) < D*(D+3)
        cols = [(a, b) for a in range(D) for b in range(D+1-a)]
        for _ in range(4):
            rows = rng.sample(range(1, k+1), len(data))
            J = {i: rng.sample(range(1, k+1), t) for i, (t, u) in zip(rows, data)}
            U = {i: u for i, (t, u) in zip(rows, data)}
            matrix = []
            for i in rows:
                for j in J[i]:
                    for r in range(U[i]):
                        for s in range(U[i]-r):
                            matrix.append([
                                0 if a < r or b < s else
                                comb(a, r)*comb(b, s)*(-i)**(a-r)*(-j)**(b-s)
                                for a, b in cols])
            coeff = integer_kernel(matrix)
            for x in [0, 1, 6, 24, 100, 120, 210, 10**45, 2**235-1]:
                for y in [0, 1, 3, 10, 24, 36, 105, 10**51, 2**215-1]:
                    P = sum(c*x**a*y**b for (a, b), c in zip(cols, coeff))
                    T = prod((x+i)**U[i] for i in rows)
                    c = lcm(*(residual(x+i, (y+j for j in J[i])) for i in rows))
                    M = c**D*prod(abs(i-h)**max(U[i], U[h]) for i, h in combinations(rows, 2))
                    for i in rows:
                        assert c**U[i]*P % ((x+i)**U[i]) == 0
                    assert M*P % T == 0
                    checks += 1
    print("Integral interpolation systems", 4*len(cases))
    print("Prescribed denominator evaluations", checks)


def matched():
    tests = 0
    for k in range(2, 25):
        for p in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29):
            h = 0
            while p**(h+1) <= k:
                h += 1
            stats = set()
            for x in list(range(4*k))+[p**a-i for a in range(1, 15) for i in [1, k] if p**a >= i]:
                vals = []
                for A in range(x+1, x+k+1):
                    v = 0
                    while A % p == 0:
                        A //= p
                        v += 1
                    vals.append(v)
                stats.add((sum(vals), max(vals)))
            loss = 2 if p == 2 else 0
            for a, b in stats:
                for e, f in stats:
                    if a == e+loss:
                        assert abs(b-f) <= h+loss
                        tests += 1
    print("Compatible pairs of valuation profiles", tests)
    for t in range(3, 10001):
        s, u = t+1, t-2
        D = s*u
        assert D*(D+3)-s*t*u*(u+1) == D > 0
    print("Dimension identities through t = 10000")


if __name__ == "__main__":
    identities()
    jets()
    matched()
