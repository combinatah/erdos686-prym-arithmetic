"""Finite controls for Part LXII, using integer and rational arithmetic only.
Run with python3. The examples test constituents, not the main theorems.
"""
from fractions import Fraction as Q
from functools import lru_cache
from math import gcd, lcm, prod
from random import Random


def addscaled(target, source, c):
    for i, a in source.items():
        target[i] = target.get(i, 0) + c*a
        if not target[i]:
            del target[i]


def rank(columns):
    """Incremental sparse column elimination over Q."""
    pivots = {}
    for col in columns:
        v = {i: Q(a) for i, a in col.items() if a}
        while v:
            i = min(v)
            if i not in pivots:
                pivots[i] = {j: x/v[i] for j, x in v.items()}
                break
            addscaled(v, pivots[i], -v[i])
    return len(pivots)


def reductions(s, r, b, f):
    """Check ranks for both maps in the grid height lemma."""
    assert 1 <= r < s and f[s, 0] == 1 and f[r, 0]
    assert all(r <= i+j <= s for i, j in f)

    @lru_cache(None)
    def local(i, j):
        if i+j >= b:
            return {}
        if i < r:
            return {(i, j): Q(1)}
        ans = {}
        for (a, c), z in f.items():
            if (a, c) == (r, 0):
                continue
            assert i-r+a+2*(j+c) > i+2*j
            addscaled(ans, local(i-r+a, j+c), -Q(z, f[r, 0]))
        return ans

    @lru_cache(None)
    def normal(i, j):
        if j >= b:
            return {}
        if i < s:
            return {(i, j): 1}
        ans = {}
        for (a, c), z in f.items():
            if (a, c) == (s, 0):
                continue
            assert i-s+a < i and i-s+a+j+c <= i+j
            addscaled(ans, normal(i-s+a, j+c), -z)
        return ans

    def lower(i, j):
        return {(u, a, c): z for u in range(1, b+1)
                for (a, c), z in normal(i+u, j).items() if c < u}

    for m, red, bound in ((r, local, r*b-r*(r-1)//2),
                          (s-r, lower, (s-r)*b+r*(r-1))):
        d = (m*b+s-1)//s + 2*s
        basis = [(i, j) for i in range(s) for j in range(d-i+1)]
        q = rank(red(i, j) for i, j in basis)
        assert q <= bound and len(basis)-q >= s*s//2
        if m == r and red is local:
            assert q == bound


def check_ranks():
    rng = Random(68662)
    total = 0
    for s in range(2, 7):
        for r in range(1, s):
            for b in (s, s+2, 2*s+1):
                f = {(i, j): rng.randrange(-2, 3)
                     for i in range(s+1) for j in range(s-i+1) if i+j >= r}
                f[s, 0] = 1
                f[r, 0] = rng.choice((-3, -1, 1, 2))
                reductions(s, r, b, {k: v for k, v in f.items() if v})
                total += 2
    return total


def check_height_models():
    c = 0
    for s in range(2, 19):
        for r in range(1, s):
            if gcd(s, r) != 1:
                continue
            for q in (3, 10, 101, 2**37+1):
                x, y = q**r, q**s-q**r
                # x^s-(x+y)^r=0, local multiplicity r at the origin.
                assert x**s == (x+y)**r
                assert gcd(x, y)**s == (x+y)**r
                c += 1
    return c


def check_transport():
    """Use the exact quotient in each example as the loss factor."""
    c = 0
    for k in range(2, 9):
        M = lcm(*range(1, k+1))
        for n in range(65):
            left = list(range(n+1, n+k+1))
            for m in range(n+1, 165):
                right = list(range(m+1, m+k+1))
                ratio, rem = divmod(prod(right), prod(left))
                if rem:
                    continue
                grid = [[gcd(a, b)//gcd(gcd(a, b), M) for a in left] for b in right]
                full = 1
                for row in grid:
                    for v in row:
                        assert gcd(full, v) == 1
                        full *= v
                for u, labels in (list(zip(right, grid)) + list(zip(left, zip(*grid)))):
                    v = prod(labels)
                    assert u % v == 0
                    # Stronger divisibility form of the logarithmic loss.
                    assert (ratio*M**2) % (u//v) == 0
                c += 1
    # Known overlapping quotient-four positive control at length 3.
    assert prod(range(2, 5)) == 4*prod(range(1, 4))
    # A disjoint non-four control.
    assert prod(range(5, 7)) == 5*prod(range(2, 4))
    return c


def check_rolle():
    """Apply scaled differential operators to P(v) exp(b c v).
    With variable w=c*v, the factors become d/dw-a after scaling.
    """
    c = 0
    for d in range(1, 11):
        for b in range(d+1):
            for r in range(d+1):
                order = [a for a in range(d+1) if a != b for _ in range(d+1)] + [b]*r
                for j in range(d+1):
                    p = list(range(1, (r if j == b else d)+2))
                    for a in order:
                        p = [(j-a)*x+(i+1)*y
                             for i, (x, y) in enumerate(zip(p, p[1:]+[0]))]
                    if j == b:
                        exp = prod(range(1, r+2))*prod((b-a)**(d+1)
                                                     for a in range(d+1) if a != b)
                        assert p[0] == exp and not any(p[1:])
                    else:
                        assert not any(p)
                    c += 1
    return c


def check_boxes():
    for b in range(2, 10002):
        d = 10000*b*b
        n = (d+1)**2
        h = 1000*b*b
        assert (h+d+3+12*b*d)*20*b*d < h*n
        assert h+d+1-20*b*d <= -12*b*d
        assert (3*d+h+1)*b < 6*b*d
    return 10000


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    print("Exact local and global rank bounds:", check_ranks())
    print("Smooth and singular gcd models:", check_height_models())
    print("Integral-ratio transport grids:", check_transport())
    print("Exponential interpolation operator blocks:", check_rolle())
    print("Coefficient box budgets:", check_boxes())
    print("All constituent checks passed")
