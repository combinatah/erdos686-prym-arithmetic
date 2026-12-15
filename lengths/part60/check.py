"""Exact finite checks of selected steps of Part LX. Run with python3.
No finite test here asserts a global estimate or the absence of a solution.
"""
from fractions import Fraction as F
from itertools import combinations, product
from math import gcd, prod, isqrt
from random import Random


def mul(a, b, n):
    c = [F(0)] * (n + 1)
    for i, x in enumerate(a[:n+1]):
        for j, y in enumerate(b[:n+1-i]):
            c[i + j] += x * y
    return c


def power(a, e, n):
    c = [F(1)] + [F(0)] * n
    while e:
        if e % 2:
            c = mul(c, a, n)
        a = mul(a, a, n)
        e //= 2
    return c


def reciprocal(a, n):
    c = [1 / a[0]]
    for i in range(1, n+1):
        c.append(-sum(c[i-j]*a[j] for j in range(1, i+1))/a[0])
    return c


def compose(a, b, n):
    assert b[0] == 0
    c = [F(0)] * (n + 1)
    for x in reversed(a[:n+1]):
        c = mul(b, c, n)
        c[0] += x
    return c


def series(j, w, n):
    offsets = list(range(1-j, j, 2))
    mom = [F(sum(x**i for x in offsets), j) for i in range(n+1)]
    # B' = B (log B)'.
    b = [F(1)]
    for i in range(1, n+1):
        b.append(-sum(b[i-t]*mom[t] for t in range(1, i+1))/i)
    # g(v)/v by Lagrange inversion, then D=v/g.
    gv = [power(b, i+1, n)[i]/(i+1) for i in range(n+1)]
    fw = [F(0)] + [x/w for x in reciprocal(b, n)[:n]]
    r = mul([w*x for x in b], compose(reciprocal(gv, n), fw, n), n)
    assert r[0] == w and all(x == 0 for x in r[1::2])
    assert r[2] == -F(j*j-1, 6)*(w-1/w)
    # Recheck directly in the integer-length equation, independent of B,g.
    left, right = [F(1)], [w**j]
    for x in offsets:
        term = r[:]
        term[1] += x
        left, right = mul(left, term, n), mul(right, [1, x], n)
    assert left == right


def runge(j):
    h = j // 2
    a = [F(1)]
    for x in range(1-j, j, 2):
        a = mul(a, [1, x], j)
    b = [F(1)]
    for i in range(1, j+1):
        b.append((a[i] - sum(b[t]*b[i-t] for t in range(1, i)))/2)
        assert 4**i % b[-1].denominator == 0
    assert any(b[h+1:]) and mul(b, b, j) == a


def check_pack():
    count = 0
    for h in range(4, 52):
        for j in range(1, 1025):
            d = max(t for t in range(1, h+1) if j % t == 0)
            r = j // d
            assert r*isqrt(h) <= j or all(r % p for p in range(2, isqrt(h)+1))
            for e in (1, h, max(1, h-1)):
                g = gcd(d, e)
                assert (r*g)*(d//g) == j and (r*g)*(e//g) == r*e
            count += 1
    return count


def colsub(x, a, y):
    return [u-a*v for u, v in zip(x, y)]


def grid_reduction(cols):
    """Eliminate the transformed columns, then round from right to left."""
    n = len(cols[0])
    nu = [max(map(abs, v)) for v in cols]
    assert sorted(nu) == nu
    e = [v[:] for v in cols]
    rows = list(range(n))
    for j in range(n-1):
        pivot = max(range(j, n), key=lambda i: abs(e[j][rows[i]]))
        rows[j], rows[pivot] = rows[pivot], rows[j]
        i = rows[j]
        if e[j][i] == 0:
            return False
        for k in range(j+1, n-1):
            e[k] = colsub(e[k], e[k][i]/e[j][i], e[j])
    decompositions = []
    for j in range(n-1):
        y = cols[j][:]
        rem = y[:]
        a = [F(0)]*(n-1)
        # Solve the lower triangular system from the first pivot row.
        for k in range(j+1):
            i = rows[k]
            a[k] = rem[i]/e[k][i]
            rem = colsub(rem, a[k], e[k])
        assert a[j] == 1 and not any(rem)
        decompositions.append(a[:])
        # Then reduce in reverse order using the original columns.
        for k in reversed(range(j)):
            z = round(a[k])
            y = colsub(y, z, cols[k])
            a = colsub(a, z, decompositions[k])
            assert abs(a[k]) <= F(1, 2)
        assert all(y[i] == sum(a[k]*e[k][i] for k in range(j+1)) for i in rows)
        assert all(abs(y[row]) <= n*2**n*nu[min(i, n-2)]
                   for i, row in enumerate(rows))
    return True


def check_exterior():
    count = 0
    for a in combinations(range(-12, 13), 4):
        if sum(a):
            continue
        # Integer base-two logarithms of abstract minima of product one.
        for r in range(1, 4):
            v = sorted(sum(b) for b in combinations(a, 4-r))
            assert sum(v) == 0 and v[-1]-v[-2] == a[r]-a[r-1]
            assert sum(v[:-1])+v[-2] == a[r-1]-a[r]
            count += 1
    return count


def blocks(n, j):
    return prod(range(n+1, n+j+1))


def main():
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    trials = list(product(range(2, 19), (F(1), F(3, 2), F(4, 3), F(2), F(-3, 2))))
    for j, w in trials:
        series(j, w, 12)
    print("Formal branches through order 12:", len(trials))
    for j in range(2, 102, 2):
        runge(j)
    print("Even Laurent coefficient checks:", 50)
    print("Divisor assignments and reductions:", check_pack())
    print("Exterior power gap identities:", check_exterior())
    rng = Random(686)
    grids = 0
    for n in (4, 6):
        for _ in range(300):
            c = [[F(rng.randrange(-19, 20)*2**(2*k), rng.randrange(1, 8))
                  for _ in range(n)] for k in range(n-1)]
            c.sort(key=lambda v: max(map(abs, v)))
            grids += grid_reduction(c)
    assert grids >= 590
    print("Independent rational column systems:", grids)
    assert blocks(1, 3) == 4*blocks(0, 3) and 1 < 0+3
    assert blocks(4, 2) == 5*blocks(1, 2) and 4 >= 1+2
    print("Overlap and disjoint positive controls: 2")
    print("Constituent checks passed")


if __name__ == "__main__":
    main()
