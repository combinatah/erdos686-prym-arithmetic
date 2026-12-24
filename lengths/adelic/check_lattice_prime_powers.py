"""Finite checks for Lattice-Prime-Powers.tex. Python 3.10+, standard library.

The geometric calculation uses upper rational sums. The algebra tests
are regression checks, not a proof of any external input.
"""
from collections import Counter
from fractions import Fraction as F
from itertools import product
from math import factorial, gcd, isqrt


def require(ok):
    if not ok:
        raise ArithmeticError("check failed")


def upper_root(x, scale):
    require(x >= 0)
    a = x.numerator * scale**2
    b = x.denominator
    s = isqrt(a // b)
    s += int(b*s*s < a)
    require(b*s*s >= a and (s == 0 or b*(s-1)**2 < a))
    return F(s, scale)


def constants():
    lo, hi = F(1839286, 10**6), F(1839287, 10**6)
    poly = lambda t: t**3-t**2-t-1
    require(poly(lo) < 0 < poly(hi))
    pi_hi = F(3142, 1000)
    require(64*pi_hi*(hi-1)**2 < 27*(lo**4-1)*F(709, 1000)**2)
    require(F(709, 1000)**2 * F(32, 27) < F(772, 1000)**2)
    g_hi = F(1059, 1000)
    require(F(32, 27) < g_hi**3)
    base = F(1544, 1000)/(pi_hi*g_hi)
    require(base > F(45, 100))
    require(base**2 > F(1, 2)**2 * (1-1/(16*g_hi))**3)
    require(4*(1+upper_root(F(2), 10**10))*9/100 < F(9, 10))
    require((4*F(45, 100))**2 > 2)


def strips(mesh, symmetry):
    scale = 10**10 if symmetry else 10**8
    dirs = Counter()
    if symmetry:
        for a in range(1, 10):
            for c in range(0, a+1):
                d = a*a+c*c
                if gcd(a, c) == 1 and d < 100:
                    dirs[d, a+c] += 2 if c in (0, a) else 4
    else:
        for a in range(10):
            for c in range(-9, 10):
                d = a*a+c*c
                if gcd(a, c) == 1 and d < 100 and (a or c > 0):
                    dirs[d, a+abs(c)] += 1
    data = [(d, upper_root(F(w*w, d), scale), n)
            for (d, w), n in dirs.items()]
    etas = [F(0), F(1, 2), F(45, 100)]
    cumulative = [F(0)]*3
    peaks = [(F(0), 0)]*3
    for i in range(mesh, 10*mesh):
        a = F(i, mesh)
        b = F(i+1, mesh)
        parts = [F(0)]*3
        for d, width, count in data:
            if d >= b*b:
                continue
            root = upper_root((b*b-d)/d, scale) * count
            for j, eta in enumerate(etas):
                parts[j] += root * max(0, width-eta*a)
        for j in range(3):
            cumulative[j] += F(2, mesh)*parts[j]/(a*a)
            if (j == 1 and a >= 4) or (j == 2 and a < 4):
                continue
            peaks[j] = max(peaks[j], (cumulative[j]/(a*a), i))
    for eta, (peak, i) in zip(etas, peaks):
        print(f"mesh 1/{mesh}, eta {eta}, peak bin {i}, "
              f"upper bound {-((-peak*10**8)//1)}/100000000")
    return [x for x, i in peaks]


def valuations(n):
    require(n > 0)
    p, fac = 2, {}
    while p*p <= n:
        while n % p == 0:
            n //= p
            fac[p] = fac.get(p, 0) + 1
        p += 1
    if n > 1:
        fac[n] = 1
    return fac


def lattices():
    """Check primitive maxima in ellipsoids with exact log enclosures."""
    count = zeros = 0
    for axes in [(1,), (4,), (2, 3), (4, 4), (3, 5), (1, 3, 6),
                 (3, 4, 6), (4, 4, 4), (2, 2, 3, 4)]:
        d, V = len(axes), 1
        for a in axes:
            V *= a
        vectors = [q for q in product(*(range(-a, a+1) for a in axes))
                   if gcd(*q) == 1 and
                   sum((x*(V//a))**2 for x, a in zip(q, axes)) <= V*V]
        require(all(tuple(int(i == j) for j in range(d)) in vectors
                    for i in range(d)))
        for point in product((-15, -3, 0, 1, 8, 27), repeat=d):
            if not any(point):
                continue
            n2 = sum((x*a)**2 for x, a in zip(point, axes))
            values = {abs(sum(x*y for x, y in zip(q, point))) for q in vectors}
            zeros += int(0 in values)
            values.discard(0)
            require(max(values)**2 <= n2)
            maxima = Counter()
            for value in values:
                maxima |= Counter(valuations(value))
            for r in range(2, 6):
                excess = 1
                for p, e in maxima.items():
                    excess *= p**max(0, e-r+1)
                # ln(2) in (.69,.70), exp(1)>2.71. Round toward a
                # stronger check on both sides of the log inequality.
                lhs = F(70, 100)*(excess.bit_length() if excess > 1 else 0)
                low_n = F(69, 200)*(n2.bit_length()-1)
                low_v = 1
                while (low_v+1)**r <= V:
                    low_v += 1
                rhs = (F(271, 100)*low_v-1)*(d*low_n+r)
                require(lhs <= rhs)
                count += 1
    print(f"Lattice and threshold cases {count}, marks with a zero value {zeros}")


def valuation(a, p):
    require(a != 0)
    e = 0
    while a % p == 0:
        a //= p
        e += 1
    return e


def block(x, k):
    out = 1
    for i in range(k):
        out *= x+i
    return out


def contacts():
    cases = hits = misses = repeated = 0
    for k, p in [(16, 17), (32, 43), (48, 59), (64, 97), (80, 103)]:
        require(p > k and valuations(p) == {p: 1})
        bound = k//16
        deriv = [(-1)**i*factorial(i)*factorial(k-1-i) for i in range(k)]
        pairs = [(a, c) for a in range(-bound, bound+1)
                 for c in range(-bound, bound+1) if gcd(a, c) == 1]
        for i in range(k):
            for j in {i, k-1-i, (5*i+3) % k}:
                for e in (1, 2, 3):
                    mod = p**(2*e)
                    n = 4*k*mod+p**e-j
                    residue = (4*deriv[j]*pow(deriv[i], -1, mod)*(n+j)-i) % mod
                    m = n+k+(residue-n-k) % mod
                    diff = block(m, k)-4*block(n, k)
                    require(m >= n+k and diff < 0 and diff % mod == 0)
                    require(valuation(n+j, p) == valuation(m+i, p) == e)
                    cases += 1
                    for a, c in pairs:
                        h = a*i+c*j
                        require(gcd(a, c, h) == 1 and
                                4*k*k*(a*a+c*c)+h*h <= 12*k*k*bound*bound)
                        T = a*m+c*n+h
                        require(T != 0 and T == a*(m+i)+c*(n+j))
                        contact = 4*a*deriv[j]+c*deriv[i]
                        require((deriv[i]*T-contact*(n+j)) % mod == 0)
                        f = valuation(T, p)
                        require(f >= e and (f > e) == (contact % p == 0))
                        require((f >= 2) == (e >= 2 or contact % p == 0))
                        if e > 1:
                            repeated += 1
                        elif f >= 2:
                            hits += 1
                        else:
                            misses += 1
    require(hits and misses and repeated)
    print(f"Planted congruences {cases}, exact solutions 0")
    print(f"Simple tangent hits {hits}, misses {misses}, repeated cases {repeated}")


def layers():
    # Use scaled integers for both piecewise linear functions.
    count = mismatch = 0
    for beta3 in (1, 2):
        for j in range(1, 41):
            # x=wz/b in units 1/12, gain in units b/36.
            for x in range(12*(j+2)+1):
                def gain(order):
                    return 3*min(x, 12*order)-(3-beta3)*order*x
                delta = gain(j)-gain(1)
                if beta3 == 2 and j == 2:
                    require(max(delta, 0) == max(0, min(2*x-36, 36-x)))
                else:
                    require(delta <= 0)
                count += 1
        for M in range(1, 31):
            for t in range(1, 61):
                d = min(M, t)
                for j in range(M+1):
                    coeff = 3*min(j, t)-(3-beta3)*j
                    require(coeff <= beta3*d-int(j != d))
                    mismatch += 1
    print(f"Simple layer comparisons {count}, order penalties {mismatch}")


def affine_restrictions():
    """Exercise rotated and translated thin boxes from Theorem 11."""
    cases = points = 0
    dot = lambda x, y: sum(a*b for a, b in zip(x, y))
    bases = [((1, 0, 0), (0, 1, 0), (0, 0, 1)),
             ((F(3, 5), F(4, 5), 0), (F(-4, 5), F(3, 5), 0), (0, 0, 1)),
             ((F(1, 3), F(2, 3), F(-2, 3)), (F(2, 3), F(1, 3), F(2, 3)),
              (F(2, 3), F(-2, 3), F(-1, 3)))]
    for base in bases:
        require(all(dot(v, w) == int(i == j) for i, v in enumerate(base)
                    for j, w in enumerate(base)))
    for B in (1, 3, 7, 16):
        k = 16*B
        scale = (F(1, B), F(1, B), F(1, 2*k*B))
        axes = [tuple(s*int(i == j) for j, s in enumerate(scale)) for i in range(3)]
        grid = [tuple(x*s for x, s in zip(q, scale)) for q in product(
            (-2*B, -1, 0, B, 2*B), (-2*B, -B, 0, 1, 2*B),
            (-4*k*B, -1, 0, 1, 4*k*B))]
        for vectors in bases:
            # Check projections of coordinate axes and of differences
            # from a point in each of the translated boxes.
            proj = [tuple(dot(v, x) for v in vectors) for x in grid]
            for widths in [(0, 1, 1), (0, 0, 1), (1, 1, 0),
                           (F(1, 8), F(1, 2), F(3, 4)), (1, 1, 1)]:
                delta = [max(e, *(abs(dot(v, x)) for x in axes))
                         for e, v in zip(widths, vectors)]
                for x in axes:
                    require(sum((dot(v, x)/d)**2 for v, d in zip(vectors, delta)) <= 64)
                for center in proj[::12]:
                    cases += 1
                    for q in proj:
                        diff = [a-b for a, b in zip(q, center)]
                        if all(abs(x) <= e for x, e in zip(diff, widths)):
                            require(1 + sum((x/d)**2 for x, d in zip(diff, delta)) <= 64)
                            points += 1
    print(f"Affine boxes {cases}, enclosed triples tested {points}")



def main():
    constants()
    for mesh, symmetry in [(100, False), (147, True)]:
        a, b, c = strips(mesh, symmetry)
        require(a < F(685, 1000) and b < F(192, 1000) and c < F(81, 1000))
    lattices()
    contacts()
    affine_restrictions()
    layers()
    print("PASS. These finite checks do not establish (C), (D) or impossibility.")


if __name__ == "__main__":
    main()
