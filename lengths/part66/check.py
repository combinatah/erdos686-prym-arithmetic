"""Finite tests for Part LXVI. Python 3.9+, no third-party packages."""
from collections import Counter
from fractions import Fraction as Q
from itertools import product
from math import factorial, gcd, lcm, prod
from random import Random

rng = Random(68666)


def clipped(m, n, k, indices):
    M = lcm(*range(1, len(indices)+1))
    labels = {}
    mass = 1
    for i, j in product(indices, repeat=2):
        g = gcd(m+i, n+j)
        b = g//gcd(g, M)
        assert gcd(b, mass) == 1
        labels[i, j] = b
        mass *= b
    return labels, mass, M


def check_products(m, n, k):
    block = range(1, k+1)
    b, mass, M = clipped(m, n, k, block)
    A = prod(m+i for i in block)
    B = prod(n+i for i in block)
    den = B//gcd(A, B)
    assert gcd(A, B) % mass == 0
    assert (factorial(k)*M*M*den) % (B//mass) == 0
    for slope in (1, -1):
        for t in range(-k+1, 2*k+1):
            c = prod(v for (i, j), v in b.items() if i+slope*j == t)
            assert (m+slope*n+t) % c == 0
    for R in [block] + ([range(-2*k, 2*k+1)] if n > 2*k else []):
        b, mass, M = clipped(m, n, k, R)
        for _ in range(10):
            I, J = ([i for i in R if rng.randrange(2)] for _ in range(2))
            g = gcd(prod(m+i for i in I), prod(n+j for j in J))
            z = prod(b[i, j] for i in I for j in J)
            assert g % z == 0
            assert (factorial(len(R))*M)**2 % (g//z) == 0


def translated_crt(k):
    """Put a known prime power in every cell. Prescribe orders on overlaps."""
    m, n, step = 0, 0, 1
    planted = {}
    p = k
    for i, j in product(range(1, k+1), repeat=2):
        p += 1
        while any(p % u == 0 for u in range(2, p)):
            p += 1
        pe = p**(1+(i+j) % 3)
        planted[i, j] = pe
        inv = pow(step, -1, pe)
        m += step*((-i-m)*inv % pe)
        n += step*((-j-n)*inv % pe)
        step *= pe
    m += 2*step
    b, _, _ = clipped(m, n, k, range(1, k+1))
    assert all(b[z] % planted[z] == 0 for z in b)
    shifts = list(product(range(3), range(3)))
    orders = {}
    for u, v in shifts:
        for i, j in b:
            z = (u-i, v-j)
            orders[z] = max(orders.get(z, 0), rng.randrange(4))
    assert len(orders) == (k+2)**2
    for u, v in shifts:
        val = prod((3*(m+u-x)+5*(n+v-y))**a for (x, y), a in orders.items())
        div = prod(w**orders[u-i, v-j] for (i, j), w in b.items())
        assert val > 0 and val % div == 0
    return len(shifts)


def det(rows):
    """Integer Bareiss determinant with row pivoting."""
    n = len(rows)
    sign, prev = 1, 1
    for i in range(n-1):
        a = next((a for a in range(i, n) if rows[a][i]), None)
        if a is None:
            return 0
        if i != a:
            rows[i], rows[a] = rows[a], rows[i]
            sign *= -1
        piv = rows[i][i]
        for u in range(i+1, n):
            for v in range(i+1, n):
                w = piv*rows[u][v]-rows[i][v]*rows[u][i]
                assert w % prev == 0
                rows[u][v] = w//prev
            rows[u][i] = 0
        prev = piv
    return sign*rows[-1][-1]


def resultant(f, g):
    # Coefficients in ascending X order, retaining specialized leading zeroes.
    rows = []
    for p, s in [(f, len(g)-1), (g, len(f)-1)]:
        for i in range(s):
            rows.append([0]*i+p+[0]*(s-1-i))
    return det(rows)


def interpolate(values):
    # Newton forward differences in the binomial basis.
    ans = [Q(0)]*len(values)
    basis = [Q(1)]
    for r in range(len(values)):
        for j, v in enumerate(basis):
            ans[j] += values[0]*v
        basis = [(a-r*b)/(r+1) for a, b in zip([Q(0)]+basis, basis+[Q(0)])]
        values = [b-a for a, b in zip(values, values[1:])]
    assert all(v.denominator == 1 for v in ans)
    return ans


def check_resultants():
    count = 0
    for r in range(1, 9):
        f = [1]
        for x in range(1031, 1031+r):
            f = [a-x*b for a, b in zip([0]+f, f+[0])]
        for s in [0, 1, r, r+2]:
            for kind in range(3):
                def at(t):
                    g = [t*(i+1) for i in range(s+1)]
                    if kind == 0:
                        return resultant(f, g)
                    if kind == 1:
                        return resultant([f[0]+t]+f[1:], g)
                    return resultant([f[0]+t]+f[1:], [f[0]+2*t]+f[1:])
                degree = r+max(s, r)
                coeffs = interpolate([at(t) for t in range(degree+1)])
                assert coeffs[r] != 0 and not any(coeffs[:r])
                assert at(-19) == sum(v*(-19)**j for j, v in enumerate(coeffs))
                count += 1
    return count


def check_costs():
    for D in range(100, 1100):
        d = Q(1, D)
        assert (1+2*d)**2*(1+3*d+2*d*d) <= 1+20*d
        assert 1+7*d+2*d*d+3*d*(Q(6,5)+d)*(Q(6,5)+2*d) <= 1+20*d
        assert (1+16*d)**2 >= 1+32*d
    for _ in range(500):
        q = rng.randint(1, 12)
        g = rng.randint(100*q, 500*q)
        D = rng.randint(100, g//q)
        start = rng.randrange(q)
        src = range(start, g, q)
        T = range(0, g//D+1, q)
        enlarged = {-a+t for a in src for t in T}
        assert D*len(enlarged) <= (D+2)*len(src)
        assert len({a-b for a in T for b in T}) <= 2*len(T)
    for k in range(2, 30):
        cells = list(product(range(1, k+1), repeat=2))
        for s in (1, -1):
            for h in range(k):
                assert sum(abs(i+s*j-(k+1 if s == 1 else 0)) <= h
                           for i, j in cells) == (2*h+1)*k-h*(h+1)


def check_model():
    for k in [64, 128, 256, 512, 2048]:
        pairs = Random(68666).sample(range(k//2), k//32)
        D = {2*a+b for a in pairs for b in range(2)}
        S = [(i, 1+(34*i+z-1) % k) for i in range(1, k+1) for z in D]
        assert len(S) == k*k//16
        for a, b in [(1,0), (0,1), (1,-1), (1,1)]:
            counts = Counter(a*i+b*j for i, j in S)
            if a*b:
                assert max(counts.values()) <= len(D)
            else:
                assert len(counts) == k and set(counts.values()) == {len(D)}
        if k == 2048:
            # Larger primitive steps give at most ceil(k/16) cells.
            assert len(D) == k//16
            for a in range(1, 16):
                for b in range(-15, 16):
                    if gcd(a, b) == 1:
                        lines = Counter(a*j-b*i for i, j in S)
                        assert max(lines.values()) <= len(D)
        p = Q(k-8, k*k*len(D))
        assert k*k*len(S)*p*p == 16*Q(k-8, k)**2


def check_forms():
    trials = 0
    for k in range(3, 23):
        for h in range((k-1)//2+1):
            hits = sum(abs(i-j) <= h and abs(i+j-k-1) <= h
                       for i, j in product(range(1, k+1), repeat=2))
            assert 2*hits == (2*h+1)**2 + (-1)**(k+1)
        for a, b, c, d in [(1,-1,0,1), (1,1,0,1), (1,-1,1,1),
                           (1,1,1,-1), (2,3,4,-5), (6,0,-7,3)]:
            detU = a*d-b*c
            D = abs(detU)
            sign = 1 if detU > 0 else -1
            R = 2*max(abs(b)+abs(d), abs(a)+abs(c), D, 2)
            M = lcm(*range(1, 2*R*k+2))
            for rep in range(6):
                I = range(-2*k+rng.randrange(k), 2*k+1, 1+rep%3)
                J = range(-k+rng.randrange(k), 2*k+1, 1+rep%2)
                n = rng.randrange(10**24, 10**26)
                m = n+rng.randrange(10**18, 10**19)
                if rep % 2:
                    # Force high powers at primes dividing the determinant.
                    n = D**(60+rep)*n
                    m = D**(60+rep)*m
                A, C = a*m+b*n, c*m+d*n
                total, excess, count = 1, 1, 0
                for r, s in product(I, J):
                    u, v = sign*(d*r-b*s), sign*(a*s-c*r)
                    assert abs(u) <= R*k and abs(v) <= R*k
                    if u % D == v % D == 0:
                        count += (D <= u <= k*D and D <= v <= k*D)
                    small = gcd(A+r, C+s)
                    large = gcd(D*m+u, D*n+v)
                    assert large % small == 0 and D*small % large == 0
                    x, y = small//gcd(small, M), large//gcd(large, M)
                    assert gcd(total, y) == 1 and y % x == 0
                    total *= y
                    excess *= y//x
                assert D % excess == 0
                assert count == sum(a*i+b*j in I and c*i+d*j in J
                                    for i,j in product(range(1, k+1), repeat=2))
                g = gcd(prod(A+r for r in I), prod(C+s for s in J))
                assert g % (total//excess) == 0
                assert (factorial(2*R*k+1)*M)**2 % (g//(total//excess)) == 0
                trials += 1
    return trials


def main():
    assert __debug__, "Use Python without -O"
    cases = 0
    for k in range(2, 19):
        for n in [0, k, 2*k+3, 10**42+k] + [rng.randrange(10**8) for _ in range(8)]:
            for m in [n+k, n+3*k+1, n+rng.randrange(k, 10**10)]:
                check_products(m, n, k)
                cases += 1
    print("Block pairs and both diagonal divisibilities:", cases)
    print("Translated CRT evaluations:", sum(translated_crt(k) for k in range(2, 9)))
    print("Resultant multiplicities:", check_resultants())
    check_costs()
    print("Rounding, progression expansion and strip cardinalities: passed")
    print("Linear forms, lattice counts and clipped excess:", check_forms())
    check_model()
    print("Paired model: axes and diagonals k = 64, 128, 256, 512, 2048; all lines k = 2048")
    print("Finite tests only. No ratio-four solution is assumed or generated.")


if __name__ == "__main__":
    main()
