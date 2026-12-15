"""Exact arithmetic checks of selected identities in Part LXI. Standard Python."""
from math import prod
from itertools import product


def mul(a, b, p):
    c = [0]*len(a)
    for i, x in enumerate(a):
        for j, y in enumerate(b[:len(a)-i]):
            c[i+j] = (c[i+j]+x*y) % p
    return c


def cp(j, slope, p):
    out = [1]+[0]*(len(slope)-1)
    for h in range(1-j, j, 2):
        f = slope[:]
        f[1] += h
        out = mul(out, f, p)
    return out


def branch(j, w, p, order):
    """Solve C_j(R,t) = w^j C_j(1,t) recursively modulo p."""
    v = [1]+[0]*order
    target = [(a*pow(w, j, p)) % p for a in cp(j, v, p)]
    r = [w]+[0]*order
    inv = pow(j*pow(w, j-1, p), -1, p)
    for h in range(1, order+1):
        error = (target[h]-cp(j, r, p)[h]) % p
        r[h] = inv*error % p
    assert cp(j, r, p) == target
    return r


def check_reduction():
    count = 0
    for p in (7, 11, 13, 17, 19):
        for j in range(2, p):
            for w in (2, 3):
                r = branch(j, w, p, p-1)
                s = branch(j+p, w, p, p-1)
                assert s[:p-1] == r[:p-1]
                assert not any(s[1::2])
                # At order p-1 the added full set has nonzero power sum.
                # A rational nonzero slope in F_p masks this in R.
                assert sum(pow(v, p-1, p) for v in range(p)) % p == p-1
                count += 1
    return count


def cpoly(j, x, t):
    return prod(x+h*t for h in range(1-j, j, 2))


def check_chart():
    count = 0
    for j, x, s, t, z in product(range(2, 17), (2, 3, 5), range(-3, 4),
                                  range(-3, 4), (-3, 0, 1, 4)):
        u = x+(t*t-s*s)*z
        diff = cpoly(j, x, s)*cpoly(j, 1, t)-cpoly(j, 1, s)*cpoly(j, u, t)
        if t*t == s*s:
            assert diff == 0
        else:
            assert diff % (t*t-s*s) == 0
            for sign in (-1, 1):
                assert (s*u-sign*t*x) % (t-sign*s) == 0
                assert (s-sign*t) % (t-sign*s) == 0
        # The shift for the uncentred Laurent variable.
        assert cpoly(j, x+2, 1)*(x-j+1) == cpoly(j, x, 1)*(x+j+1)
        count += 1
    return count


def divs(n):
    return [i for i in range(1, n+1) if n % i == 0]


def check_vaughan():
    """Use formal basis vectors for log(prime) to check the convolution."""
    nmax = 400
    divisors = [divs(n) for n in range(nmax+1)]
    prime = [p for p in range(2, nmax+1) if len(divisors[p]) == 2]
    mu = [0, 1]
    for n in range(2, nmax+1):
        mu.append(-sum(mu[d] for d in divisors[n] if d != n))
    def inc(v, w, scalar):
        for p, a in w.items():
            v[p] = v.get(p, 0)+scalar*a
    lam = [{} for _ in range(nmax+1)]
    for p in prime:
        n = p
        while n <= nmax:
            lam[n][p] = 1
            n *= p
    logs = [{} for _ in range(nmax+1)]
    for n in range(1, nmax+1):
        for d in divisors[n]:
            inc(logs[n], lam[d], 1)
    count = 0
    for n in range(1, nmax+1):
        for u in (1, 2, 4, 7, 17):
            out = {}
            if n <= u:
                inc(out, lam[n], 1)
            for d in divisors[n]:
                if d <= u:
                    inc(out, logs[n//d], mu[d])
                for e in divisors[n//d]:
                    if max(d, e) <= u:
                        inc(out, lam[e], -mu[d])
                    if min(d, e) > u:
                        inc(out, lam[e], mu[d])
            assert {p:a for p,a in out.items() if a} == lam[n]
            count += 1
    return count


def check_grids():
    count = 0
    for p in (11, 13, 17, 19, 23, 29, 31):
        for j in range(2, p-1):
            s = {x % p for x in range(1-j, j, 2)}
            assert len(s) == j and sum(x*x for x in s) % p != 0
            stabilizer = {(a, b) for a in range(1, p) for b in range(p)
                          if {(a*x+b) % p for x in s} == s}
            assert stabilizer == {(1, 0), (p-1, 0)}
            count += 1
    return count


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Assertions are required")
    print("Modular branch comparisons through p-2:", check_reduction())
    print("Diagonal chart and shift specializations:", check_chart())
    print("Vaughan convolution identities:", check_vaughan())
    print("Centred grid affine stabilizers:", check_grids())
    print("Constituent checks passed")
