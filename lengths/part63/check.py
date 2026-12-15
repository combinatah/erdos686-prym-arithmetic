"""Exact finite checks for Part LXIII. Uses the Python standard library only."""
from fractions import Fraction as Q
from math import gcd
from itertools import product


def mul(f, g, n):
    out = [Q(0)] * (n + 1)
    for i, a in enumerate(f[:n+1]):
        if a:
            for j, b in enumerate(g[:n+1-i]):
                if b:
                    out[i+j] += a*b
    return out


def coeff(j, n):
    return [Q(sum(a**i for a in range(1-j, j, 2)), j) for i in range(n+1)]


def power_binomial(j, u, n):
    # B_j^u, via its logarithmic derivative.
    moment = coeff(j, n)
    p = [Q(1)]
    for r in range(1, n+1):
        p.append(-u * sum(p[r-i]*moment[i] for i in range(1, r+1))/r)
    return p


def series_R(j, w, n):
    # C(z) = R_j(w,z) / w. Compute directly from C B(z/(w C)) = B(z).
    b = power_binomial(j, 1, n)
    c = [Q(1)] + [Q(0)]*n
    def minus_powers():
        inv = [Q(1)]
        for i in range(1, n+1):
            inv.append(-sum(c[r]*inv[i-r] for r in range(1, i+1)))
        it = [Q(1)]+[Q(0)]*n
        for r in range(1, n+1):
            yield r, it
            it = mul(it, inv, n)
    # Each substitution fixes at least one further coefficient.
    for _ in range(n+1):
        v = b[:]
        for r, pp in minus_powers():
            if b[r]:
                for i, a in enumerate(pp[:n+1-r]):
                    v[i+r] -= b[r]*a/w**r
        if v == c:
            break
        c = v
    assert v == c
    R = [w*x for x in c]
    left, right = [Q(1)], [w**j]
    for a in range(1-j, j, 2):
        factor = R[:]
        factor[1] += a
        left, right = mul(left, factor, n), mul(right, [Q(1), a], n)
    assert left == right
    return R


def jets(d, powers):
    n = d*(d+1)
    cols = []
    for i in range(d+1):
        for e in range(d-i+1):
            cols.append([Q(0)]*e + powers[i][:n+1-e])
    return cols


def pivot_rows(cols):
    out = {}
    for v in cols:
        for i, row in out.items():
            if v[i]:
                v = [a-v[i]*b for a, b in zip(v, row)]
        i = next((i for i, x in enumerate(v) if x), None)
        if i is not None:
            out[i] = [x/v[i] for x in v]
    return list(out)


def ranks():
    count = 0
    for d in range(1, 10):
        j, n = d+1, d*(d+1)
        cols = jets(d, [power_binomial(j, i, n) for i in range(d+1)])
        rows = pivot_rows(cols)
        assert len(rows) == len(cols) == (d+1)*(d+2)//2
        # At J=d the defining equation already gives a relation, for d>=2.
        if d >= 2:
            control = jets(d, [power_binomial(d, i, n) for i in range(d+1)])
            assert len(pivot_rows(control)) < len(cols)
        count += 1
    print("Leading coefficient ranks through degree 9:", count)
    print("Rank-deficient controls at J=d:", count-1)
    count = 0
    for d in range(1, 6):
        n = d*(d+1)
        for j in [d+1, d+3, 2*d+7]:
            for w in [Q(1), Q(9, 8), Q(4, 3)]:
                r = series_R(j, w, n)
                pp = [[Q(1)] + [Q(0)]*n]
                for _ in range(d):
                    pp.append(mul(pp[-1], r, n))
                cols = jets(d, pp)
                rank = len(pivot_rows(cols))
                if w == 1:
                    assert rank == d+1
                else:
                    assert rank == len(cols)
                count += 1
    print("Specialized jet ranks including slope-one controls:", count)


def dependency():
    count = 0
    for u, v in product(range(1, 13), repeat=2):
        if gcd(u, v) != 1:
            continue
        a = next(a for a in range(v+1) if (1-a*u) % v == 0)
        b = (1-a*u)//v
        for gamma in (Q(27, 26), Q(101, 99), Q(233, 232)):
            alpha, beta = gamma**u, gamma**v
            assert alpha**a * beta**b == gamma
            for q in range(1, 6):
                k = v*q
                for l in (u*q, u*q+1):
                    assert (alpha**k == beta**l) == (k*u == l*v)
                    if k*u == l*v:
                        assert gcd(k, l) == q
                    else:
                        assert abs(k*u-l*v) >= 1
                    count += 1
    print("Dependent powers including unequal exponents:", count)


def direct():
    """Recheck shifted slope, inverse product, and the final signs."""
    count = 0
    for k in range(2, 50):
        mu = coeff(k, 4)
        m2, m4 = Q(k*k-1, 3), Q((k*k-1)*(3*k*k-7), 15)
        assert mu[2] == m2 and mu[4] == m4
        for w in (Q(19, 17), Q(k+2, k), Q(2*k+3, 2*k)):
            r = series_R(k, w, 4)
            c = m2*(1/w-w)/2
            b = c*c/(2*w) - m2*c/w**2 + m4*(w**-3-w)/4
            assert r == [w, 0, c, 0, b]
            for h in (Q(1, k), Q(-3*k+1, k), Q(2*k+1, 3)):
                x = h**-2
                z = [Q(1), -c*x, -c**2*x**2, -2*c**3*x**3-b*x*x]
                # Check (Z-1) Z^3 + C x Delta Z^2 + B x^2 Delta^3.
                z2 = mul(z, z, 3)
                z3 = mul(z, z2, 3)
                t = mul([0]+z[1:], z3, 3)
                for i in range(1, 4):
                    t[i] += c*x*z2[i-1]
                t[3] += b*x*x
                assert t == [0]*4
                count += 1
    # Exact maximization of the leading expression after scaling by log(4).
    assert Q(1, 9)-Q(1, 5) == -Q(4, 45)
    assert 2*Q(1, 3)**3*Q(9, 4)-Q(4, 45)*3 == -Q(1, 10)
    print("Direct expansion and inversion checks:", count)


if __name__ == "__main__":
    ranks()
    dependency()
    direct()
    print("All constituent checks passed")
