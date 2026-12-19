"""Exact controls for Tangent-Contact-Transfer.tex (Python 3, SymPy 1.14).
None of the integer quotient examples has quotient four.
"""
from collections import Counter
from fractions import Fraction as Q
from math import comb, factorial, gcd, lcm, prod
from random import Random
from sympy import Matrix, Rational, primerange
from sympy.matrices.normalforms import hermite_normal_form

counts = Counter()


def pairs(b):
    return [(i, s-i) for s in range(b) for i in range(s+1)]


def val(t, p):
    t = Q(t)
    assert t
    def power(x):
        e = 0
        while x % p == 0:
            x //= p
            e += 1
        return e
    return power(t.numerator)-power(t.denominator)


def mul(a, b):
    return [sum(a[i]*b[d-i] for i in range(d+1))
            for d in range(min(len(a), len(b)))]


def plus(a, c):
    return [a[0]+c]+a[1:]


def powers(a, d):
    ans = [[1]+[0]*(len(a)-1)]
    for _ in range(d):
        ans.append(mul(ans[-1], a))
    return ans


def lead_generators(A, conditions=None):
    """Images of each row on the integer kernel of earlier rows and conditions.

    Reverse the Taylor rows and append the constraints. The column HNF
    is upper triangular, so the diagonal gives the desired generators.
    """
    rows = A[::-1, :]
    if conditions is not None:
        rows = rows.col_join(conditions)
    scale = lcm(*(int(x.q) for x in rows))
    Z = Matrix((scale*rows).tolist())
    piv = Z.rref()[1]
    assert len(piv) == Z.rows
    multiple = abs(int(Z[:, piv].det(method="domain-ge")))
    U = hermite_normal_form(Z, D=multiple)
    assert U.is_upper and U.rows == U.cols == Z.rows
    return [Rational(U[i, i], scale) for i in reversed(range(A.rows))]


def denominator_cases():
    rng = Random(686)
    b = 10
    x = [0, 1]+[0]*(b-2)
    xp = powers(x, b-1)
    for g in (2, 4, 6, 9, 12, 25, 72):
        for r in (2, 3, 4, 5):
            for h in range(4):
                # B = x^r A(x) + y D(x,y), with D(0,0)=g.
                C = {(r, 0): 1, (0, 1): g}
                if h:
                    C.update({(i, j): rng.randint(-6, 6)
                              for i, j in pairs(6)
                              if i+j >= 2 and (j > 0 or i > r)})
                    C[r, 0] = rng.choice([1, -1, 2, 3, 6])
                y = [Q(0)]*b
                for n in range(1, b):
                    yp = powers(y, 5)
                    total = sum(c*yp[j][n-i] for (i, j), c in C.items()
                                if i <= n)
                    y[n] = -Q(total, g)
                yp = powers(y, b-1)
                for n in range(b):
                    assert not sum(c*yp[j][n-i] for (i, j), c in C.items()
                                   if i <= n)
                A = Matrix([mul(xp[i], yp[j]) for i, j in pairs(b)]).T
                res = lead_generators(A)
                D = [int(u.q) for u in res]
                assert D[2] == g//gcd(g, C.get((2, 0), 0))
                for s, f in enumerate(res):
                    assert f.p == 1 and g**(s//r) % D[s] == 0
                    assert not s or D[s] % D[s-1] == 0
                    for i in range(s+1):
                        assert D[s] % (D[i]*D[s-i]) == 0
                    if h == 0:
                        assert D[s] == g**(s//r)
                        counts["sharp_denominator_layers"] += 1
                    counts["denominator_layers"] += 1
                counts["plane_equations"] += 1


def local_translation():
    # f=t^a (t-t0)^s H. Both leading coefficients reach the lower bound
    # whenever H is a unit at both centres, even for p <= s.
    for p in (2, 3, 5, 11, 101):
        for e in (1, 2, 3):
            for a in range(1, 6):
                for s in range(1, 8):
                    t0 = 2*p**e if p > 2 else 3*p**e
                    for H in ([1], [1, -1, 3], [p, 0, p, 1]):
                        n = len(H)+a+s
                        t = [0, 1]+[0]*(n-2)
                        f = mul(mul(powers(t, a)[a], powers(plus(t, -t0), s)[s]),
                                list(H)+[0]*(n-len(H)))
                        shifted = [sum(f[j]*comb(j, i)*t0**(j-i) for j in range(i, n))
                                   for i in range(n)]
                        assert not any(f[:a]) and not any(shifted[:s])
                        assert shifted[s] == t0**a*sum(c*t0**i for i, c in enumerate(H))
                        assert f[a] == (-t0)**s*H[0]
                        assert val(shifted[s], p) >= e*a and val(f[a], p) >= e*s
                        if H[0] == 1:
                            assert val(shifted[s], p) == e*a and val(f[a], p) == e*s
                            counts["sharp_translations"] += 1
                        counts["translations"] += 1


def F(k, t):
    return prod(t+i for i in range(k))


def Fn(k, a):
    v = [1]+[0]*(len(a)-1)
    for i in range(k):
        v = mul(v, plus(a, i))
    return v


def derivative(k, t):
    return Fn(k, [t, 1])[1]


def branch(k, c, x, y, b):
    assert F(k, x) == c*F(k, y)
    fx, fy = derivative(k, x), c*derivative(k, y)
    g = gcd(fx, fy)
    U, V = [Q(x)]+[Q(0)]*(b-1), [Q(y), Q(fx//g)]+[Q(0)]*(b-2)
    for j in range(1, b):
        U[j] = Q(c*Fn(k, V)[j]-Fn(k, U)[j], fx)
    assert U[1] == fy//g
    assert Fn(k, U) == [c*t for t in Fn(k, V)]
    return U, V, g


def binrow(x, i):
    z = [1]+[0]*(len(x)-1)
    for j in range(i):
        z = mul(z, plus(x, -j))
    return [Q(t, factorial(i)) for t in z]


def curve_matrix(X, Y, k, d):
    Z = plus([-u for u in X], 1)
    W = plus([-u for u in Y], 1)
    a = [binrow(Z, i) for i in range(k)]
    b = [binrow(W, j) for j in range(k+1)]
    return Matrix([mul(mul(a[i], b[j % k]), b[k*(j//k)])
                   for i, j in pairs(d+1) if i < k]).T


def projection_checks(k, m, n):
    # These exact comparison curves use the indicated OTHER multiplier.
    c, rem = divmod(F(k, m), F(k, n))
    assert not rem and c > 1 and c != 4 and m >= n+k
    d = 7*k//4
    b = 3 if k <= 4 else 4
    X, Y, g = branch(k, c, m, n, b)
    x, y = plus(X, -m), plus(Y, -n)
    xp, yp = powers(x, b-1), powers(y, b-1)
    A = Matrix([mul(xp[i], yp[j]) for i, j in pairs(b)]).T
    den = lead_generators(A)
    assert all(f.p == 1 and g**(s//2) % f.q == 0 for s, f in enumerate(den))
    L = []
    ps = []
    for i, j in pairs(2*k-1):
        if max(i, j) >= k:
            continue
        t = gcd(m+i, n+j)
        primes = [p for p in primerange(k+1, t+1) if t % p == 0 and c % p]
        if not primes:
            continue
        for p in primes:
            assert val(m+i, p) == val(n+j, p)
            ps.append((p, val(t, p)))
        U, V, _ = branch(k, c, -i, -j, 2)
        L.append(curve_matrix(U, V, k, d))
    assert L and len({p for p, e in ps}) == len(ps)
    R = prod(p**e for p, e in ps)
    C = Matrix.vstack(*L)
    P = curve_matrix(X, Y, k, d)
    gi = lead_generators(P, C)
    Md = lcm(*range(1, d+1))
    for s, f in enumerate(gi):
        # Integral image inclusion on both sides. No height approximation.
        small = sum(1 for i, j in pairs(d-s+1) if i < k)
        g0 = lead_generators(P[:1, :small], C[:, :small])[0]
        assert (f*factorial(d)*den[s].q/R**2).is_Integer
        assert (Md**2*g0/(den[s].q*f)).is_Integer
        for p, e in ps:
            assert val(f, p) >= 2*e
            counts["curve_prime_layers"] += 1
        # Direct Gram determinants give the evaluation norm on the earlier kernel.
        M = C.col_join(P[:s, :])
        row = P[s:s+1, :]
        G = M*M.T
        norm2 = (row*row.T-row*M.T*G.inv()*M*row.T)[0, 0]
        both = M.col_join(row)
        assert norm2 > 0 and G.det(method="domain-ge")*norm2 == (both*both.T).det(method="domain-ge")
        assert f**2/norm2 > 0
        counts["curve_layers"] += 1
    counts["comparison_curves"] += 1


def log_bounds(x):
    """Enclose ln(x) by a rational partial sum and a geometric tail."""
    x = Q(x)
    assert x >= 1
    def unit(y):
        assert 1 <= y <= 2
        z = (y-1)/(y+1)
        lo = 2*sum(z**j/j for j in range(1, 51, 2))
        return lo, lo+2*z**51/(51*(1-z*z))
    a, b = unit(Q(2))
    h = 0
    while x >= 2:
        x /= 2
        h += 1
    u, v = unit(x)
    return h*a+u, h*b+v


def explicit_margins():
    # Rational endpoint controls for the inequalities in Theorem 6.
    lo, hi = lambda x: log_bounds(x)[0], lambda x: log_bounds(x)[1]
    k, t = 2**14, 2**23
    assert Q('.6931') < lo(2) <= hi(2) < Q('.6932')
    assert lo(k) > Q('9.70') and lo(t) > Q('15.9')
    assert lo(Q(k, 3)) > Q('8.60') and lo(Q(k*k, 2000)) > Q('11.8')
    assert 2*hi(2)+(hi(k)+hi(2))/k < Q('1.4')
    assert hi(64*k*k*(k+1)) < Q('.003')*k
    assert Q('1.4')+3*hi(2)+hi(11*(k+2)**2)/k < 4
    assert hi(12) < Q('2.485') and hi(2)/4 < Q('.174')
    for d, margin in [('0.1', '7.26'), ('0.85', '9.13'), ('1', '9.5')]:
        assert 7+Q(d)*hi(12)+Q('.003')+hi(2)/k < Q(margin)
    assert Q('.9')*min(Q('8.60'), Q('8.70')*2-2) > Q('7.26')+Q('.174')*2
    assert k > 2000*8
    assert Q('.15')*(Q('10.8')*8-2) > Q('9.13')+Q('.174')*8
    assert hi(Q(1)/Q('.16')) < Q('1.84')
    K = Q('15.9')
    assert Q('.01')/K*(2*K-Q('2.84')) > Q('.018')
    assert hi(2)/100 < Q('.007') and Q('.16')*t > 10**6
    assert Q('.018')*10**6-Q('.002') > Q('9.5')+Q('.007')*10**6
    assert 32/lo(2) < 47 and 800/lo(2) < 1160
    assert Q('.005')-Q('.001')-Q(47, k) > Q('.001')
    assert Q('.85')**2/2-Q('.32')-Q(47, k) > Q('.001')
    assert 1160*hi(t)/t < Q('.003')
    # Runge cap and occupied-cell count.
    assert (hi(2)-Q('.5')+(hi(2)+hi(k)+Q('.5'))/k)/2 < Q('.11')
    assert hi(2)-Q('.5')+(hi(2)+Q('.5'))/k < Q('.20')
    assert Q('.16')*(2*Q('9.70')-Q('2.84')) > Q('9.70')/4+Q('.11')
    assert Q('.25')-Q('.01')/K > Q('.249')
    assert Q('.249')*t*t > 10**12 and hi(Q(1)/Q('.249')) < Q('1.4')
    assert lo(Q('30.4')) > Q('3.41')
    assert (1-Q(1, 10**6))*Q('3.41')-2/Q('30.4') > Q('3.33')
    assert Q('.93')/4-Q('.02')-Q('.0093')/K > Q('.20')
    counts['effective_rows'] += 3


def scaled_branch(k, j, r, M, size):
    """Solve F(T)=r*k!*M*w at T(0)=-j and check integrality after scaling."""
    T = [Q(-j)]+[Q(0)]*(size-1)
    for i in range(1, size):
        T[i] = Q((r*factorial(k)*M if i == 1 else 0)-Fn(k, T)[i],
                 derivative(k, -j))
        assert (T[i]/M).denominator == 1
    assert Fn(k, T) == [0, r*factorial(k)*M]+[0]*(size-2)
    return T


def clipped_primes():
    # Local quotient-four examples at small primes, without requiring
    # a global integral solution. Verify the scaled branches modulo p^N.
    for k in range(4, 13):
        M, fac = lcm(*range(1, k+1)), factorial(k)
        for p in primerange(2, k+1):
            a = val(M, p)
            for j in (0, k//2, k-1):
                n = p**(3*a+5)-j
                B = F(k, n)//fac
                e = val(B, p)-a
                assert e > 0
                assert [u for u in range(k) if val(n+u, p) >= e+a] == [j]
                i = (2*j+1) % k
                size = 6
                X = scaled_branch(k, i, 4, M, size)
                Y = scaled_branch(k, j, 1, M, size)
                w = Q(B, M)
                x, y = [sum(t*w**u for u, t in enumerate(T)) for T in (X, Y)]
                assert (y-n) == 0 or val(y-n, p) >= size*e+a
                assert val(x+i, p) >= e+a+val(4, p)
                diff = F(k, x)-4*F(k, n)
                assert not diff or val(diff, p) >= size*e+a+val(fac, p)
                assert val(Q(derivative(k, n)*M, fac), p) >= 0
                # The Taylor series of a Newton basis product stays integral.
                E = mul(binrow([-u for u in X], 2),
                        binrow([-u for u in Y], k-3))
                assert all(Q(q).denominator == 1 for q in E)
                counts['scaled_prime_branches'] += 1



if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled.")
    explicit_margins()
    clipped_primes()
    denominator_cases()
    local_translation()
    print(dict(counts), flush=True)
    projection_checks(3, 26, 12)  # quotient nine
    for k in (3, 4, 5, 6):
        for n in (k+4, 3*k+5):
            projection_checks(k, F(k, n), n)
    print(dict(counts))

