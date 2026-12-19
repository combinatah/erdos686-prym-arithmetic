"""Exact finite controls for Ambient-Jet-Heights.tex. Tested with SymPy 1.14.
All positive test points are synthetic local data. No global equality is assumed.
Run with python check_ambient_jet_heights.py (assertions enabled).
"""
from collections import Counter
from functools import lru_cache
from math import comb, factorial, gcd, lcm, prod
from sympy import Matrix, Rational, ZZ, factorint, primerange
from sympy.matrices.normalforms import hermite_normal_form as hnf, smith_normal_form

counts = Counter()


def pairs(b):
    return [(i, s-i) for s in range(b) for i in range(s+1)]


@lru_cache(None)
def jet1(x, u, b):
    # Taylor coefficients of binom(-x-U,u) by direct multiplication.
    v = [1] + [0]*(b-1)
    for i in range(u):
        v = [(-x-i)*v[j] - (v[j-1] if j else 0) for j in range(b)]
    return tuple(Rational(t, factorial(u)) for t in v)


def jets(P, b, d):
    x, y = P
    return Matrix([[jet1(x, u, b)[i]*jet1(y, v, b)[j]
                    for u, v in pairs(d+1)] for i, j in pairs(b)])


def integral(A):
    return all(x.is_Integer for x in A)


def smith(A):
    assert integral(A)
    D = smith_normal_form(A, domain=ZZ)
    return [abs(int(D[i, i])) for i in range(min(A.shape)) if D[i, i]]


def image(A, J, c):
    # Upper triangular column Hermite basis of all simultaneous images.
    # Setting the last coordinates to zero gives the actual kernel image.
    Z = (J*c).col_join(A)
    assert integral(Z)
    # Any full minor bounds the HNF determinant by divisibility.
    # Give the modular HNF algorithm this independent multiple.
    piv = Z.rref()[1]
    mult = abs(Z[:, piv].det(method='domain-ge'))
    assert mult
    B = hnf(Matrix(Z.tolist()), D=int(mult))
    assert B.rows == B.cols == Z.rows and B.is_upper
    return B[:J.rows, :J.rows]/c


def sym_power(B, s):
    # Columns are products of the two integer linear forms in B.
    cols = []
    for j in range(s+1):
        v = [1]
        for h in [0]*(s-j) + [1]*j:
            w = [0]*(len(v)+1)
            for i, c in enumerate(v):
                w[i+1] += c*B[0, h]
                w[i] += c*B[1, h]
            v = w
        cols.append(Matrix(v))
    return Matrix.hstack(*cols)


def rough(t, k):
    return prod(int(p)**e for p, e in factorint(t).items() if p > k)


def vp(t, p):
    t = int(t)
    assert t
    s = 0
    while t % p == 0:
        t //= p
        s += 1
    return s


def F(k, x):
    return prod(x+i for i in range(k))


def controls(k, S, primes, powers):
    # Solve the original equation modulo p^(2e) for each assigned prime.
    m = n = 0
    mod = 1
    for (x, y), p, e in zip(S, primes, powers, strict=True):
        assert p > k
        r = p**e
        b = y+r
        a = x
        inv = pow(prod(x+i for i in range(k) if i != -x), -1, p)
        for j in range(1, 2*e):
            a += p**j*((-(F(k, a)-4*F(k, b))//p**j)*inv % p)
        assert (F(k, a)-4*F(k, b)) % (r*r) == 0
        assert vp(a-x, p) == vp(b-y, p) == e
        m += mod*((a-m)*pow(mod, -1, r*r) % (r*r))
        n += mod*((b-n)*pow(mod, -1, r*r) % (r*r))
        mod *= r*r
        counts['local_lifts'] += 1
    # The point can be changed freely by multiples of mod.
    n += mod
    m += 3*mod
    assert (F(k, m)-4*F(k, n)) % mod == 0 and F(k, m) != 4*F(k, n)
    return (m, n)


def local_index(a, b, p, e, w):
    # Generate (U+p^e,V+w*p^e)^a in the truncated Taylor ring
    # directly, before straightening the displacement.
    rows = pairs(b)
    columns = []
    for h in range(a+1):
        for i, j in rows:
            col = []
            for r, s in rows:
                if i <= r <= i+h and j <= s <= j+a-h:
                    val = comb(h, r-i)*comb(a-h, s-j)
                    val *= (p**e)**(h-r+i)*(w*p**e)**(a-h-s+j)
                    col.append(val)
                else:
                    col.append(0)
            columns.append(col)
    M = Matrix(columns).T
    H = hnf(M)
    C = sum(max(a-j, 0)*(b-j) for j in range(b))
    assert H.det() == p**(e*C)
    assert integral(H.inv()*p**(e*(a+b-1)))
    counts['local_ideal_indices'] += 1
    # Use the full jet with the last degree first, isolate its pure layer.
    s = b-1
    if s <= a:
        M = M[-b:, :].col_join(M[:-b, :])
        pure = hnf(M)[:b, :b]
        T = Matrix([[p**e, -w], [0, 1]])
        model = sym_power(T, s)*p**(e*(a-s))
        assert integral(pure.inv()*model) and integral(model.inv()*pure)
        counts['pure_local_equalities'] += 1


def grid(k, S, a, D, primes, powers):
    P = controls(k, S, primes, powers)
    m, n = P
    R = prod(p**e for p, e in zip(primes, powers))
    u = 0
    mod = 1
    for (x, y), p, e in zip(S, primes, powers, strict=True):
        r = p**e
        # T has basis (1,u),(0,R) by the displacement congruences.
        z = -((m-x)//r)*pow((n-y)//r, -1, r) % r
        Bi = (-1)**(-x)*comb(k-1, -x)
        Bj = (-1)**(-y)*comb(k-1, -y)
        assert (4*Bi+Bj*z) % r == 0
        u += mod*((z-u)*pow(mod, -1, r) % r)
        mod *= r
        counts['tangent_congruences'] += 1
    T = Matrix([[1, 0], [u, R]])
    assert T.det() == R
    d = D+2*a
    Md = lcm(*range(1, d+1))
    A = Matrix.vstack(*(jets(z, a, d) for z in S))*Md**a
    r = A.rows
    AD = A[:, :len(pairs(D+1))]
    ss = smith(AD)
    assert len(ss) == r
    tau = ss[-1]
    assert (AD*AD.T).is_positive_definite
    counts['full_rank_grids'] += 1
    J = jets(P, a+1, d)
    c = Md**a
    for b in range(1, a+2):
        N = b*(b+1)//2
        M = image(A, J[:N, :], c)
        gamma = M.det()
        C = sum(max(a-j, 0)*(b-j) for j in range(b))
        fact = rough(factorial(d), k)
        assert (gamma*(fact*Md**b)**N/R**C).is_Integer
        # For an upper inclusion use all primes except the assigned
        # ones as unprescribed, so even accidental extra rough primes
        # of the synthetic point are cleared.
        W = lcm(*(gcd(m-x, n-y) for x, y in S))
        assert W % R == 0 and gcd(W//R, R) == 1
        mult = tau*(W//R)**(a+b-1)
        assert (R**C*mult**N/gamma).is_Integer
        counts['global_jet_bounds'] += 1
        s = b-1
        lower = J[:N-b, :]*c
        layer = image(A.col_join(lower), J[N-b:N, :], c)
        model = R**(a-s)*sym_power(T, s)
        assert integral(model.inv()*layer*(fact*Md**s))
        assert integral(layer.inv()*model*mult)
        counts['global_layer_sandwiches'] += 1
        if b > 1:
            assert gamma == prev*layer.det()
            counts['determinant_ratios'] += 1
        prev = gamma
        # Covolume squared of the projection equals the ratio of
        # squared kernel covolumes. Compare by reordered Gram and
        # Hermite calculations against the orthogonal projection formula.
        if b in (1, a+1):
            M0 = A.col_join(lower)
            B = J[N-b:N, :]
            M1 = M0.col_join(B*c)
            def ker_covol_sq(X):
                # Work column by column modulo a nonzero minor.
                # The square basis has the same Smith factors.
                mul = abs(X[:, X.rref()[1]].det(method='domain-ge'))
                HX = hnf(Matrix(X.tolist()), D=int(mul))
                return (X*X.T).det(method='domain-ge')/HX.det()**2
            gram = B*B.T-(B*M0.T)*(M0*M0.T).inv()*(M0*B.T)
            assert ker_covol_sq(M0)/ker_covol_sq(M1) == layer.det()**2/gram.det(method="domain-ge")
            counts['projected_gram_identities'] += 1


def dual_tests(p):
    # A permutation on 0..p-2 supported on two rational lines.
    # Modulo p the two lines merge and polynomial evaluation loses rank.
    k = p-1
    e, D = k//2, k-2
    t = D-e
    S = [(-((2*y+1) % p), -y) for y in range(k)]
    assert all(0 <= -x < k for x, _ in S)
    A = Matrix.vstack(*(jets(z, 1, D) for z in S))*lcm(*range(1, D+1))
    E = A[:, :len(pairs(e+1))]
    sd, se = smith(A), smith(E)
    assert len(sd) == len(se) == k
    assert vp(sd[-1], p) > 0
    assert vp(se[-t-1], p) >= vp(sd[-1], p)
    # A primitive left functional given by a (k-1)-st difference.
    w = [(-1)**y*comb(k-1, y) for y in range(k)]
    assert all(int(x) % p == 0 for x in A.T*Matrix(w))
    W = Matrix([[w[y]*(-y)**j for j in range(t+1)] for y in range(k)])
    assert W[:t+1, :].det() % p
    assert all(int(x) % p == 0 for x in E.T*W)
    assert sum(x % p == 0 for x in se) == t+1
    counts["smith_amplifications"] += 1
    counts["dual_directions"] += t+1



def curve_check(k):
    # Work in Z=1-X, W=1-Y. Independently reduce every full Newton
    # basis polynomial by division by the curve, monic up to a constant.
    import sympy as sp
    Z, W = sp.symbols("Z W")
    d = 7*k//4
    Md = lcm(*range(1, d+1))
    def bn(t, s):
        return prod(t-i for i in range(s))/sp.factorial(s)
    curve = sp.Poly(bn(Z-1, k)-4*bn(W-1, k), Z, W, domain=sp.QQ)
    inds = [(i, j % k, j//k) for i, j in pairs(d+1) if i < k]
    mons = [(i, j+k*v) for i, j, v in inds]
    # In ordinary monomials the curve basis is triangular.
    def col(f):
        return Matrix([f.coeff_monomial(m) for m in mons])
    B = Matrix.hstack(*(col(sp.Poly(bn(Z, i)*bn(W, j)*bn(W, k)**v,
                                     Z, W, domain=sp.QQ)) for i, j, v in inds))
    inv = B.inv()
    for i, j in pairs(d+1):
        f = sp.Poly(bn(Z, i)*bn(W, j), Z, W, domain=sp.QQ)
        rem = f.rem(curve)
        assert set(rem.monoms()) <= set(mons)
        c = inv*col(rem)
        assert integral(c*Md**2) and B*c == col(rem)
        counts["curve_conversions"] += 1

    def tangent(z, v, deriv):
        x, y = z
        def bw(t, j):
            return jet1(t-1, j, 2)
        out = []
        for i, j, w in inds:
            a, a1 = bw(x, i)
            b, b1 = bw(y, j)
            c, c1 = bw(y, w*k)
            out.append(v*a*b*c+deriv*(4*(-1)**(-x)*comb(k-1, -x)*a1*b*c
                        + (-1)**(-y)*comb(k-1, -y)*a*(b1*c+b*c1)))
        return Matrix([out])
    S = [(0, -1), (-2, -1), (-1, -2)]
    primes = list(primerange(2*k+1, 100))[:len(S)]
    powers = [1, 2, 1]
    P = controls(k, S, primes, powers)
    # For positive arguments use the evaluation alone, since a tangent
    # direction is indexed by a grid point only.
    ev = Matrix([[jet1(P[0]-1, i, 1)[0]*jet1(P[1]-1, j, 1)[0]
                  *jet1(P[1]-1, w*k, 1)[0] for i, j, w in inds]])
    A = Matrix.vstack(*(tangent(z, v, 1-v) for z in S for v in (1, 0)))*Md
    g = image(A, ev, 1)[0, 0]
    for p, e in zip(primes, powers, strict=True):
        assert vp(g, p) == 2*e
        counts["curve_assigned_valuations"] += 1



def finite_test(k, m, d, J, R):
    """Exact sufficient inequality only. No assertion of the product equation."""
    B = rough(factorial(d), k)*lcm(*range(1, d+1))**2
    series = sum(Rational((2*(m+d+1))**w, factorial(w)) for w in range(d+1))
    return 5*(B*J*series)**2 < R**4


def finite_tangents():
    # Synthetic disjoint starts m=2n. Take only the indicated diagonal
    # cells (-2j,-j). This tests the leading-form argument separately
    # from the ratio-four equation, which these starts do not satisfy.
    for k in range(7, 14):
        s = (k+1)//2
        n = factorial(2*k)*101**24
        m = 2*n
        assert F(k, m) != 4*F(k, n)
        S = [(-2*j, -j) for j in range(s)]
        R = 1
        for x, y in S:
            t = gcd(m-x, n-y)
            for p in primerange(2, k+1):
                t //= p**vp(t, p)
            assert t > 1 and gcd(t, R) == 1
            R *= t
        def ev(b, x, y):
            return (x-2*y)**2*prod((x+2*j if j < b else y+j) for j in range(s))
        d = s+2
        for b in range(s+1):
            coeffs = [sum((-1)**(i+j-u-v)*comb(i, u)*comb(j, v)*ev(b, -u, -v)
                          for u in range(i+1) for v in range(j+1))
                      for i, j in pairs(d+1)]
            J = max(map(abs, coeffs))
            assert finite_test(k, m, d, J, R)
            assert not finite_test(k, m, d, J*R**2, R)
            v = Matrix(coeffs)
            assert all((jets(z, 3, d)*v).is_zero_matrix for z in S)
            val = jets((m, n), 3, d)*v
            # pairs(3) has order 1, V, U, V^2, UV, U^2.
            assert val[5] and val == Matrix([0, 0, 0, 4, -4, 1])*val[5]
            counts["nonzero_square_forms"] += 1
    # Every mixed discriminant of these model generators is divisible
    # by the fourth power of the lattice index.
    for R in range(2, 45):
        for t in (0, 1, R//2, R-1):
            B = R*sym_power(Matrix([[1, 0], [t, R]]), 2)
            G = B.T*Matrix([[0, 0, -2], [0, 1, 0], [-2, 0, 0]])*B
            assert integral(G/R**4)
            counts["mixed_discriminant_matrices"] += 1



if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions.")
    for a in range(1, 5):
        for b in range(1, 7):
            for p in (2, 3, 11):
                for e in (1, 2):
                    for w in (0, 2, -3):
                        local_index(a, b, p, e, w)
    for p in (7, 11, 13, 17, 19):
        dual_tests(p)
    for k, S, a, D in [
            (3, [(0, 0), (-2, -1)], 1, 2),
            (4, [(0, -2), (-1, -1), (-2, -3)], 1, 3),
            (4, [(0, 0), (-1, -2)], 2, 3),
            (5, [(-2, -1), (0, -1), (-4, -3)], 2, 4),
            (5, [(-1, -1), (-2, -3)], 3, 5)]:
        for i in range(2):
            primes = list(primerange(k+1+13*i, 100))[:len(S)]
            powers = [1+(j+i)%2 for j in range(len(S))]
            grid(k, S, a, D, primes, powers)
    for k in (3, 4, 5, 6):
        curve_check(k)
    finite_tangents()
    print(dict(counts))

