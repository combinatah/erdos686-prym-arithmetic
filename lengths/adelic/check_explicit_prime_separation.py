"""Integer and fraction controls for Explicit-Prime-Separation.tex.

Python 3.10+, standard library. Run with assertions enabled.
Use --full to include all subproduct tests through k=12 (several minutes).
No test here establishes the analytic prime estimates or exhausts lengths.
"""
from collections import Counter, defaultdict
import sys
from fractions import Fraction as Q
from math import comb, gcd, isqrt, lcm, prod
from itertools import combinations

counts = Counter()


def arctan_box(n):
    x = Q(1, n)
    a = sum((-1)**j*x**(2*j+1)/(2*j+1) for j in range(12))
    return a, a+x**25/25


def margins():
    low5, high5 = arctan_box(5)
    low239, high239 = arctan_box(239)
    pl, ph = 16*low5-4*high239, 16*high5-4*low239
    assert Q('3.14159') < pl < ph < Q('3.14160')
    l2 = sum(2*Q(1, 3)**j/j for j in range(1, 31, 2))
    h2 = l2+Q(3, 3**31)
    assert Q('.69') < l2 < h2 < Q('.694')
    for R, L in [(3, 2304), (4, 4608), (5, 9728), (6, 19968), (7, 40960)]:
        # L >= 2^(R+2) (34+3 log_2 L).
        assert (1 << L) >= ((1 << 34)*L**3)**(1 << (R+2))
        # Y/k^A = 2^(-R-45) * k^(1/2^R) >= 2^148.
        assert L >= (R+45+148)*2**R
        counts['length_thresholds'] += 1

    # Arithmetic constants in the rational parameter proof.
    assert 54+67 < 40960//256 and 10**20 < 2**67
    assert Q('.69')-Q('.694')**3/27 > Q(2, 3)
    assert Q('.694')**3/(5*(1-(Q('.694')/3)**2)) < Q(1, 12)
    assert Q('.694')/3+Q(1, 108)+Q(1, 10**18) < Q(1, 4)
    for K, limit in [(3, Q('1.8')), (64, Q('1.43'))]:
        u = Q('1.388')/K
        # Bound the exponential from the quadratic term onward.
        assert K*(u+u*u/(2*(1-u/3))) < limit
    assert Q(33)/Q('1.43') > 23 and Q(33)/Q('1.8') > 18
    L = 2048
    assert Q('.0244')/(L*l2)**3 < Q(1, 10**11)
    assert 3*(2+Q('.08')*(2+3200))*Q(1, 10**11) < Q(1, 10**8)
    band = Q(50, 23)-Q(50, 27)
    assert Q('.32') < band-Q(1, 10**8) < band+Q(1, 10**8) < Q('.33')
    assert (L+2)/(Q(3, 8)*L-1) < Q('2.8')
    assert (L*10**6)**20 < 2**L and 12**80 < 2**L
    assert (1+L//8)**2*100 < 2**(L//16)
    assert Q('2.8')*Q(54, 46)**2*Q('.01312')+Q(1, 10**6) < Q('.051')
    assert (Q('.07999')-Q('.051'))*Q('.06') > Q('.00144')
    z = Q('.08')*pl
    assert (z-z**3/6)**2 > Q('.06')
    z = pl/10
    assert 1-z*z/2+z**4/24 < Q('.952')
    z = Q('.152')*pl
    assert 1-z*z/6+z**4/120 < Q('.963')
    assert Q('.04')*(1-Q('.963'))-Q(1, 10**8) > Q('.00144')
    assert (Q('.08')+Q(1, 10**8))/258+ph**2*2*Q('.04')**3/3+Q(1, 10**8) < Q('.00074')
    assert 18**2*8*515 < 2048**2
    assert 4096+2048+32 < 2**13
    assert Q('.049')*(Q('.01999')-Q('.00074')) > 5*Q('.00018')
    gain = Q('.049')*(Q('.00144')-Q('.00074'))-5*Q(1, 2**21)
    assert gain/Q('.54')**2 > Q('.000109')
    eps = Q(1, 2**19)
    err = Q('.33')*(2*eps+1/(pl**2*eps*2**40))+2*(1+40*h2)/(pl*2**21)
    assert err < Q('.000011')
    assert (Q('.000109')-2*Q('.000011'))/2 > Q(1, 25000)
    for r in range(2, 32):
        # The exponent-only inequality in the last differencing step.
        assert 5+Q(r+1, 2)+max(Q(r*(r-1), 4), Q(3*(r-2), 2)) <= 6*2**(r-2)+3
        assert sum(2**(j+1) for j in range(r-2)) == 2**(r-1)-2
        counts["derivative_orders"] += 1


def mul(a, b):
    c = defaultdict(Q)
    for i, x in a.items():
        for j, y in b.items():
            c[tuple(v+w for v, w in zip(i, j))] += x*y
    return {i: t for i, t in c.items() if t}


def sub(a, b):
    c = defaultdict(Q, a)
    for i, z in b.items():
        c[i] -= z
    return {i: t for i, t in c.items() if t}


def cos(i, j, k):
    return {(i, j, k): Q(1, 2), (-i, -j, -k): Q(1, 2)}


def fourier():
    # Laurent monomials in exp(i*phi), exp(i*psi), exp(i*pi*u).
    W = {(2*j, 0, 0): Q((-1 if j % 2 else 1)*comb(256, 128+j), 2**256)
         for j in range(-128, 129)}
    w = W[0, 0, 0]
    assert w > Q('.049') and sum(map(abs, W.values())) == 1
    m, n, a = cos(1, 1, 0), cos(1, -1, 0), cos(0, 0, 1)
    expr = mul(W, mul(sub(m, a), sub(n, a)))
    expected = {(0, 0, 0): w/258, (0, 2, 0): w/4, (0, -2, 0): w/4,
                (0, 0, 2): w/4, (0, 0, -2): w/4}
    assert {i: x for i, x in expr.items() if i[0] == 0} == expected
    rem = sub(expr, expected)
    assert sum(map(abs, rem.values())) <= 5
    counts["nonconstant_monomials"] = len(rem)
    for k, m, n in [(3, 4, 1), (123, 9999, 8777), (1024, 10**8, 4096)]:
        s, d = m+n+k-1, m-n
        H = {abs(2*(j*s+t)) for j in range(1, 130) for t in (0, d, -d, k, -k)}
        H.update(abs(2*j*s+e*t) for j in range(129) for x in (m, n)
                 for e in (-1, 1) for t in (2*x-1, 2*x+2*k-1))
        assert min(H) >= 2*n-1 and max(H) <= 260*s
        assert all(abs(i*s+j*d+l*k) in H for i, j, l in rem)
        counts["frequency_checks"] += len(rem)


def primes(H):
    sieve = bytearray([1])*(H+1)
    for p in range(2, H+1):
        if sieve[p]:
            yield p
            for j in range(p*p, H+1, p):
                sieve[j] = 0


def arithmetic():
    N = 2500
    mu = [1]*(N+1)
    phi = list(range(N+1))
    # Instead of logarithms work in the free abelian group on primes.
    # One integer channel is enough for a finite identity test here.
    lam = [0]*(N+1)
    for p in primes(N):
        for j in range(p, N+1, p):
            mu[j] = -mu[j] if j % (p*p) else 0
            phi[j] -= phi[j]//p
        a = p
        while a <= N:
            lam[a] = p
            a *= p
        for k in range((23*p+49)//50, min((27*p-1)//50, 100)+1):
            for n in range(1, p+1):
                b = (2*n+k-1) % (2*p)
                assert (min(b, 2*p-b) < k) == ((-n) % p < k)
                counts["arc_tests"] += 1
    for z in range(2, 65):
        G = sum(Q(mu[d]**2, phi[d]) for d in range(1, z+1))
        assert G >= sum(Q(1, d) for d in range(1, z+1))
        # Scale weights to integers before squaring.
        den = lcm(*phi[1:z+1])
        weights = {d: sum(d*mu[j//d]*mu[j]*(den//phi[j])
                          for j in range(d, z+1, d)) for d in range(1, z+1)}
        assert weights[1] == den*G and max(map(abs, weights.values())) <= weights[1]
        scale = lcm(*range(1, z+1))
        main = sum(a*b*(scale//lcm(i, j)) for i, a in weights.items()
                   for j, b in weights.items())
        assert main == scale*den*den*G
        counts["sieve_weights"] += 1

    def conv(a, b):
        y = [0]*(N+1)
        for j in range(1, N+1):
            if a[j]:
                for i in range(1, N//j+1):
                    y[j*i] += a[j]*b[i]
        return y

    one = [1]*(N+1)
    logs = conv(one, lam)
    for U in [1, 2, 4, 7, 16, 31, 61]:
        short = lambda a: a[:U+1]+[0]*(N-U)
        long = lambda a: [0]*(U+1)+a[U+1:]
        t1 = conv(short(mu), logs)
        t2 = conv(conv(short(mu), one), short(lam))
        t3 = short(lam)
        t4 = conv(conv(long(mu), one), long(lam))
        assert all(a-b+c+d == e for a, b, c, d, e in zip(t1, t2, t3, t4, lam))
        counts["convolution_checks"] += N


def local_pairs():
    for k in (128, 256, 512, 1024):
        band = [p for p in primes(3*k) if 27*p > 50*k >= 23*p]
        for depth in (1, 2):
            D = prod(band)**depth
            T = D*k**3
            M = 2**(3*T.bit_length()+32)
            # Square-root intervals enclose 4**(1/k) times M.
            lo = hi = 4*M
            for _ in range(k.bit_length()-1):
                lo, hi = isqrt(lo*M), isqrt(hi*M)+1
            old, r, p0, a, q0, q = M, lo-M, 1, 1, 0, 1
            while r:
                b, rem = divmod(old, r)
                if q0+b*q > T:
                    break
                old, r, p0, a, q0, q = r, rem, a, p0+b*a, q, q0+b*q
            assert 0 < q <= T and max(abs(M*a-l*q) for l in (lo, hi))*T <= M
            m, n = D*a-k//2+1, D*q-k//2+1
            assert m-n >= k and (m-n) % D == 0
            assert (m+k//2-1) % D == (n+k//2-1) % D == 0
            # Check strict inequality at every symmetric pair.
            for j in range(1, k, 2):
                assert ((2*m+k-1)**2-j*j)*M**2 < ((2*n+k-1)**2-j*j)*lo**2
            counts["local_pairs"] += 1


def endpoint_examples():
    """Force p-adic accuracy on the quotient itself, at odd and even k."""
    for k in range(3, 13 if '--full' in sys.argv else 10):
        extra = [p for p in primes(100*k) if p > 3*k][:2*k]
        assert len(extra) == 2*k
        shifts = {p: 0 for p in primes(3*k)}
        shifts.update({p: j//2 for j, p in enumerate(extra)})
        # Use denominators well above both prospective CRT moduli.
        bits = 20+sum(12*p.bit_length()+k.bit_length() for p in shifts)
        scale = 1 << (3*bits+100)
        lo, hi = scale, 2*scale
        while hi-lo > 1:
            mid = (lo+hi)//2
            if mid**k < 4*scale**k:
                lo = mid
            else:
                hi = mid
        a, b, x0, y0, x, y = lo, scale, 0, 1, 1, 0
        while True:
            t, rem = divmod(a, b)
            a, b = b, rem
            x0, y0, x, y = x, y, x0+t*x, y0+t*y
            if y >= 2**bits and x*y0-y*x0 == -1:
                break
        assert x**k < 4*y**k and x0**k > 4*y0**k
        for depth in (3, 6):
            mr, nr, mod = 0, 0, 1
            for p, h in shifts.items():
                power = 1
                while power*p <= k:
                    power *= p
                P = power*p**depth
                f = P*p**depth
                inv = pow(mod, -1, f)
                mr += mod*((4*P-h-mr)*inv % f)
                nr += mod*((P-h-nr)*inv % f)
                mod *= f
            M, xr, yr = 2*mod, 2*mr+k-1, 2*nr+k-1
            # The determinant is -1.
            u = 3*M+((x0*yr-y0*xr) % M)
            v = -2*M+((y*xr-x*yr) % M)
            X, Y = u*x+v*x0, u*y+v*y0
            m, n = (X-k+1)//2, (Y-k+1)//2
            assert m % mod == mr and n % mod == nr and m >= n+k
            assert M >= 10*k and M*y < Y < 4*M*y
            assert (2*X*Y+M*M)**k < 4*(2*Y*Y)**k
            assert (X*Y+24*M*M)**k > 4*(Y*Y)**k
            assert m**k > 4*n**k and (m+k-1)**k < 4*(n+k-1)**k
            A, B = prod(range(m, m+k)), prod(range(n, n+k))
            R = Q(A, B)
            assert Q(M*M, 2*Y*Y) < 4-R <= Q(512*k*M*M, Y*Y)
            for p in shifts:
                assert (m-n) % p == 0 and R.denominator % p != 0
                assert (4*R.denominator-R.numerator) % p**depth == 0
                counts['quotient_checks'] += 1
            for j in range(k):
                assert gcd(m+j, n+j) % (extra[2*j]*extra[2*j+1]) == 0
            for r in range(1, k//3+1):
                D = r//gcd(r, k)
                left = [prod(z) for z in combinations(range(m, m+k), r)]
                right = [prod(z) for z in combinations(range(n, n+k), r)]
                for A in left:
                    for B in right:
                        g = gcd(A, B)
                        assert D*(A-B) >= 33*g and B*D*r > 18*k*g
                        counts["subproducts"] += 1
            counts["endpoint_pairs"] += 1


def rational_brackets():
    """AM/HM identities and the width bound for nearby integral centres."""
    for k in range(3, 51):
        for Y in (4*k+k%2-1, 10*k*k+k%2-1, 10**8+k%2-1):
            X = Y+2*((Y//k)//2)
            assert Y >= 2*k and 0 < X*X-Y*Y < 6*Y*Y/k
            m, n = (X-k+1)//2, (Y-k+1)//2
            a = [(2*j-k+1)**2 for j in range(k)]
            def W(t):
                return t-k/sum(Q(1, t-v) for v in a)
            def H(v):
                return Q(X*X-v, Y*Y-v)
            lo, hi = H(W(X*X)), H(W(Y*Y))
            assert lo == k/sum(1/H(v) for v in a)
            assert hi == sum(H(v) for v in a)/k
            ratio = Q(prod(range(m, m+k)), prod(range(n, n+k)))
            assert lo**k < ratio**2 < hi**k
            assert 0 < hi-lo < Q(29*k*k, Y**4)
            counts["brackets"] += 1


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with Python assertions enabled.")
    margins()
    fourier()
    arithmetic()
    local_pairs()
    rational_brackets()
    endpoint_examples()
    print(dict(counts))


