"""Finite checks for Spectral-Prime-Powers.tex. Python 3.10+, standard library.

The tests check elementary arithmetic, not the external spectral theorem.
The planted examples solve congruences only. None is an integer solution.
"""
from collections import Counter
from fractions import Fraction as F
from functools import lru_cache
from math import comb, factorial, gcd, isqrt, lcm, prod

counts = Counter()


def require(value):
    if not value:
        raise ArithmeticError("check failed")


@lru_cache(None)
def factors(n):
    require(n > 0)
    out = {}
    p = 2
    while p * p <= n:
        while n % p == 0:
            out[p] = out.get(p, 0) + 1
            n //= p
        p += 1
    if n > 1:
        out[n] = 1
    return out


def v(n, p):
    require(n != 0)
    e = 0
    while n % p == 0:
        n //= p
        e += 1
    return e


def primes(a, b):
    return [p for p in range(max(2, a), b + 1) if factors(p) == {p: 1}]


def log_bounds(x, m=22):
    """Exact bounds from the atanh series, with reduction by powers of 2."""
    x = F(x)
    require(x > 0)
    if x < 1:
        lo, hi = log_bounds(1 / x, m)
        return -hi, -lo
    if x > 2:
        a, b = log_bounds(2, m)
        c, d = log_bounds(x / 2, m)
        return a + c, b + d
    t = (x - 1) / (x + 1)
    s = 2 * sum(t**j / j for j in range(1, 2 * m, 2))
    return s, s + 2 * t**(2*m+1) / ((2*m+1)*(1-t*t))


def constant_checks():
    # The analytic inequalities use pi > 3.14 and e > 2.7.
    lower_e = sum(F(1, factorial(j)) for j in range(7))
    require(lower_e > F(27, 10))
    gamma_lo = sum(F(1, i) for i in range(1, 101)) - log_bounds(101)[1]
    require(gamma_lo + log_bounds(F(628, 100))[0] > F(12, 5))
    require(F(12, 5)*(1-1/lower_e) > log_bounds(2)[1] + 2/lower_e)
    # Machin formula and atan(2) = pi/2 - atan(1/2).
    def atan_bounds(d):
        t = F(1, d)
        s = sum((-1)**j*t**(2*j+1)/(2*j+1) for j in range(26))
        return s, s+t**53/53
    a, b = atan_bounds(5)
    c, d = atan_bounds(239)
    pi_lo, pi_hi = 16*a-4*d, 16*b-4*c
    require(pi_lo > F(314, 100))
    a, b = log_bounds(F(5, 4))
    c, d = atan_bounds(2)
    c_lo, c_hi = a/2-1+pi_lo/4-d/2, b/2-1+pi_hi/4-c/2
    # Bound the logarithm of (4 exp(c_*) zeta(2) / 3)^2.
    lo = 2*(log_bounds(2*pi_lo**2/9)[0]+c_lo)
    hi = 2*(log_bounds(2*pi_hi**2/9)[1]+c_hi)
    require(log_bounds(F(246220, 100000))[1] < lo <= hi
            < log_bounds(F(246221, 100000))[0])
    for e in range(2, 130):
        for r in range(2, e + 1):
            # The coefficient of xi^j has the required bracket exponent.
            require(all(e-j >= e-r+1 for j in range(r)))
            require(e <= r*(e-r+1))
            counts["layer exponent cases"] += 1
    # Integrate (a*z + b)/z^2 by exact interval enclosures on each piece.
    for m in (F(1), F(4, 3), F(7, 2), F(21), F(134, 3)):
        lo = hi = F(0)
        for l, u, a, b in ((1,m,1,0), (m,3*m,0,m), (3*m,4*m,-1,4*m)):
            x, y = log_bounds(u / l)
            lo += min(a*x, a*y) + b*(F(1,l)-F(1,u))
            hi += max(a*x, a*y) + b*(F(1,l)-F(1,u))
        expected_lo = log_bounds(m)[0] + 1 - log_bounds(F(4, 3))[1]
        expected_hi = log_bounds(m)[1] + 1 - log_bounds(F(4, 3))[0]
        require(max(lo, expected_lo) <= min(hi, expected_hi))
        require(hi - lo < F(1, 10**14))
        counts["two-layer integrals"] += 1


def full(x, r):
    return all(e >= r for e in factors(x).values())


def check_progression(h, start, b):
    U = range(start, start+b*h, b)
    N = U[-1]
    E = {}
    for x in U:
        for p, e in factors(x).items():
            E[p] = max(e, E.get(p, 0))
    M = prod(p**e for p, e in E.items())
    require(M == lcm(*U))
    if h >= 3:
        require((2*N-(h-1)*b)**2+(h*b)**2 <= 4*N*N)
        require(4*(2*N-h*b)**2+(h*b)**2 <= 16*N*N)
        require((h-1)**2+h*h <= 2*h*h)
    if b == 1:
        Q = comb(N,h)
        require(M % Q == 0)
        require(all((Q % p**e == 0) for p,e in E.items() if p > h))
        counts["binomial divisors"] += 1
    # Stronger integral inequalities imply the stated numerical bounds
    # on these examples by replacing e by 8/3 and rounding down.
    heavy = prod(p**e for p, e in E.items() if e >= 2)
    require(heavy <= (N*N)**(isqrt(64*h)//3))
    for r in range(2, 7):
        excess = prod(p**max(e-r+1,0) for p,e in E.items())
        t = 1
        while (3*(t+1))**r <= 8**r*h:
            t += 1
        require(excess <= (2*N*N*2**r)**(t-1))
        if r == 2:
            require(excess*prod(E) == M)
        counts["progression and threshold cases"] += 1
        if 2*start < N:
            continue
        high = 1
        low = Counter()
        hits = [u for u in U if full(u,r)]
        for u in hits:
            for p,e in factors(u).items():
                if p**e > h:
                    require(E[p] == e)
                    require(sum(y % (p**e)==0 for y in U) == 1)
                    high *= p**e
                else:
                    low[p,e] += 1
        require(high <= excess**r)
        require(prod(hits) == high*prod(p**(e*k) for (p,e),k in low.items()))
        for (p,e), k in low.items():
            d = p**e
            V = [x//d for x in U if x % d == 0]
            require(len(V) <= (h+d-1)//d < h)
            require(2*V[0] >= V[-1] and gcd(V[0],b) == 1)
            require(all(y-x == b for x,y in zip(V,V[1:])))
            require(k <= sum(full(x,r) for x in V))
            counts["nonempty induction branches"] += 1


def check_directions():
    for k in (16, 32, 48, 64, 80, 96, 128):
        B = k//16
        directions = [(a,c) for a in range(-B,B+1) for c in range(-B,B+1)
                      if a > 0 or (a == 0 and c > 0)]
        require(len(directions) == 2*B*(B+1))
        n0 = k*k//2-k+1
        for n in (n0, n0+1, 2*n0+149, k**8):
            for delta in (k, 2*(n+k-1)//k):
                for a,c in directions:
                    vals = [a*(n+delta+i)+c*(n+j)
                            for i in (0,k-1) for j in (0,k-1)]
                    require(min(vals)>0 or max(vals)<0)
                    require(max(vals)-min(vals)+1 <= 2*B*k+1)
                    require(max(map(abs,vals)) <= 4*B*(n+k))
                    counts["box and sign cases"] += 1
        A = [(-1)**i*factorial(i)*factorial(k-1-i) for i in range(k)]
        for p in primes(k+1, 4*k+31)[:8]:
            for e in range(1,4):
                q = p**e
                for i in range(0, k, max(k//12, 1)):
                    for j in {i, k-1-i, (13*i+3)%k, (i+p)%k}:
                        unit = (4*A[j]*pow(A[i],-1,q))%q + q
                        m, n = q*unit-i, q-j
                        require(m >= n+k and n > 0)
                        require(v(m+i,p) == v(n+j,p) == e)
                        residual = prod(range(m, m+k))-4*prod(range(n,n+k))
                        require(residual != 0 and residual % (q*q) == 0)
                        counts["planted local pairs"] += 1
                        for a,c in directions:
                            T = a*(m+i)+c*(n+j)
                            hit = (4*a*A[j]+c*A[i])%p == 0
                            require(T != 0 and (v(T,p) >= e+1) == hit)
                            require((v(T,p)>=2) == (e>=2 or hit))
                            counts["tangent hits" if hit else "tangent misses"] += 1


def check_squarefree():
    for h in (4,8,12,16,24,32,48,64):
        # Assign one separate prime square to each position passing p <= H.
        small = primes(2,h)
        J = [j for j in range(h) if all((1-j)%(p*p) for p in small)]
        big = primes(h+1, 20*h+100)[:len(J)]
        require(len(big) == len(J))
        N, M = 1, prod(p*p for p in small)
        for j,p in zip(J,big):
            N += M*(((j-N)*pow(M,-1,p*p))%(p*p))
            M *= p*p
        N += M
        require(all((N-j) % (p*p) == 0 for j,p in zip(J,big)))
        require(all(any((N-j)%(p*p) == 0 for p in small+big) for j in range(h)))
        require(prod(big)**2 <= (N*N)**(isqrt(64*h)//3))
        counts["CRT squarefree obstructions"] += len(J)
    for p in primes(2,47):
        for diff in range(1,98):
            require(len({0, diff%(p*p)}) == 2-int(diff%(p*p)==0))
            counts["paired local densities"] += 1


def upper_root(x):
    """Upper square root with denominator 10^8, using integer arithmetic."""
    scale = 10**8
    require(x >= 0)
    a, b = x.numerator * scale**2, x.denominator
    k = isqrt(a // b)
    k += int(k*k*b < a)
    require(k*k*b >= a and (k == 0 or (k-1)**2*b < a))
    return F(k, scale)


def plane_checks():
    """Bound each geometric integral with both parameters by rational sums."""
    lo, hi = F(1839286,10**6), F(1839287,10**6)
    poly = lambda x: x**3-x**2-x-1
    require(poly(lo) < 0 < poly(hi))
    require(64*F(3142,1000)*(hi-1)**2 < 27*(lo**4-1)*F(709,1000)**2)
    require(F(1418,1000) > F(3142,1000)*F(45,100))
    r2 = upper_root(F(2))
    require(4*(1+r2)*9/100 < F(9,10))
    require(4*(1+r2)*(r2/F(45,100)-1)/100 < F(1,4))
    # Enumerate representatives modulo simultaneous sign, without using
    # symmetries in the quadrants.
    directions = []
    for a in range(10):
        for c in range(-9,10):
            d = a*a+c*c
            if d >= 100 or gcd(a,c) != 1 or (a == 0 and c <= 0):
                continue
            width = upper_root(F((a+abs(c))**2,d))
            directions.append((d, width))
    require(len(directions) == len(set(
        (a,c) for a in range(-10,11) for c in range(-10,11)
        if gcd(a,c)==1 and a*a+c*c<100))//2)
    etas = (F(0),F(9,20))
    sums = [F(0),F(0)]
    maxima = [F(0),F(0)]
    where = [None,None]
    for i in range(50,500):
        a = F(i,50)
        b = F(i+1,50)
        pieces = [F(0), F(0)]
        for d, width in directions:
            if d >= b*b:
                continue
            root = upper_root((b*b-d)/d)
            for j,eta in enumerate(etas):
                pieces[j] += root*max(0,width-eta*a)
        for j in range(2):
            sums[j] += F(2,50)*pieces[j]/(a*a)
            cap = sums[j]/(a*a)
            if cap > maxima[j]:
                maxima[j] = cap
                where[j] = i
        counts["geometric bins"] += 1
    require(maxima[0] < F(700,1000))
    require(maxima[1] < F(243,1000))
    for j in range(2):
        ceiling = -((-10**8*maxima[j])//1)
        print(f"Strip parameter {etas[j]}, maximum at bin {where[j]}, "
              f"upper bound {ceiling}/100000000")
    for b in range(1,6):
        for d in range(b,11):
            for u in range(10):
                for v0 in range(10):
                    v2 = min(v0,F((u+v0)*(d-b),d))
                    v1 = v0-v2
                    for z in (F(1,10),F(2,3),F(1),F(7,5),F(4),F(13)):
                        loss = max(0,u*z-b,(u+v0)*z-d)
                        split = max(0,(u+v1)*z-b)+max(0,v2*z-(d-b))
                        require(loss == split)
                        counts["flag loss splittings"] += 1


def replay_strip_bound():
    """Replay the same reduction on a finer mesh with orbit counts."""
    mesh = 73

    def upper(a, b):
        return F(1+isqrt(a*10**24//b), 10**12)

    x = y = xx = yy = F(0)
    for i in range(mesh, 10*mesh):
        sx = sy = F(0)
        for h in range(1, i//mesh+1):
            for l in range(h+1):
                if gcd(h,l) != 1:
                    continue
                d = h*h+l*l
                a = (i+1)**2-d*mesh**2
                if a < 0:
                    continue
                multiplicity = 2 if l == 0 or h == l else 4
                z = multiplicity*upper(a,d*mesh*mesh)*F(2*mesh,i*i)
                w = upper((h+l)**2,d)
                sx += w*z
                sy += max(0, w-F(9*i,20*mesh))*z
        x += sx
        y += sy
        xx = max(xx,x*mesh*mesh/(i*i))
        yy = max(yy,y*mesh*mesh/(i*i))
        counts["replay bins"] += 1
    require(xx < F(7,10) and yy < F(243,1000))


if __name__ == "__main__":
    constant_checks()
    plane_checks()
    replay_strip_bound()
    for h in range(1,42):
        for b in range(1,14):
            for start in list(range(1,60))+[64,81,108,125,128,216,256,432,625,729,1000]:
                if gcd(start,b) == 1:
                    check_progression(h,start,b)
    check_directions()
    check_squarefree()
    for name in sorted(counts):
        print(f"{name}: {counts[name]:,}")
    print("PASS. These finite checks do not test the external spectral theorem.")
