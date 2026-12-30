"""Length nine. Integer and finite-field rank tests plus rational margins.
Run with Python 3.10+ and NumPy. No floating-point calculations.
"""
from fractions import Fraction as Q
from math import gcd, isqrt
import sys
import numpy as np

if not __debug__:
    raise SystemExit("run with assertions enabled")

L = 2**24
C = (1, -30, 273, -820, 576)
# (right endpoint in hundredths, d, e, staircase, expected row defect)
TENSORS = [
    (148, 8, 4, (7,6,5,3,2,1), 12),
    (173, 9, 4, (8,7,5,4,2,1), 9),
    (196, 8, 4, (8,6,5,3,1), 6),
    (230, 13, 3, (10,8,6,4,2), 0),
    (264, 14, 3, (11,9,6,4,2), 0),
    (292, 11, 3, (10,7,5,2), 0),
    (330, 12, 3, (11,8,5,2), 0),
    (364, 11, 3, (11,8,4,1), 0),
    (392, 10, 3, (11,7,4), 0),
    (446, 15, 2, (12,8,4), 0),
    (496, 16, 2, (13,9,4), 0),
    (546, 15, 2, (13,8,3), 0),
    (596, 16, 2, (14,9,3), 0),
    (646, 15, 2, (14,8,2), 0),
    (696, 16, 2, (15,9,2), 0),
    (746, 15, 2, (15,8,1), 0),
    (796, 16, 2, (16,9,1), 0),
    (846, 15, 2, (16,8), 0),
    (896, 16, 2, (17,9), 0),
    (1046, 17, 2, (19,9), 0),
    (1246, 19, 2, (22,10), 0),
    (1646, 23, 2, (28,12), 0),
    (2446, 31, 2, (40,16), 0),
    (4046, 47, 2, (64,24), 0),
    (6240, 69, 2, (97,35), 0),
]
# (right endpoint in hundredths, d). In these tests u=d-3.
LINEAR = [(6450,65), (6900,69), (7340,73), (7780,77), (8210,81),
          (8650,85), (9100,89), (9960,97), (11050,107),
          (11950,115), (13050,125), (14200,136)]


def basis(d):
    return [(a,b) for a in range(min(8,d)+1) for b in range(d-a,-1,-2)]


def rational_contact_rank(d, e, u):
    """Rank over Q before evaluation, using scaled coefficients H(18z).
    Ring elements are lists of nine integers in Z[alpha], alpha^9=4.
    """
    N = max(max(u), len(u))
    zero = [0]*9

    def add(x, y):
        return [a+b for a,b in zip(x,y)]

    def mul(x, y):
        r = zero.copy()
        for i,a in enumerate(x):
            for j,b in enumerate(y):
                r[(i+j)%9] += a*b*(4 if i+j >= 9 else 1)
        return r

    def scale(c, x):
        return [c*a for a in x]

    alpha = [0,1]+[0]*7
    one = [1]+[0]*8
    H = [alpha] + [zero]*(N-1)

    def powers():
        v = [[one]+[zero]*(N-1)]
        for _ in range(9):
            t = [zero]*N
            for h in range(N):
                for i in range(h+1):
                    t[h] = add(t[h], mul(v[-1][i], H[h-i]))
            v.append(t)
        return v

    def residual(v, h):
        t = zero
        for j,c in enumerate(C):
            if j <= h:
                a = v[9-2*j][h-j]
                if h == j:
                    a = add(a, scale(-4, one))
                t = add(t, scale(c*18**(2*j), a))
        return t

    for h in range(1, N):
        a = mul(alpha, residual(powers(), h))
        assert all(t % 36 == 0 for t in a)
        H[h] = [-t//36 for t in a]
    v = powers()
    assert all(residual(v, h) == zero for h in range(N))

    def jet(deg, i):
        out = []
        for a,b in basis(deg):
            h = (deg-a-b)//2
            out.append(scale(18**(2*h), v[a][i-h]) if i >= h else zero)
        return out

    # Sparse, fraction-free row reduction. Every operation preserves Q-span.
    pivots = {}
    for j,n in enumerate(u):
        for i in range(n):
            entries = [mul(x,y) for y in jet(e,j) for x in jet(d,i)]
            for row in zip(*entries):
                r = {k:x for k,x in enumerate(row) if x}
                while r:
                    g = gcd(*r.values())
                    r = {k:x//g for k,x in r.items()}
                    k = min(r)
                    if k not in pivots:
                        pivots[k] = r
                        break
                    b = pivots[k]
                    r = {h:b[k]*r.get(h,0)-r[k]*b.get(h,0) for h in r.keys() | b.keys()}
                    r = {h:x for h,x in r.items() if x}
    return len(pivots)


def powers_mod(p, roots, N):
    """All H_alpha(z)^a modulo p as polynomials in z^2, truncated at N."""
    def branch(x):
        v = np.zeros(N,dtype=np.int64)
        v[0] = x

        def equation():
            seq = [np.array([1]+[0]*(N-1),dtype=np.int64)]
            for i in range(9):
                seq.append(np.convolve(seq[-1],v)[:N] % p)
            t = seq[9].copy()
            for j,c in enumerate(C[1:],1):
                t[j:] += c*seq[9-2*j][:-j]
            for j,c in enumerate(C):
                t[j] -= 4*c
            return np.array(seq), t % p

        for i in range(1,N):
            v[i] = -int(equation()[1][i])*pow(9*x**8,-1,p) % p
        seq,t = equation()
        assert not t.any()
        return seq
    return np.array([branch(x) for x in roots])


def matrix(p, roots, powers, d, e, u):
    def jets(deg, N):
        T = np.zeros((N,9,len(basis(deg))),dtype=np.int64)
        for j,(a,b) in enumerate(basis(deg)):
            h = (deg-a-b)//2
            if h < N:
                T[h:,:,j] = powers[:,a,:N-h].T
        return T

    J = jets(d,max(u))
    width = len(basis(d))
    if e:
        K = jets(e,len(u))
        m = len(basis(e))
        rows = [(J[:n,:,None,:]*K[j,:,:,None]).reshape(-1,width*m)
                for j,n in enumerate(u)]
    else:
        m = 2
        rows = [np.hstack([J.reshape(-1,width),
                           (J*np.array(roots)[None,:,None]).reshape(-1,width)])]
    # Evaluate only the first argument at (1,2).
    E = np.kron(np.eye(m,dtype=np.int64),np.array([pow(2,b,p) for a,b in basis(d)]))
    return np.vstack(rows+[E]) % p, m


def ranks(A,p,m):
    n = len(A)
    assert n < 2048 and p < 4000 and A.dtype == np.int64
    # Each pending entry has absolute value <= p+n*p^2. Reduce on use.
    r = 0
    for i in range(n):
        if i == n-m:
            before = r
        v = A[i] % p
        candidates = np.flatnonzero(v)
        if not len(candidates):
            continue
        j = int(candidates[0])
        pivot = v[j:]*pow(int(v[j]),-1,p) % p
        A[i+1:,j:] -= (A[i+1:,j] % p)[:,None]*pivot
        r += 1
    return before, r-before


def check(p):
    assert 5 < p < 4000 and all(p%j for j in range(2,isqrt(p)+1))
    roots = [x for x in range(p) if pow(x,9,p)==4]
    assert len(roots)==9
    H = powers_mod(p,roots,144)
    cases = TENSORS + [(h,d,0,(d-3,),0) for h,d in LINEAR]
    left = Q(119,100)
    print("prime",p,"roots",*roots)
    print("left right d e u rows rank gain J margin resultantBits")
    for endpoint,d,e,u,defect in cases:
        right = Q(endpoint,100)
        assert left < right and d <= 136 and e <= 4
        assert len(u) <= 6 and 1 <= min(u) <= max(u) <= 133
        A,m = matrix(p,roots,H,d,e,u)
        b = 9*sum(u)
        assert A.shape == (b+m,len(basis(d))*m)
        if defect:
            assert rational_contact_rank(d,e,u) == b-defect
        r,g = ranks(A,p,m)
        assert r == b-defect and g == m, (d,e,u,r,b,g,m)
        J = 9*sum(18*(i+j)+12 for j,n in enumerate(u) for i in range(n))
        J += m*d + 12*(b+m) + 12
        if e:
            margin = min(2*n+(2*j-e)*w-d for j,n in enumerate(u+(0,))
                         for w in (left,right))
        else:
            margin = min(2*u[0]-d-Q(91,100)*right,Q(109,100)*left-d)
        cost = 9*J+14*m*d
        assert cost < L and J+5000 < margin*L, (d,cost,J,margin)
        print(left,right,d,e,','.join(map(str,u)),b,r,g,J,margin,cost,flush=True)
        left = right
    assert left == 142
    print("PASS",len(TENSORS),"tensor and",len(LINEAR),"linear intervals")


if __name__ == "__main__":
    check(int(sys.argv[1]) if len(sys.argv) > 1 else 397)
