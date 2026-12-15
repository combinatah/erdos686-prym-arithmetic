"""Part LXVII finite tests. Python 3.9+, using Part LXVI's determinant helper."""
from collections import Counter
from fractions import Fraction as Q
from importlib.util import module_from_spec, spec_from_file_location
from math import comb, factorial, gcd, lcm, prod
from pathlib import Path
from random import Random

spec = spec_from_file_location("grid66", Path(__file__).resolve().parents[1]/"part66"/"check.py")
base = module_from_spec(spec)
spec.loader.exec_module(base)
rng = Random(68667)


def mul(f, g):
    a = [0]*(len(f)+len(g)-1)
    for i, s in enumerate(f):
        for j, t in enumerate(g):
            a[i+j] += s*t
    return a


def translate(coeffs, y):
    return [sum(coeffs[i]*comb(i, j)*y**(i-j) for i in range(j, len(coeffs)))
            for j in range(len(coeffs))]


def order(coeffs, y):
    return next(i for i, a in enumerate(translate(coeffs, y)) if a)


def binom_tests():
    count = 0
    for a in range(26):
        M = lcm(*range(1, a+1))
        f = [Q(1)]
        for i in range(a):
            f = mul(f, [Q(-i, i+1), Q(1, i+1)])
        for x in range(-18, 13):
            t = translate(f, x)
            for r, c in enumerate(t):
                assert (c*M**r).denominator == 1
                count += 1
    return count


def poly_xy(lines):
    H = {(0,0):1}
    for a,b,c in lines:
        prodxy = Counter()
        for (i,j),v in H.items():
            prodxy[i+1,j] += a*v
            prodxy[i,j+1] += b*v
            prodxy[i,j] += c*v
        H = {u:w for u,w in prodxy.items() if w}
    return H


def fiber(H, y):
    out = [0]*(max(i for i,j in H)+1)
    for (i,j),v in H.items():
        out[i] += v*y**j
    return out


def scaled(H, k):
    d = max(i+j for i,j in H)
    return {z: Q(c*k**sum(z), k**d) for z,c in H.items()}


def result_tests():
    # Several common x on one fibre, repeated factors, vertical and
    # horizontal lines, and individual specializations equal to zero.
    count = 0
    for y in (0, -2, 10**8+31):
        for r in range(1, 4):
            for s in range(1, 4):
                for mode in range(4):
                    A = [(1,0,-1)]*r+[(1,0,-3)]
                    B = [(1,1,-1-y)]*s+[(2,1,-6-y)]
                    if mode == 1:
                        A += [(0,1,-y)]
                    if mode == 2:
                        B = [(0,1,-y)]*s
                    if mode == 3:
                        B += [(0,1,-y)]
                    H,G = poly_xy(A),poly_xy(B)
                    a,b = len(A),len(B)
                    p,q = len(fiber(H,0))-1,len(fiber(G,0))-1
                    def res(t):
                        return base.resultant(fiber(H,t),fiber(G,t))
                    R = base.interpolate([res(t) for t in range(a*b+1)])
                    assert sum(v*(-7)**i for i,v in enumerate(R)) == res(-7)
                    orders = []
                    for x in (1,3):
                        def mult(L):
                            return sum(i*x+j*y+k == 0 for i,j,k in L)
                        orders.append(mult(A)*mult(B))
                    assert order(R,y) >= sum(orders)
                    k = 5
                    F1,F2 = scaled(H,k),scaled(G,k)
                    # Norm bound after taking the Mahler contribution of roots.
                    norm = lambda u: sum(map(abs,u.values()))
                    left = max(k,abs(y))**sum(orders)
                    middle = sum(abs(c)*k**j for j,c in enumerate(R))
                    right = k**(a*q+b*p-p*q)*norm(F1)**q*norm(F2)**p
                    assert left <= middle <= right <= k**(a*b)*norm(F1)**b*norm(F2)**a
                    count += 1
    return count


def conv(M, v, T):
    x, y = v
    out = Counter()
    for (i,j),a in M.items():
        for u in range(T):
            out[i+u*x,j+u*y] += Q(a,T)
    return out


def averages():
    for _ in range(120):
        T = rng.randint(1,9)
        S = rng.randint(1,T)
        v = rng.choice([(1,0),(0,1),(1,2),(-2,1),(0,3),(1,-1)])
        M = Counter((rng.randint(-8,-1),rng.randint(-8,-1)) for _ in range(20))
        A = conv(M,v,T)
        B = conv(A,v,S)
        assert sum(abs(B[z]-A[z]) for z in A.keys()|B.keys()) <= Q(2*S,T)*sum(M.values())
        h = {z:rng.randint(0,6) for z in B}
        def shift(z,a):
            return (z[0]+v[0]*a,z[1]+v[1]*a)
        def avg(z):
            return Q(sum(h[shift(z,i)] for i in range(S)),S)
        assert sum(B[z]*h[z] for z in B) == sum(A[z]*avg(z) for z in A)
        assert sum(avg(z)**2 for z in A) == Q(sum(
            h[shift(z,i)]*h[shift(z,j)] for z in A
            for i in range(S) for j in range(S)), S*S)
        u = Counter({j:rng.randint(0,20) for j in range(-S,T+2*S+1)})
        J = range(-S,T+S+1)
        N = [Q(sum(u[t+a] for a in range(S)),S) for t in J]
        assert sum(N) >= sum(u[t] for t in range(T+S-1))
        assert 4*T*sum(x*x for x in N) >= sum(N)**2


def model():
    # Compare two slopes under one chosen whole-line test.
    for h in (5,6,7,8,9):
        k = 4**h
        D = {2*u+b for u in Random(68666).sample(range(k//2), k//32) for b in (0,1)}
        assert len(D) == k//16
        for a in (34, 2**h+2):
            # For p supported at j-a*i in D, count j-34*i in D.
            g = gcd(k, a-34)
            counts = Counter(t % g for t in D)
            hits = g*sum(n*n for n in counts.values())
            share = Q(hits,k*len(D))
            if a == 34:
                assert share == 1
            if k == 1024:
                assert a == 34
            if k == 4096:
                assert abs(share-(1 if a == 34 else Q(1,16))) < Q(1,40)
            if k <= 4096:
                assert hits == sum(((a-34)*i+z) % k in D
                                   for i in range(k) for z in D)
            if k >= 4096:
                print("k, slope, mass share in the fixed selection:", k, a, share)


if __name__ == "__main__":
    assert __debug__, "Run without -O"
    print("Divided binomial derivative denominators:", binom_tests())
    print("Scaled resultants and local multiplicities:", result_tests())
    averages()
    print("Convolution, pair sums and large-point charges: 120 cases")
    model()
    print("Finite controls only. No block-equation solution is inferred.")
