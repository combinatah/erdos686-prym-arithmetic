"""Exact arithmetic recovery for prescribed projective congruences.
labels are (modulus, u, v) with pairwise coprime prime powers above k;
a nonzero component must be a unit. (0,0) is taken as vertical Y=0.
"""
from math import gcd, prod
from fractions import Fraction

def upper_root(k, H):
    D = 128 * H**2
    lo, hi = D, 2*D
    target = 4 * D**k
    while hi-lo > 1:
        mid = (lo+hi)//2
        if mid**k < target:
            lo = mid
        else:
            hi = mid
    return Fraction(hi, D)

def convergents(x):
    a,b,c,d = 0,1,1,0
    u,v = x.numerator,x.denominator
    while v:
        z,w = divmod(u,v)
        a,b,c,d = b,a+z*b,d,c+z*d
        yield b,d
        u,v = v,w

def parameters(k, labels):
    D = M = seen = 1
    r = 0
    for q,u,v in labels:
        if q <= k or gcd(seen,q) != 1:
            raise ValueError("bad or noncoprime modulus")
        seen *= q
        if v == 0:
            D *= q
    for q,u,v in labels:
        if v == 0:
            continue
        if gcd(M,q) != 1:
            raise ValueError("noncoprime modulus")
        r += M*((D*u*pow(v,-1,q)-r)*pow(M,-1,q) % q)
        M *= q
    return D,M,r

def rays(k,H,labels,E=1):
    D,M,r = parameters(k,labels)
    Q = D*M
    if Q <= k*E*E:
        raise ValueError("insufficient reliable weight")
    beta = upper_root(k,H)
    for a,b in convergents((D*beta-r)/M):
        if D*b > E*H:
            break
        X,Y = M*a+r*b,D*b
        if not Y < X or not 0 < (beta*Y-X)*Y < Fraction(k*E**2,2):
            continue
        g = gcd(X,Y)
        yield X//g,Y//g

def solve_ray(k,H,x,y):
    # Doubled centered products. The ratio strictly decreases with scale.
    N = k-1
    def P(z):
        return prod(z-N+2*i for i in range(k))
    lo,hi = N//y + 1,H//y
    while lo <= hi:
        g = (lo+hi)//2
        f = P(g*x)-4*P(g*y)
        if f > 0:
            lo = g+1
        elif f < 0:
            hi = g-1
        else:
            m,s = divmod(g*x-N,2)
            n,t = divmod(g*y-N,2)
            if s == t == 0 and m >= n+k and n > 0:
                return m,n
            break

def recover(k,H,labels,E=1):
    for x,y in rays(k,H,labels,E):
        pair = solve_ray(k,H,x,y)
        if pair is None:
            continue
        m,n = pair
        X,Y = 2*m+k-1,2*n+k-1
        bad = prod(q for q,u,v in labels if
                   (Y if v == 0 else v*X-u*Y) % q)
        if bad <= E:
            yield pair

def check():
    tests = noisy = vertical = 0
    for k in (16,17,23,31,40):
        H = 10**42
        beta = upper_root(k,H)
        for X,Y in convergents(beta):
            if Y < k*k or Y > H or X**k >= 4*Y**k:
                continue
            assert (100*X*Y+48*k)**k > 4*(100*Y*Y)**k
            # These are planted rays in the real window, not solutions.
            labels = []
            for p in (43,47,53,59,61,67):
                cell = next(((k-1-2*i,k-1-2*j)
                     for i in range(k) for j in range(k)
                     if (k-1-2*i,k-1-2*j) != (0,0)
                     and ((k-1-2*j)*X-(k-1-2*i)*Y)%p == 0),None)
                if cell is not None:
                    labels.append((p,*cell))
            if len(labels)<4:
                continue
            assert (X,Y) in set(rays(k,H,labels))
            tests += 1
            vertical += any(v==0 for q,u,v in labels)
            # A wrong vertical label and a correct prime-power label.
            q = 71**2
            if Y%71 and Y%73:
                extra = [(q,X%q,Y%q),(73,1,0)]
                assert (X,Y) in set(rays(k,H,labels+extra,73))
                noisy += 1
    # Exhaust the one-sided strip using integer powers, independently
    # of the continued fraction generator. Test all projective slopes.
    exhaustive = 0
    for k,p in ((16,17),(19,23),(24,29)):
        H = 4000
        lists = [set(rays(k,H,[(p,u,1)])) for u in range(p)]
        vert = set(rays(k,H,[(p,1,0)]))
        X = 1
        for Y in range(k*k,H+1):
            while (X+1)**k < 4*Y**k:
                X += 1
            if (100*X*Y+48*k)**k <= 4*(100*Y*Y)**k:
                continue
            g = gcd(X,Y)
            ray = (X//g,Y//g)
            if Y%p:
                assert ray in lists[(X*pow(Y,-1,p))%p]
            else:
                assert ray in vert
                if X%p==0:
                    assert all(ray in choices for choices in lists)
            exhaustive += 1
    print(exhaustive, "strip points checked independently")
    assert tests and noisy and vertical
    assert not list(recover(16,1000,[(43,1,1)]))
    print(tests,"clean rays,",noisy,"corrupted inputs,",vertical,"vertical cases")

if __name__ == "__main__":
    check()
