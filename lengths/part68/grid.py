"""Exact integral spanning certificates in the Newton basis of Part LI."""
from itertools import combinations, product
from math import gcd, comb, lcm
from random import Random
from functools import lru_cache


def basis(k, d):
    return [(a, s-a) for s in range(d+1) for a in range(min(s,k-1)+1)]


@lru_cache(None)
def contact_rows(k,d,i,j):
    D = lcm(*range(1,k+1))

    def at(i,r):
        # binom(-X,r) and D times its derivative at X=-i
        return comb(i,r), sum((-1)**s*(D//s)*comb(i,r-s)
                              for s in range(1,r+1))

    x = [at(i,r) for r in range(k)]
    y = [at(j,r) for r in range(k+1)]
    ex = 4*(-1)**abs(i-j)*comb(k-1,i-1)
    ey = comb(k-1,j-1)
    A,B = [],[]
    for a,b in basis(k,d):
        v,r = divmod(b,k)
        assert v in (0,1)
        c,u = x[a]
        t,h = y[r]
        if v:
            t,h = t*y[k][0],h*y[k][0]+t*y[k][1]
        A.append(c*t)
        B.append(ex*u*t + ey*c*h)
    return A,B


def primitive(v):
    g = gcd(*v)
    if g <= 1:
        return v
    return [a//g for a in v]


def kernel(k,d,cells,verify=True):
    rows = [row for i,j in cells for row in contact_rows(k,d,i,j)]
    R = [primitive(row) for row in rows]
    N = len(basis(k,d))
    free = set(range(N))
    piv = []
    for r in range(len(R)):
        i = min(range(r,len(R)),key=lambda a:sum(bool(R[a][j]) for j in free))
        R[r],R[i] = R[i],R[r]
        u = R[r]
        p = min((j for j in sorted(free) if u[j]), key=lambda j:abs(u[j]), default=None)
        if p is None:
            raise ValueError("Dependent contact rows")
        free.remove(p)
        piv.append(p)
        for i, v in enumerate(R):
            if r == i or v[p] == 0:
                continue
            f,g = u[p],v[p]
            h = gcd(f,g)
            R[i] = primitive([(f//h)*a-(g//h)*b for a,b in zip(v,u)])
    V = []
    for j in sorted(free):
        t = lcm(*(abs(v[p])//gcd(v[p],v[j]) for v,p in zip(R,piv)))
        w = [0]*N
        w[j] = t
        for v,p in zip(R,piv):
            w[p] = -(v[j]*t)//v[p]
        if verify:
            assert all(sum(x*y for x,y in zip(a,w))==0 for a in rows)
            assert all(w[ell]==(t if ell==j else 0) for ell in free)
        V.append(w)
    assert len(V) == N-2*len(cells)
    return V


def measure(k,cells,d=None):
    V = kernel(k,7*k//4 if d is None else d,cells)
    return max(abs(b).bit_length() for w in V for b in w)


def small():
    for k in range(2,5):
        G = list(product(range(1,k+1),repeat=2))
        n,maxbits = 0,0
        for q in range(k*k//3+1):
            for cells in combinations(G,q):
                maxbits = max(maxbits,measure(k,cells))
                n += 1
        print("all supports k, count, max bits",k,n,maxbits,flush=True)


def samples():
    rng = Random(68668)
    for k in range(5,12):
        G = list(product(range(1,k+1),repeat=2))
        sets = [G[:k*k//3],[(i,j) for i,j in G if (j-i)%3==0][:k*k//3]]
        sets += [rng.sample(G,q) for q in (k,k*k//8,k*k//4,k*k//3)]
        print("sample supports k, (size, certificate bits)",k,
              [(len(s),measure(k,s)) for s in sets],flush=True)


if __name__ == '__main__':
    assert __debug__, 'Do not use Python -O'
    small()
    samples()
