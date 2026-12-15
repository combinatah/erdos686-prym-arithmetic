"""Reduction over Q and product spans on synthetic schemes over a prime field.
No external packages, Python 3.9+. The modular tests are finite controls only.
"""
from collections import defaultdict
from fractions import Fraction as Q
from functools import lru_cache
from itertools import product
from math import comb, lcm, factorial
from random import Random
from grid import basis

MOD = 1000003
rng = Random(686681)


def choose(x,r):
    return comb(x,r) if x >= 0 else (-1)**r*comb(r-x-1,r)


def add(A,B,factor=1):
    C = dict(A)
    for a,v in B.items():
        C[a] = C.get(a,0)+v*factor
    return {u:v for u,v in C.items() if v}


@lru_cache(None)
def newton(xindex,yindex):
    # Product of two binomials in one variable.
    return {s:comb(s,xindex)*comb(xindex,xindex+yindex-s)
            for s in range(max(xindex,yindex),xindex+yindex+1)}


@lru_cache(None)
def reduce_bin(k,a,b):
    # Reduction of binom(x,a) binom(y,b) in x=-X, y=-Y.
    assert a+b < 2*k
    if a < k and b < k:
        return {(a,b): Q(1)}
    if b >= k:
        return {(a,k+t): Q(choose(-k,b-k-t),comb(b,k)) for t in range(b-k+1)}
    C = {}
    for i in [a,a-1]:
        if i < k:
            for t in range(i+1):
                C = add(C,{(t,b):choose(-1,i-t)})
            continue
        for t in range(i-k+1):
            u = Q(4*choose(-1-k,i-k-t),comb(i,k))
            for j in range(k+1):
                for h,c in newton(j,b).items():
                    C = add(C,reduce_bin(k,t,h),u*choose(-1,k-j)*c)
    return C


@lru_cache(None)
def mono(r):
    A = {0:Q(1)}
    for i in range(r):
        A = add({j+1:v/(i+1) for j,v in A.items()},
                {j:-i*v/(i+1) for j,v in A.items()})
    return A


def expand(a,b):
    return {(i,j):u*v for i,u in mono(a).items() for j,v in mono(b).items()}


def expand_basis(k,a,b):
    if b < k:
        return expand(a,b)
    C = {}
    for j,c in newton(k,b-k).items():
        C = add(C,expand(a,j),c)
    return C


def remainder(k,P):
    # Divide in ordinary powers of x by the monic relation.
    A = {0:1}
    for i in range(1,k+1):
        A = add({t+1:v for t,v in A.items()},A,-i)
    rel = add({(i,0):v for i,v in A.items()},{(0,i):-4*v for i,v in A.items()})
    while P and max(P)[0] >= k:
        i,j = max(P)
        P = add(P,{(a+i-k,b+j):v for (a,b),v in rel.items()},-P[i,j])
    return P


def reduction_tests():
    count = 0
    for k in range(2,10):
        M = lcm(*range(1,2*k+1))**2
        for a,b in basis(2*k,7*k//4):
            P = expand(a,b)
            for (u,v),w in reduce_bin(k,a,b).items():
                assert u<k and u+v<=a+b and M%Q(w).denominator==0
                P = add(P,expand_basis(k,u,v),-w)
            assert not remainder(k,P)
            count += 1
    return count


def mod(q):
    v = Q(q)
    return (v.numerator*pow(v.denominator,-1,MOD))%MOD


def multiply(k,deg,v,ix,iy):
    # Multiply by one of 1, x, y using exact reduced binomials.
    C = defaultdict(int)
    for (a,b),w in zip(basis(k,deg),v):
        if not w:
            continue
        for r,f in newton(a,ix).items():
            for s,g in newton(b%k,iy).items():
                for t,h in newton(s,(b//k)*k).items():
                    for z,u in reduce_bin(k,r,t).items():
                        C[z] += w*f*g*h*mod(u)
    return [C[z]%MOD for z in basis(k,deg+1)]


def rref(A):
    A = [v.copy() for v in A]
    piv = []
    for j in range(len(A[0])):
        t = len(piv)
        r = next((i for i in range(t,len(A)) if A[i][j]),None)
        if r is None:
            continue
        A[r],A[t] = A[t],A[r]
        inv = pow(A[t][j],-1,MOD)
        A[t] = [a*inv%MOD for a in A[t]]
        for i,v in enumerate(A):
            if i!=t and v[j]:
                A[i] = [(a-v[j]*b)%MOD for a,b in zip(v,A[t])]
        piv.append(j)
    return A[:len(piv)],piv


def null(A):
    rows,piv = rref(A)
    out = []
    for j in sorted(set(range(len(A[0])))-set(piv)):
        v = [0]*len(A[0])
        v[j] = 1
        for r,i in zip(rows,piv):
            v[i] = -r[j]%MOD
        out.append(v)
    return out


def jets(k,d,i,j):
    # Coefficients through t^2 at x=i+c*t+e*t^2, y=j+t.
    def derivative(u):
        return (-1)**(k-u)*factorial(u-1)*factorial(k-u)
    def slope(u):
        return sum(pow(u-v,-1,MOD) for v in range(1,k+1) if u!=v)%MOD
    c = 4*derivative(j)*pow(derivative(i),-1,MOD)%MOD
    e = (c*slope(j)-c*c*slope(i))%MOD
    def mul(a,b):
        return [sum(a[j]*b[r-j] for j in range(r+1))%MOD for r in range(3)]
    def sequence(t,u,w):
        B = [[1,0,0]]
        for a in range(k):
            row = mul(B[-1],[t-a,u,w])
            B.append([x*pow(a+1,-1,MOD)%MOD for x in row])
        return B
    X,Y = sequence(i,c,e),sequence(j,1,0)
    cols = [mul(X[a],mul(Y[b%k],Y[(b//k)*k])) for a,b in basis(k,d)]
    return [list(r) for r in zip(*cols)]


def scheme_tests():
    count = 0
    for k in range(4,10):
        d = 7*k//4-1
        G = list(product(range(1,k+1),repeat=2))
        for _ in range(5):
            rng.shuffle(G)
            S = G[:k*k//5]
            extra = G[-1]
            def mat(t):
                return [r for i,j in S for r in jets(k,t,i,j)[:2]]
            for kind in ["reduced","double","excess","mixed"]:
                def constraints(t):
                    a = jets(k,t,*extra)
                    b = jets(k,t,*S[0])
                    return {"reduced":a[:1],"double":a[:2],
                            "excess":b[2:3],"mixed":a[:2]+b[2:3]}[kind]
                W = null(mat(d)+constraints(d))
                H = [multiply(k,d,v,i,j) for v in W for i,j in [(0,0),(1,0),(0,1)]]
                R = rref(H)[0]
                rows = mat(d+1)+constraints(d+1)
                assert len(R) == len(basis(k,d+1))-len(rows)
                assert all(sum(a*b for a,b in zip(w,v))%MOD==0 for w in R for v in rows)
                first = len(basis(k,d))
                assert len(rref([w[first:] for w in R])[0]) == k
                # Delete one independent linear direction and multiply again.
                sub = [[(x+(i+2)*y)%MOD for x,y in zip(v,W[-1])] for i,v in enumerate(W[:-1])]
                HH = [multiply(k,d,v,i,j) for v in sub for i,j in [(0,0),(1,0),(0,1)]]
                assert len(rref(HH)[0]) == len(R)
                count += 1
    return count


if __name__ == '__main__':
    assert __debug__, 'Do not use Python -O'
    print("Rational coordinate reductions",reduction_tests(),flush=True)
    print("Product spans with a geometric condition and a removed direction",scheme_tests())
