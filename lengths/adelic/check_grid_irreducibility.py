"""Independent exact checks of the orthogonal-grid irreducibility proof.
Python 3.10+, standard library. Checks do not replace the general proof.
For each split row Y=0, all monic factors of degree <=k/2 are enumerated
by subsets of the simple roots and formal lifting through Y^k.
"""
from itertools import combinations
from functools import lru_cache
from math import comb, factorial, prod, isqrt
from fractions import Fraction
from collections import Counter

counts=Counter()

def primes(n):
    return [p for p in range(2,n) if all(p%d for d in range(2,isqrt(p)+1))]

def mul(a,b,L,p):
    c=[0]*L
    for i,x in enumerate(a):
        if x:
            for j,y in enumerate(b[:L-i]):c[i+j]=(c[i+j]+x*y)%p
    return tuple(c)

def shift(a,c,p):return ((a[0]+c)%p,*a[1:])

def fseries(k,x,L,p):
    r=(1,)+(0,)*(L-1)
    for i in range(k):r=mul(r,shift(x,i,p),L,p)
    return r

def branch(k,i,L,p,c):
    x=[-i%p]+[0]*(L-1); y=(0,1)+(0,)*(L-2)
    fy=fseries(k,y,L,p); inv=pow(prod(h-i for h in range(k) if h!=i)%p,-1,p)
    for h in range(1,L):x[h]=((c*fy[h]-fseries(k,x,L,p)[h])*inv)%p
    assert fseries(k,x,L,p)==tuple(c*v%p for v in fy)
    return tuple(x)

def factor_graphs(k,p,c):
    L=k+1;zero=(0,)*L;one=(1,)+(0,)*(L-1)
    roots=[branch(k,i,L,p,c) for i in range(k)]
    @lru_cache(None)
    def subset_poly(mask):
        if not mask:return (one,)
        b=mask & -mask;i=b.bit_length()-1
        old=subset_poly(mask^b);out=[zero]*(len(old)+1)
        for h,a in enumerate(old):
            out[h]=tuple((x+y)%p for x,y in zip(out[h],a))
            v=mul(a,roots[i],L,p)
            out[h+1]=tuple((x-y)%p for x,y in zip(out[h+1],v))
        return tuple(out)
    def is_poly(mask):return all(not any(a[h+1:]) for h,a in enumerate(subset_poly(mask)))
    full=(1<<k)-1;rem=full;masks=[]
    # A minimal proper factor always has degree at most half the degree
    # of the remaining polynomial, unless the remaining polynomial is irreducible.
    for r in range(1,k//2+1):
        for I in combinations(range(k),r):
            mask=sum(1<<i for i in I)
            if rem&mask==mask and is_poly(mask) and is_poly(full^mask):
                masks.append(mask);rem^=mask
    if rem:masks.append(rem)
    assert sum(m.bit_count() for m in masks)==k and is_poly(full)
    out=[];cells={(i,j) for i in range(k) for j in range(k)}
    for mask in masks:
        a=subset_poly(mask);r=mask.bit_count();assert is_poly(mask)
        graph=set()
        for i,j in cells:
            value=sum(sum(v*pow(-j,l,p) for l,v in enumerate(q[:h+1]))*pow(-i,r-h,p) for h,q in enumerate(a))%p
            if value==0:graph.add((i,j))
        assert len(graph)==k*r
        assert all(sum((i,j) in graph for i in range(k))==r for j in range(k))
        assert all(sum((i,j) in graph for j in range(k))==r for i in range(k))
        out.append((r,graph))
    assert set().union(*(g for r,g in out))==cells
    return out

def diffs(seq):
    out=[]
    while seq:
        out.append(seq[0]);seq=[b-a for a,b in zip(seq,seq[1:])]
    return out

def leading_trace(k,p,graph,transpose=False):
    if transpose:graph={(j,i) for i,j in graph}
    a=[]
    for l in range(k):
        v=[sum(pow(-i,l,p) for i in range(k) if (i,j) in graph)%p for j in range(k)]
        d=diffs(v)
        assert all(x%p==0 for x in d[l+1:])
        a.append(d[l]*(-1)**l*pow(factorial(l),-1,p)%p)
    return a

def check(k,p,c):
    C=factor_graphs(k,p,c)
    counts['factorizations']+=1
    if c*c%p!=1:
        assert len(C)==1,(k,p,c,C)
        counts['general_multiplier']+=1
    else:counts['exception_controls']+=1
    if c==4%p and k>=4:
        assert len(C)==1
        counts['ratio_four']+=1
    if len(C)>1:counts['reducible_controls']+=1
    for r,g in C:
        # Check the leading trace identities on all proper components,
        # including the deliberately reducible exceptional multipliers.
        if r==k:continue
        counts['proper_components']+=1
        a=leading_trace(k,p,g);b=leading_trace(k,p,g,True)
        assert a[0]==b[0]==r%p
        for l in range(1,k):assert c*b[l]%p==a[k-l]
        h=p-k
        for l in range(1,min(k,h)):
            assert a[l]==b[l]
            counts['ordinary_trace_identities']+=1
        if h<=k-1:
            for j in range(h,k):
                assert a[j]==b[p-1-j]
                assert c*a[j]%p==a[j+1-h]
                counts['complement_trace_identities']+=1

# Independent exact finite-difference norm test in characteristic zero.
for k in range(2,26):
    for j in range(k):
        def f(x):return prod((x-i)*(x-k-i) for i in range(j))
        P=[Fraction(factorial(j),factorial(2*j))*sum((-1)**(j-h)*comb(j,h)*f(x+h) for h in range(j+1)) for x in range(k)]
        assert all(sum(P[x]*x**l for x in range(k))==0 for l in range(j))
        n=Fraction(factorial(j)**4,factorial(2*j))*comb(k+j,2*j+1)
        assert sum(v*v for v in P)==n
        counts['gram_norms']+=1

# All nonzero multipliers for small lengths, not just four.
for k in range(2,9):
    for p in primes(32):
        if p<=k:continue
        for c in range(1,p):check(k,p,c)

# Larger ratio-four cases, including primes very close to k.
for k in range(4,13):
    for p in primes(100):
        if p<=k:continue
        check(k,p,4%p)
        counts['larger_ratio_four']+=1

for name in sorted(counts):print(name,counts[name])
