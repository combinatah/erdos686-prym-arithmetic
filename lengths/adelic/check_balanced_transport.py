"""Exact controls for the balanced-cut argument, not hypothetical solutions."""
from itertools import combinations
from fractions import Fraction as Q
from math import prod, log2
from random import Random
from collections import Counter
rng=Random(686); C=Counter()
for k in range(4,17,2):
    r=k//2
    for A in combinations(range(k),r):
        S=set(A); eps=[1 if i in S else -1 for i in range(k)]
        j=next(j for j in range(1,r+1) if sum(e*i**j for i,e in enumerate(eps)))
        M=sum(e*i**j for i,e in enumerate(eps))
        assert all(sum(e*i**v for i,e in enumerate(eps))==0 for v in range(j))
        assert 1<=abs(M)<=k**(j+1)
        # coefficient of the signed log series, and exact geometric tail majorant
        t=2*k+rng.randrange(1,1000)
        tail=sum(Q(abs(sum(e*i**v for i,e in enumerate(eps))),v*t**v) for v in range(j+1,j+5))
        assert tail <= Q(2*k**(j+2),t**(j+1))
        C['moment_and_tail_checks']+=1
        C['moment_order_equal_half_degree']+=j==r
# Exact slope brackets (no floating point root), and rational bounds for the
# logarithmic approximation via the relative ratio to (m/n)^r.
for k in range(3,41):
    for _ in range(15):
        n=rng.randrange(10*k*k,10000*k*k)
        lo=n;hi=2*n
        while hi-lo>1:
            mid=(lo+hi)//2
            if mid**k<=4*n**k:lo=mid
            else:hi=mid
        m=hi # satisfies 0 < m-alpha*n <= 1
        r=rng.randrange(1,k); I=rng.sample(range(k),r); J=rng.sample(range(k),r)
        c=Q(prod(m+i for i in I),prod(n+j for j in J))
        z=c/Q(m,n)**r
        assert Q(n,n+k)**r<=z<=Q(n+k,n)**r
        # Rationality of 4^(r/k): equality would require k | 2r.
        if c**k==4**r: assert 2*r==k and c==2
        C['slope_ratio_checks']+=1
# Exact transport cut identity, on synthetic integer matrices with row slack 4.
for _ in range(500):
    k=rng.randrange(2,9); T=[[rng.choice((1,1,1,2,3,5)) for j in range(k)] for i in range(k)]
    a=[0]*k;a[rng.randrange(k)]+=1;a[rng.randrange(k)]+=1
    A=[2**a[i]*prod(T[i]) for i in range(k)]; B=[prod(T[i][j] for i in range(k)) for j in range(k)]
    r=rng.randrange(1,k); I=set(rng.sample(range(k),r));J=set(rng.sample(range(k),r))
    U=prod(T[i][j] for i in I for j in range(k) if j not in J)
    V=prod(T[i][j] for i in range(k) if i not in I for j in J)
    assert Q(prod(A[i] for i in I),prod(B[j] for j in J))==Q(2**sum(a[i] for i in I)*U,V)
    C['transport_cut_identities']+=1
print(dict(C))
