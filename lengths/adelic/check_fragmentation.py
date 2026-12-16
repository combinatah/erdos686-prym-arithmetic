"""Exact constituent checks; no consecutive ratio-four solution assumed."""
from fractions import Fraction as F
from math import prod, factorial, lcm
from itertools import product
from random import Random
from collections import Counter, defaultdict
rng=Random(686); C=Counter()
# Exact transport, arbitrary component partitions: common denominator.
for _ in range(100):
    k=rng.randrange(2,7); c=rng.randrange(2,min(2*k,8)+1)
    labels=list(range(c))+[rng.randrange(c) for _ in range(2*k-c)];rng.shuffle(labels)
    T=[[rng.choice([1,1,2,3,5,7]) for j in range(k)] for i in range(k)]
    a=[0]*k;a[rng.randrange(k)]+=1;a[rng.randrange(k)]+=1
    A=[2**a[i]*prod(T[i]) for i in range(k)];B=[prod(T[i][j] for i in range(k)] for j in range(k)]
    Q=prod(T[i][j] for i in range(k) for j in range(k) if labels[i]!=labels[k+j])
    for z in product([0,1],repeat=c):
        I=[i for i in range(k) if z[labels[i]]];J=[j for j in range(k) if z[labels[k+j]]]
        U=prod(T[i][j] for i in I for j in range(k) if j not in J)
        V=prod(T[i][j] for i in range(k) if i not in I for j in J)
        x=F(prod(A[i] for i in I),prod(B[j] for j in J))
        assert Q%U==Q%V==0 and x==F(2**sum(a[i] for i in I)*U,V)
        assert (4*Q)%x.denominator==(4*Q)%(1/x).denominator==0
        C['common_denominator_checks']+=1
# Consecutive blocks rounded to real slope, not solutions. Test moment diameter
# on selected unions of arbitrary vertex parts and the appropriate orientation.
for _ in range(70):
    k=rng.randrange(3,10);c=rng.randrange(2,min(2*k,9)+1);n=10**7+rng.randrange(1000)
    lo=n;hi=2*n
    while hi-lo>1:
        m=(lo+hi)//2
        if m**k<=4*n**k:lo=m
        else:hi=m
    m=hi;labels=list(range(c))+[rng.randrange(c) for _ in range(2*k-c)];rng.shuffle(labels)
    cuts=[]
    for z in product([0,1],repeat=c):
        I=[i for i in range(k) if z[labels[i]]];J=[j for j in range(k) if z[labels[k+j]]]
        x=F(prod(m+i for i in I),prod(n+j for j in J))
        # rounded slopes allow 5 in place of 4
        y=1/x if len(I)>=len(J) else x
        assert 0<y<=5
        cuts.append((I,J,y))
    for q in (1,2,3):
        bins=defaultdict(list)
        for I,J,y in cuts:
            sig=tuple(sum(i**j for i in S) for S in (I,J) for j in range(q))
            bins[sig].append(y)
        assert len(bins)<=prod((1+k**(j+1))**2 for j in range(q))
        for v in bins.values():
            assert max(v)-min(v)<=F(20*k**(q+1),n**q)
            C['moment_class_diameters']+=1
            # For arbitrary distinct rational values with common denominator.
            D=lcm(*(x.denominator for x in v));w=len(set(v))
            assert w<=1+D*(max(v)-min(v))
            C['lattice_spacing_checks']+=1
# Diagonal capacity for arbitrary transported common valuations, with row/column
# capacities from actual consecutive blocks. No equality of block products needed.
def factor(n):
    d={};p=2
    while p*p<=n:
        while n%p==0:d[p]=d.get(p,0)+1;n//=p
        p+=1
    if n>1:d[n]=1
    return d
for _ in range(400):
    k=rng.randrange(2,25);n=rng.randrange(1,5000);d=rng.randrange(k,2000);m=n+d
    A=[factor(m+i) for i in range(k)];B=[factor(n+j) for j in range(k)]
    T=[[1]*k for i in range(k)];ps=set().union(*(set(x) for x in A+B))
    for p in ps:
        rows=[x.get(p,0) for x in A];cols=[x.get(p,0) for x in B]
        I=list(range(k));J=list(range(k));rng.shuffle(I);rng.shuffle(J)
        for i in I:
            for j in J:
                e=min(rows[i],cols[j]);rows[i]-=e;cols[j]-=e;T[i][j]*=p**e
    D=set(rng.sample(range(1-k,k),rng.randrange(1,2*k)))
    Q=prod(T[i][j] for i in range(k) for j in range(k) if i-j in D and rng.randrange(2))
    cap=factorial(k-1)**2*lcm(*(d+u for u in D))
    assert cap%Q==0
    C['diagonal_capacity_checks']+=1
print(dict(C))
