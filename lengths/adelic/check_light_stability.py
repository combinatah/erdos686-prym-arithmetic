"""Exact constituent checks of the prime-supply/energy decomposition.
Integer products and rational surrogate weights; not ratio-four solutions.
"""
from fractions import Fraction as Q
from math import prod
from random import Random
from collections import Counter
rng=Random(686)
C=Counter()

def primes(n):
    s=bytearray(b'\x01')*(n+1);s[:2]=b'\x00\x00'
    for i in range(2,int(n**.5)+1):
        if s[i]: s[i*i::i]=b'\x00'*((n-i*i)//i+1)
    return [i for i in range(2,n+1) if s[i]]

pr=primes(10000)
for _ in range(800):
    k=rng.randint(2,50); pool=[p for p in pr if p>k][:250]
    T=rng.randint(1,35); P=rng.randint(T,min(3*T,100)); chosen=sorted(rng.sample(pool,P))
    labels=[[p] for p in chosen[:T]]
    for p in chosen[T:]: labels[rng.randrange(T)].append(p)
    exps={p:rng.randint(1,3) for p in chosen}
    A=sum(exps.values()); assert T<=P<=A
    M=prod(p**exps[p] for p in chosen); R=prod(chosen)
    firstT=prod(pool[:T]); firstP=prod(pool[:P])
    # Multiplicative counterpart of the exact logarithmic defect identity.
    assert Q(M,firstT)==Q(firstP,firstT)*Q(R,firstP)*Q(M,R)
    assert R>=firstP and Q(M,R)>=k**(A-P) and Q(firstP,firstT)>=k**(P-T)
    C['integer_defect_controls']+=1
    h=len(set(pool[:P])-set(chosen)); assert h<=P
    # Exact exchange minimizer: remove largest h from the initial segment,
    # replace with the first h primes outside it.
    assert Q(R,firstP)>=Q(prod(pool[P:P+h]),prod(pool[P-h:P]))
    C['exchange_controls']+=1
    # Test additive identity in rational arithmetic with increasing weights.
    # No floating log evaluation is used or claimed as an exact test.
    weight={p:Q(p.bit_length(),1)+Q(i,10000) for i,p in enumerate(pool)}
    w=[sum(exps[p]*weight[p] for p in lab) for lab in labels]
    S=sum(w); E=sum(a*a for a in w); mu=S/T
    V=sum((a-mu)**2 for a in w)
    thT=sum(weight[p] for p in pool[:T]);thP=sum(weight[p] for p in pool[:P])
    d_ex=sum(weight[p] for p in chosen)-thP
    d_pow=sum((exps[p]-1)*weight[p] for p in chosen)
    assert E==mu*thT+V+mu*(thP-thT+d_ex+d_pow)
    assert min(V,d_ex,d_pow,thP-thT)>=0
    C['rational_energy_identities']+=1
    # Cauchy bound for transfer from weighted to support-count projections.
    B=set(rng.sample(range(T),rng.randrange(T+1)))
    err=sum(w[i] for i in B)-len(B)*mu
    assert err*err<=len(B)*V
    C['projection_controls']+=1

# Nonoverlapping actual intervals: verify common-prime labels have disjoint
# prime supports for p>k, and exact cell factor identities, without assuming
# ratio four or assuming full valuations of both blocks coincide.
from math import gcd

def factor(n):
    a={};p=2
    while p*p<=n:
        while n%p==0:a[p]=a.get(p,0)+1;n//=p
        p+=1
    if n>1:a[n]=1
    return a
for _ in range(300):
    k=rng.randint(2,35);n=rng.randint(1,20000);m=n+rng.randint(k,5000)
    seen=set();t=0;pcount=0;mult=0
    for i in range(k):
        for j in range(k):
            f={p:e for p,e in factor(gcd(m+i,n+j)).items() if p>k}
            assert not seen.intersection(f)
            seen.update(f);t+=bool(f);pcount+=len(f);mult+=sum(f.values())
    assert t<=pcount<=mult and pcount==len(seen)
    C['actual_interval_disjointness']+=1
print(dict(C))
