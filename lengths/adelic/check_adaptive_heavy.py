from fractions import Fraction as F
from random import Random
from math import comb
from collections import Counter
rng=Random(686); C=Counter()
def ceil(x): return -(-x.numerator//x.denominator)
for _ in range(1500):
    tau=F(rng.randint(1,80),100); delta=F(rng.randint(1,20),20)
    D=ceil(16/tau)
    z=[F(rng.randint(0,100),100) for _ in range(80)]
    Z=max(z); S=[];e=F(0)
    for v in z:
        if v>=tau:
            S.append(v);e+=v*v
            if e>=delta:break
    if e<delta:continue
    t=[int(2*D*v/e) for v in S];N=comb(D+2,2)
    assert delta<=e<=delta+Z*Z<=2
    assert sum(t)<=2*D/tau<=F(N,2)
    assert max(t)<=2*D*Z/delta
    assert sum(a*v for a,v in zip(t,S))>=F(3*D,2)
    C['heavy_subset_controls']+=1
for _ in range(1200):
    f=rng.randint(1,40);D=rng.randint(f,2*f);delta=F(rng.randint(1,20),20)
    d=ceil(64*D/delta);z=[F(rng.randint(0,100),100) for _ in range(f*f)];Z=max(z)
    S=[];e=F(0)
    for v in z:
        S.append(v);e+=v*v
        if e>=1+delta:break
    if e<1+delta:continue
    t=[int((1+delta/8)*d*v/e) for v in S];N=f*(2*d-f+3)//2
    assert 1+delta<=e<=1+delta+Z*Z<=3
    assert sum(S)**2<=f*f*e
    assert max(t)<=d*Z
    assert sum(t)<=(1-delta/16)*N
    assert sum(a*v for a,v in zip(t,S))>=(1+delta/16)*d
    C['quotient_controls']+=1
for b in (7,11,13):
    for k in (b,4*b,12*b,36*b):
        # Exact abstract nonnegative weights z=b/k on i+2j=0 mod b.
        S=[(i,j) for i in range(k) for j in range(k) if (i+2*j)%b==0]
        rows=Counter(i for i,j in S); cols=Counter(j for i,j in S)
        dif=Counter(i-j for i,j in S); ref=Counter(i+j for i,j in S)
        assert len(S)==k*k//b and all(v==k//b for v in rows.values()) and all(v==k//b for v in cols.values())
        assert all(v<=k//b for v in dif.values()) and all(v<=k//b for v in ref.values())
        assert len(S)*F(b,k)**2==b
        C['abstract_diffuse_models']+=1
print(dict(C))
