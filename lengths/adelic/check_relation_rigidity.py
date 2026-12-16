"""Exact constituent controls for bounded-relation rigidity; no global solutions assumed."""
from fractions import Fraction as Q
from math import comb, prod
from itertools import combinations, product
from random import Random
from collections import Counter
import sympy as S
rng=Random(686); counts=Counter()

# Signed moments with prescribed first nonzero order via (Z-1)^ell.
for _ in range(700):
    k=rng.randrange(3,35); ell=rng.randrange(1,min(k,8)); base=[rng.randint(-100,100) for _ in range(k-ell)]
    if not sum(base): base[0]+=1
    a=[0]*k
    for i,c in enumerate(base):
        for j in range(ell+1):a[i+j]+=c*comb(ell,j)*(-1)**(ell-j)
    H=max(map(abs,a)); M=lambda j:sum(c*i**j for i,c in enumerate(a))
    assert H and all(M(j)==0 for j in range(ell))
    assert M(ell)!=0 and abs(M(ell))<=H*k**(ell+1)
    t=2*k+rng.randrange(1000)
    tail=sum(Q(abs(M(j)),j*t**j) for j in range(ell+1,ell+8))
    assert tail<=Q(2*H*k**(ell+2),t**(ell+1))
    counts['signed_moment_tail']+=1

# Centering algebra and rationality obstruction, all exact.
for k in range(2,81):
    g=2 if k%2==0 else 1; r=k//g
    for ell in range(1,r):
        assert (2*ell)%k!=0
        counts['irrational_slope_power']+=1
    for _ in range(5):
        # Construct vectors with opposite totals and 2A=ck.
        c=rng.randint(-8,8)
        if k*c%2:c*=2
        a=[rng.randint(-20,20) for _ in range(k-1)]; a.append(k*c//2-sum(a))
        b=[rng.randint(-20,20) for _ in range(k-1)]; b.append(-k*c//2-sum(b))
        H=max(max(map(abs,a)),max(map(abs,b)),1)
        aa=[2*z-c for z in a]; bb=[2*z+c for z in b]
        assert sum(aa)==sum(bb)==0 and max(map(abs,aa+bb))<=4*H
        counts['centering_controls']+=1

# Pigeonhole controls for arbitrary nonnegative valuation-like matrices.
for _ in range(150):
    t=rng.randrange(2,7); H=rng.randrange(1,5); M=rng.randrange(1,4); r0=rng.randrange(1,t+1)
    A=[[rng.randrange(M+1) for _ in range(t)] for _ in range(r0)]
    rank=S.Matrix(A).rank(); B=(t*M*H+1)**rank
    if (H+1)**t>B:
        seen={};collision=None
        for z in product(range(H+1),repeat=t):
            val=tuple(sum(a*b for a,b in zip(row,z)) for row in A)
            if val in seen:
                collision=[x-y for x,y in zip(z,seen[val])];break
            seen[val]=z
        assert collision is not None and any(collision) and max(map(abs,collision))<=H
        assert all(sum(a*b for a,b in zip(row,collision))==0 for row in A)
        counts['pigeonhole_collisions']+=1
    counts['rank_controls']+=1

# Consecutive-block ratios near the real slope (NOT ratio-four solutions).
# Exact differences for equal-moment classes and rational denominators.
for k in range(4,11):
    n=10**8+k; lo=n;hi=2*n
    while hi-lo>1:
        mid=(lo+hi)//2
        if mid**k<=4*n**k:lo=mid
        else:hi=mid
    m=hi
    for _ in range(6):
        s=rng.randrange(1,k); sets=list(combinations(range(k),s))
        cuts=[(rng.choice(sets),rng.choice(sets)) for _ in range(80)]
        cuts=list(dict.fromkeys(cuts))
        ratios={z:Q(prod(m+i for i in z[0]),prod(n+j for j in z[1])) for z in cuts}
        assert all(1<c<5 for c in ratios.values())
        for q in (1,2,3):
            bins={}
            for z in cuts:
                sig=tuple(sum(i**j for i in Z) for Z in z for j in range(1,q))
                bins.setdefault(sig,[]).append(z)
            for zs in bins.values():
                for z1,z2 in zip(zs,zs[1:]):
                    c1,c2=ratios[z1],ratios[z2]
                    # 20 replaces 16 because controls only assume c<5.
                    assert abs(c1-c2)<=Q(20*k**(q+1),n**q)
                    if c1!=c2:
                        assert c1.denominator*c2.denominator*20*k**(q+1)>=n**q
                        assert c1.numerator*c2.numerator*4*k**(q+1)>=n**q
                        counts['rational_spacing']+=1
                    counts['moment_class_diameter']+=1
print(dict(counts))
