"""Part XXVII: exact constituent checks; no search for solutions.
The asymptotic random-matrix existence theorem is proved in the manuscript.
"""
from math import prod
from itertools import product

count=0
for k in (16,32,64,128,256,512,1024):
    signs=[1 if i<k//4 or i>=3*k//4 else -1 for i in range(k)]
    assert sum(signs)==0 and signs==signs[::-1]
    # Probability of cell = numerator/(64*k).
    # Row/column totals are exactly one by the equal sign counts.
    for v in (1,-1):
        assert sum(64-v*w for w in signs)==64*k
    for u in range(1-k,k):
        ids=[(i,i-u) for i in range(k) if 0<=i-u<k]
        mass=sum(64-signs[i]*signs[j] for i,j in ids)
        anti=sum(64-signs[i]*signs[k-1-j] for i,j in ids)
        assert mass==anti
        # 127/128 upper bound on expected line count.
        assert 2*mass<=127*k
        if 16*abs(u)<=k:
            assert sum(signs[i]*signs[j] for i,j in ids)>=k-5*abs(u)
            assert 16*sum(signs[i]*signs[j] for i,j in ids)>=11*k
        else:
            assert 16*mass<=975*k
        count+=1
    assert 2*65*(k//2+1)<=127*k
print("Exact projection marginal checks:",count)

# Exact divisibility under arbitrary projection and a multiplicative trade.
count=0
for a,b,i,j,g,u,v in product(range(-2,3),range(-2,3),range(1,4),
                              range(1,4),range(1,4),range(1,4),range(1,4)):
    m,n=g*u-i,g*v-j
    assert (a*m+b*n+a*i+b*j)%g==0
    count+=1
print("Exact affine divisibility checks:",count)
count=0
for r,s,t,u,e1,e2,f1,f2 in product((1,2,3),repeat=8):
    A=r*s*e1; B=t*u*e2; C=r*t*f1; D=s*u*f2
    assert f1*f2*A*B==e1*e2*C*D
    count+=1
print("Exact rectangular trade identities:",count)
print("All Part XXVII finite constituents passed.")
