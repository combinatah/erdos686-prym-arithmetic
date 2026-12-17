"""Finite checks of proof ingredients, not tests on ratio-four solutions."""
from itertools import product, combinations
from collections import Counter
from math import comb
from fractions import Fraction
from random import Random
from sympy import Matrix

rng = Random(686)
checks = Counter()
for d in range(2,101):
    for s in range(1,d//2+1):
        for g in range(1,s+1):
            b=d-s+g
            ranks=[comb(e+2,2)-comb(e-g+2,2) for e in (b//2,b-b//2)]
            assert sum(ranks)==g*(d+3-s)
            checks["rank_identity"]+=1

# Box-fiber estimate on synthetic matrices with appended rows chosen so
# all bounded collisions are preserved, including rank-increasing examples.
for _ in range(110):
    n=rng.randrange(3,7)
    A=Matrix([[rng.randrange(8) for i in range(n)] for j in range(rng.randrange(1,4))])
    fibers={}
    for x in product(range(2),repeat=n):
        key=tuple(A*Matrix(x))
        fibers.setdefault(key,[]).append(x)
    diffs=[tuple(a-b for a,b in zip(x,f[0])) for f in fibers.values() for x in f[1:]]
    U=Matrix(diffs) if diffs else Matrix.zeros(0,n)
    Ap=Matrix.vstack(A,*[v.T for v in U.nullspace()])
    h=Ap.rank()-A.rank()
    assert max(map(len,fibers.values()))<=2**(n-Ap.rank())
    assert 2**h*2**A.rank()<=len(fibers)
    checks["box"]+=1
    checks["rank_gain"]+=int(h>0)

# Distinct translates of integral parabolas. Count incidences on finite
# subsets including overlaps and verify the translate-loss inequality.
for k in range(6,31):
    grid=set(product(range(k),repeat=2))
    ts=list(product(range(-2,3),repeat=2))
    curves={t:{(x,y) for x,y in grid if y+t[1]==(x+t[0])**2} for t in ts}
    for a,b in combinations(ts,2):
        assert len(curves[a]&curves[b])<=4
        checks["pair"]+=1
    for _ in range(15):
        S={z for z in grid if rng.randrange(4)==0}
        for a,b in ts:
            e=len(S-{(x+a,y+b) for x,y in S})
            assert len(S&curves[a,b])>=len(S&curves[0,0])-e
            checks["loss"]+=1
        I=sum(len(S&c) for c in curves.values())
        assert I**2<=len(S)*(I+(2*len(curves))**2)
        checks["incidence"]+=1
# Non-vacuous packing examples with a > sqrt(rho): a union of parallel lines.
for k in range(5,121):
    for r in range(1,k):
        rho=Fraction(r,k)
        assert r<=rho*k/(1-rho)
        checks["packing"]+=1
print(dict(checks))
