"""Exact checks for spectral quantile bounds and singleton countermodels.
The analytic comparison is proved separately; no global ratio-four solution assumed.
"""
from math import prod, comb
from random import Random
from sympy import Matrix, ZZ
from sympy.matrices.normalforms import smith_normal_form
from pathlib import Path
from collections import Counter
rng=Random(686); counts=Counter()

def smith(A):
    D=smith_normal_form(Matrix(A),domain=ZZ)
    return [abs(int(D[i,i])) for i in range(min(D.shape)) if D[i,i]]

# A single large invariant factor with all remaining factors equal to one.
for n in range(2,15):
    for b in (1,2,5,9):
        q=2**b
        A=Matrix(n,n,lambda i,j:q if i==j else int(j==i+1))
        ds=smith(A)
        assert ds==[1]*(n-1)+[q**n]
        assert A.det()==q**n
        assert A.extract(range(n-1),range(1,n)).det()==1
        assert sum(int(x)**2 for x in A)==n*q*q+n-1
        for j in range(1,n+1):
            # Products of j distinct diagonal entries are wedge Smith entries.
            from itertools import combinations
            E=[prod(c) for c in combinations(ds,j)]
            assert E.count(1)==comb(n-1,j) and E.count(q**n)==comb(n-1,j-1)
            counts['exterior_profiles']+=1
        counts['singleton_matrices']+=1

# Matrix determinant/quantile bound, using exact integer powers instead of logs:
# prod(d_i)^2 <= ||A||_F^(2N), d_{N-t+1}^t <= prod(d_i).
# For actual grid matrices, take the definitions from the prior checked source.
src=Path(__file__).with_name('check_row_hermite_spectrum.py').read_text()
ns={};exec(src.split('# A row set J')[0],ns)
for k in range(3,5):
    for _ in range(3):
        e=rng.randint(k,2*k); L=rng.randint(3,5)
        need=k*e//L
        O=set(rng.sample([(i,j) for i in range(k) for j in range(k)],rng.randint(need+1,k*k)))
        t0=k*e//len(O)+1
        A,mons=ns['matrix'](k,e,t0,O)
        N=len(mons);ds=smith(A);assert len(ds)==N
        norm2=sum(x*x for row in A for x in row)
        assert prod(ds)**2<=norm2**N
        for t in range(1,N+1):
            assert ds[N-t]**t<=prod(ds)
            assert ds[N-t]**(2*t)<=norm2**N
            counts['grid_quantiles']+=1
        counts['grid_matrices']+=1

# Shared-label tensor diagonal: exact rational partition function when
# lambda/W is a positive integer, checked against tensor powers.
from fractions import Fraction
from itertools import product
from math import gcd
for s in range(2,7):
    qs=[2**3,3**2,5,7**2,11,13][:s]
    assert all(gcd(a,b)==1 for i,a in enumerate(qs) for b in qs[i+1:])
    for p in (2,3,5,7,11,13,17):
        for j in (1,2,3):
            weights=[Fraction(1,p**(j*ns['vp'](a,p))) for a in qs]
            Z=sum(weights)
            assert Z>=s-1 and Z<=s
            for m in (2,3):
                assert sum(prod(v) for v in product(weights,repeat=m))==Z**m
                counts['tensor_power_partition_checks']+=1
            counts['diagonal_local_checks']+=1
print(dict(counts))
