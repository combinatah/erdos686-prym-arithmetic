"""Exact variance constituent tests, not random simulations of solutions."""
from fractions import Fraction as Q
from itertools import combinations
from random import Random
rng=Random(686);count=0
for k in range(2,8):
    for trial in range(8):
        # Row and column masses <=1, via averages of permutations.
        a=[[Q(0) for _ in range(k)] for _ in range(k)]
        for _ in range(4):
            p=list(range(k));rng.shuffle(p)
            for i,j in enumerate(p):a[i][j]+=Q(1,4)
        # Include nonsaturated row/column cases.
        if trial%2:
            a=[[v*Q(1+rng.randrange(3),3) for v in row] for row in a]
        assert all(sum(row)<=2 for row in a)
        assert all(sum(a[i][j] for i in range(k))<=1 for j in range(k))
        total=sum(sum(row) for row in a);E=sum(v*v for row in a for v in row)
        for s in range(1,k+1):
            q=Q(s,k);sets=list(combinations(range(k),s))
            vals=[sum(a[i][j] for i in I for j in J) for I in sets for J in sets]
            mu=sum(vals)/len(vals)
            var=sum((v-mu)**2 for v in vals)/len(vals)
            assert mu==q*q*total
            assert var<=q*q*E+5*q**3*k
            count+=1
print("Exact rectangular variance checks",count)
print("All Part XXXVI finite constituents passed.")
