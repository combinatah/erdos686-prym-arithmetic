"""Part XXVI exact packet and determinant constituent checks, not a solution search."""
from fractions import Fraction as Q
from itertools import permutations
from math import prod
from random import Random

def det(a):
    d=len(a)
    return sum((-1)**sum(t[i]>t[j] for i in range(d) for j in range(i+1,d))
               *prod(a[i][t[i]] for i in range(d)) for t in permutations(range(d)))
def hankel(a,d):
    return [[a[i+j] for j in range(d)] for i in range(d)]
def cofactors(rows):
    d=len(rows)
    return [(-1)**j*det([row[:j]+row[j+1:] for row in rows]) for j in range(d+1)]
k=376
pairs=[(1,307),(35,305),(85,295),(109,287),(119,283),(155,265),(185,245),(211,223)]
assert 3*94250==2*(k*k-1)
assert len({v for p in pairs for v in p})==16
packets=[]
for a,b in pairs:
    assert 0<a<b<k and a%2==b%2==1 and a*a+b*b==94250
    I=tuple(sorted((k+1+z)//2 for z in (-a,a,-b,b)))
    assert len(set(I))==4 and min(I)>=1 and max(I)<=k
    assert all(k*sum(i**j for i in I)==4*sum(i**j for i in range(1,k+1)) for j in range(3))
    packets.append(I)
assert len({i for I in packets for i in I})==32
print("Eight disjoint order-three size-four packets verified at k=376")
# Specialize a genuine packet-ratio Hankel at a root of its third numerator.
def P(I,t):return prod(t+i for i in I)
for t in packets[2]:
    qs=[Q(P(packets[i],-t),P(packets[i+4],17)) for i in range(4)]
    f=[Q(1)]
    for q in qs:f.append(f[-1]*q)
    assert f[2]!=0 and f[3:]==[0,0]
    assert det(hankel(f,3))==-f[2]**3!=0
# General anti-triangular specialization and signed maximal minor identities.
rng=Random(686)
count=0
for d in range(2,7):
    for _ in range(20):
        qs=[Q(rng.randrange(1,8),rng.randrange(1,8)) for _ in range(2*d-2)]
        qs[d-1]=0
        f=[Q(1)]
        for q in qs:f.append(f[-1]*q)
        assert det(hankel(f,d))==(-1)**(d*(d-1)//2)*f[d-1]**d!=0
        b=[rng.randrange(-10,11) for _ in range(2*d)]
        rows=[[b[i+j] for j in range(d+1)] for i in range(d)]
        u=cofactors(rows)
        assert all(sum(x*y for x,y in zip(row,u))==0 for row in rows)
        count+=1
print("Exact general Hankel and cofactor checks:",count)
print("All Part XXVI constituent checks passed.")
