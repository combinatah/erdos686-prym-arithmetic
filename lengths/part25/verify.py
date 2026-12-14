"""Exact determinant and ratio checks for Part XXV, not a solution search."""
from fractions import Fraction as Q
from itertools import product
from math import prod

def cross(b):
    a,c,d,e=b
    return c*e-d*d,c*d-a*e,a*d-c*c

count=0
for b in product(range(1,8),repeat=4):
    u=cross(b)
    assert sum(x*y for x,y in zip(u,b[:3]))==0
    assert sum(x*y for x,y in zip(u,b[1:]))==0
    assert (not any(u)) == (b[1]*b[1]==b[0]*b[2] and b[2]*b[2]==b[1]*b[3])
    count+=1
print("Integer cross product checks:",count)
# Generic corrected sequences: actual ratio of the two block starts serves
# as the exact comparison parameter, not a claimed ratio-four solution.
count=0
for k,n,B in product((5,9,20),(1000,10000),(1,2,5)):
    m=n+max(k,2*n//k)
    if m+k>2*n:continue
    for rev in (False,True):
        for j in range(1,k-2):
            # Six distinct vertices (three from each of the two blocks).
            V=[n+j,m+j+1,n+j+1,m+j+2,n+j+2,m+j+3]
            if rev:V=[m+j,n+j+1,m+j+1,n+j+2,m+j+2,n+j+3]
            R=[B,1,B+1,2,1,B]
            mu=Q(n,m) if rev else Q(m,n)
            qs=[Q(V[2*i+1],V[2*i]) for i in range(3)]
            assert all(Q(1,2)<=q<=2 and abs(q-mu)<=Q(5*k,n) for q in qs)
            t=[Q(prod(V[::2])*prod(R[1::2]))]
            for i in range(3):
                t.append(t[-1]*qs[i]*Q(R[2*i],R[2*i+1]))
            assert all(x.denominator==1 for x in t)
            b=[int(t[i]*prod(R[2*h+1] for h in range(i))*prod(R[2*h] for h in range(i,3))) for i in range(4)]
            assert all(Q(b[i+1],b[i])==qs[i] for i in range(3))
            assert all(abs(Q(b[i],b[0])-mu**i)<=Q(60*k,n) and b[i]<=8*b[0] for i in range(4))
            u=cross(b)
            assert max(map(abs,u))<=Q(1920*k*b[0]**2,n)
            assert abs(sum(Q(x)*mu**i for i,x in enumerate(u)))<=Q(120*k*max(map(abs,u)),n)
            assert abs(b[0]*b[2]-b[1]**2)<=Q(20*k*b[0]**2,n)
            assert V[0]**2*V[2]*(b[0]*b[2]-b[1]**2)==b[0]**2*V[1]*(V[0]*V[3]-V[1]*V[2])
            count+=1
print("Exact corrected sequence checks:",count)
# Graph inequality assembly for all small degree-sum triples.
count=0
for k,M,b,a in product(range(1,11),range(0,31),range(0,21),range(0,21)):
    if a<=2*k-b and 7*a<=6*M and 6*k-3*b-a<=2*M:
        assert 20*M>=42*k-21*b
        if M<=2*k:assert 21*b>=2*k
        count+=1
print("Graph degree-sum implications:",count)
print("All Part XXV constituent checks passed.")
