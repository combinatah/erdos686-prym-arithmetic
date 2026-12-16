"""Exact constituent checks, not global ratio-four solutions."""
from fractions import Fraction as F
from math import comb, factorial, lcm, prod, gcd
from random import Random
from collections import Counter
from sympy import symbols, Poly, Matrix, ZZ
from sympy.polys.matrices import DomainMatrix
rng=Random(686); C=Counter(); x,y=symbols('x y')

def mons(D,a,b):
    return [(i,j) for i in range(D+1) for j in range(D+1-i) if not(i>=a and j>=b)]
for D in range(1,61):
    for f in range(1,D+1):
        for a in set((0,f,f//2)):
            b=f-a; N=len(mons(D,a,b))
            assert N==comb(D+2,2)-comb(D-f+2,2)==f*(2*D-f+3)//2
            assert 2*N>=f*D
            C['quotient_dimension']+=1
# Exact contact witnesses on the scaled branches, deliberately using the
# complement of an arbitrary nonconstant polynomial's graded leading monomial.
def mul(a,b,t):
    c=[0]*t
    for i,u in enumerate(a[:t]):
        for j,v in enumerate(b[:t-i]):c[i+j]+=u*v
    return c
def branch(k,i,M,mult,t):
    lam=mult*factorial(k)//prod(j-i for j in range(k) if j!=i)
    U=[0]*t
    def series():
        P=U[:]
        for j in range(k):
            if j!=i:
                V=[v*(M//(j-i)) for v in U];V[0]+=1;P=mul(P,V,t)
        return P
    for h in range(1,t):U[h]=(lam if h==1 else 0)-series()[h]
    X=[M*v for v in U];X[0]-=i
    return X
def powers(X,d,t):
    P=[[1]+[0]*(t-1)]
    for _ in range(d):P.append(mul(P[-1],X,t))
    return P
for k,D,f,a,b,s,t in [(9,4,2,1,1,1,5),(11,4,3,2,1,2,4),(13,5,2,0,2,2,3),(17,6,4,3,1,2,5),(19,6,3,3,0,2,5)]:
    mon=mons(D,a,b);N=len(mon);assert 4*s*t<=3*N
    E=Poly(x**a*y**b+2*x+3*y+1,x,y,domain=ZZ)
    M=lcm(*range(1,k+1));Q=32*k*k*M*2**(k-1)
    cells=rng.sample([(i,j) for i in range(k) for j in range(k)],s)
    A=[];branches=[]
    for i,j in cells:
        X=branch(k,i,M,4,t);Y=branch(k,j,M,1,t);branches.append((X,Y))
        xp=powers(X,D,t);yp=powers(Y,D,t)
        rows=list(zip(*(mul(xp[u],yp[v],t) for u,v in mon)))
        for h,row in enumerate(rows):
            assert all(abs(c)<=k**D*Q**h for c in row)
            C['jet_rows']+=1
        A.extend(rows)
    K=DomainMatrix.from_Matrix(Matrix(A)).convert_to(ZZ).nullspace().to_Matrix();assert K.rows>0
    v=[int(c) for c in K.row(0)];g=gcd(*v);v=[c//g for c in v]
    assert any(v) and all(sum(c*b for c,b in zip(row,v))==0 for row in A)
    H=Poly(sum(c*x**u*y**v0 for c,(u,v0) in zip(v,mon)),x,y,domain=ZZ)
    assert not H.rem(E).is_zero
    C['nondivisible_contact_witnesses']+=1
    J=(3*N*k**D*Q**(t-1))**3+1
    if max(map(abs,v))<=J:C['short_witnesses']+=1
    for X,Y in branches:
        for p in (2,3,7,11):
            mod=p**t;w=p*pow(p+1,-1,mod)%mod
            xx=sum(c*pow(w,h,mod) for h,c in enumerate(X))%mod
            yy=sum(c*pow(w,h,mod) for h,c in enumerate(Y))%mod
            assert sum(c*pow(xx,u,mod)*pow(yy,v0,mod) for c,(u,v0) in zip(v,mon))%mod==0
            C['local_divisibilities']+=1
# Rational normalized weights satisfying the heavy-tail hypothesis.
for _ in range(1000):
    D=rng.randint(8,100);f=rng.randint(1,D)
    z=[F(rng.randint(0,100),100) for _ in range(rng.randint(5,70))]
    S=[];energy=F(0)
    for v in z:
        if v*f>=8:
            S.append(v);energy+=v*v
            if energy>=4:break
    if energy<4:continue
    assert 4<=energy<=5 and sum(S)<=F(5*f,8)
    N=f*(2*D-f+3)//2;a=[int(D*v/2) for v in S]
    assert 4*sum(a)<=3*N
    assert sum(u*v for u,v in zip(a,S))>=F(11*D,8)
    C['heavy_tail_controls']+=1
# Exact dimension bound for every relevant star size and exceptional degree.
for r in range(1,51):
    D=4*r;t=(9*D+7)//8
    for s in range(1,r+1):
        for f in range(2*s,D+1):
            N=f*(2*D-f+3)//2
            assert 4*s*t<=3*N and 9*D<=8*t and t<=6*r
            C['star_dimension_controls']+=1
# Sharpen the exceptional energy bound to 1+delta using adaptive contact orders.
for _ in range(1200):
    f=rng.randint(2,45);delta=F(rng.randint(1,20),20)
    D=(64*f*delta.denominator+delta.numerator-1)//delta.numerator
    z=[F(rng.randint(0,100),100) for _ in range(f*f)]
    S=[];e=F(0)
    for w in z:
        S.append(w);e+=w*w
        if e>=1+delta:break
    if e<1+delta:continue
    assert 1+delta<=e<=2+delta and sum(S)**2<=f*f*e
    t=[int((1+delta/8)*D*w/e) for w in S]
    N=f*(2*D-f+3)//2
    assert max(t)<=D and sum(t)<=(1-delta/16)*N
    assert sum(a*w for a,w in zip(t,S))>=(1+delta/16)*D
    C['adaptive_energy_controls']+=1
print(dict(C))
