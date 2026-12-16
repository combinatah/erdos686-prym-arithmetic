"""Exact constituent checks of simultaneous high-order grid contact.
Synthetic local branch values and unrelated blocks are not ratio-four solutions.
"""
from math import factorial, comb, lcm, prod, gcd
from random import Random
from collections import Counter
from sympy import Matrix
from sympy.polys.matrices import DomainMatrix
from sympy import ZZ
rng=Random(686); counts=Counter()

def vp(a,p):
    if not a:return float('inf')
    a=abs(a);v=0
    while a%p==0:a//=p;v+=1
    return v

def mul(a,b,t):
    c=[0]*t
    for i,x in enumerate(a[:t]):
        if x:
            for j,y in enumerate(b[:t-i]):c[i+j]+=x*y
    return c

def branch(k,i,M,mult,t):
    lam=mult*factorial(k)//prod(j-i for j in range(k) if j!=i)
    U=[0]*t
    def series(U):
        P=U[:]
        for j in range(k):
            if j!=i:
                V=[a*(M//(j-i)) for a in U];V[0]+=1
                P=mul(P,V,t)
        return P
    for n in range(1,t):U[n]=(lam if n==1 else 0)-series(U)[n]
    assert series(U)==[0,lam]+[0]*(t-2)
    X=[M*a for a in U];X[0]-=i
    return X

def powers(X,d,t):
    P=[[1]+[0]*(t-1)]
    for _ in range(d):P.append(mul(P[-1],X,t))
    return P

for k,r in [(9,1),(12,1),(17,2),(19,2)]:
    d=4*r;t=6*r;M=lcm(*range(1,k+1));Q=32*k*k*M*2**(k-1)
    mon=[(a,b) for a in range(d+1) for b in range(d-a+1)];N=len(mon)
    assert N>r*t and 3*(N-r*t)>r*t
    fixed=rng.randrange(k);others=rng.sample(range(k),r)
    mask=[(fixed,j) for j in others] if k%2 else [(i,fixed) for i in others]
    A=[];branches=[]
    for i,j in mask:
        X=branch(k,i,M,4,t);Y=branch(k,j,M,1,t);branches.append((X,Y))
        XP=powers(X,d,t);YP=powers(Y,d,t)
        rows=list(zip(*(mul(XP[a],YP[b],t) for a,b in mon)))
        for h,row in enumerate(rows):
            assert all(abs(x)<=k**d*Q**h for x in row)
            counts['jet_row_majorants']+=1
        A.extend(rows)
    # Fraction-free nullspace over ZZ. The output is an integral vector.
    DM=DomainMatrix.from_Matrix(Matrix(A)).convert_to(ZZ)
    ker=DM.nullspace().to_Matrix();assert ker.rows>0
    v=[int(c) for c in ker.row(0)];g=gcd(*v);v=[c//g for c in v]
    assert any(v) and all(sum(a*b for a,b in zip(row,v))==0 for row in A)
    B=k**d*Q**(t-1);J=(3*N*B)**3+1
    # General pigeonhole theorem does not bound every kernel vector;
    # check the particular constructed one if it meets that bound.
    if max(map(abs,v))<=J:counts['constructed_short_witnesses']+=1
    for X,Y in branches:
        for p in (2,3,5,11,31):
            for e in (1,2):
                mod=p**(e*t);w=p**e*pow(1+p,-1,mod)%mod
                xx=sum(c*pow(w,h,mod) for h,c in enumerate(X))%mod
                yy=sum(c*pow(w,h,mod) for h,c in enumerate(Y))%mod
                assert sum(c*pow(xx,a,mod)*pow(yy,b,mod) for c,(a,b) in zip(v,mon))%mod==0
                counts['local_evaluations']+=1
    counts['contact_masks']+=1
    print(k,r,'rank',N-ker.rows,'coeffbits',max(map(abs,v)).bit_length(),'budgetbits',J.bit_length(),flush=True)
# Compare clipped precision with v_p(w) on arbitrary independent blocks.
# The w precision lower bound uses the earlier block alone.
for _ in range(1000):
    k=rng.randint(2,100);n=rng.randint(1,100000);m=n+rng.randint(k,100000)
    p=rng.choice([2,3,5,7,11,13,17,101]);M=lcm(*range(1,k+1));h=vp(M,p)
    A=[vp(m+i,p) for i in range(k)];B=[vp(n+j,p) for j in range(k)]
    w=sum(B)-vp(factorial(k),p)-h
    for i in range(k):
        for j in range(k):
            ep=max(0,min(A[i],B[j])-2*h)
            if ep:assert w>=ep
    counts['prime_precision_controls']+=1
# Local valuation patterns with exact product-valuation difference v_p(4).
for _ in range(500):
    k=rng.randint(2,100);p=rng.choice([2,3,5,7,11,101]);M=lcm(*range(1,k+1));h=vp(M,p)
    n=rng.randint(1,10000);m=n+rng.randint(k,10000)
    A=[min(h,vp(m+i,p)) for i in range(k)];B=[min(h,vp(n+j,p)) for j in range(k)]
    delta=2 if p==2 else 0;dif=delta+sum(B)-sum(A)
    # Both high terms may have arbitrary extra valuation, maintaining the difference.
    ex=rng.randint(0,12);EA=max(0,dif)+ex;EB=max(0,-dif)+ex
    if EA:A[A.index(h)]+=EA
    if EB:B[B.index(h)]+=EB
    assert sum(A)-sum(B)==delta
    q=max(0,min(max(A),max(B))-2*h)
    A[A.index(max(A))]-=q;B[B.index(max(B))]-=q
    assert max(A)<=3*h+delta and max(B)<=3*h
    counts['twice_clipped_residual_controls']+=1
print(dict(counts),flush=True)
