"""Exact constituent checks for Part XLI; not a search for solutions."""
from fractions import Fraction as F
from itertools import combinations
from math import comb, gcd, factorial
from functools import reduce
from random import Random
from sympy import Matrix
from sympy.ntheory.modular import crt


def det(a):
    n=len(a)
    if not n:return 1
    a=[list(row) for row in a]; sign=1; old=1
    for i in range(n-1):
        if not a[i][i]:
            j=next((j for j in range(i+1,n) if a[j][i]),None)
            if j is None:return 0
            a[i],a[j]=a[j],a[i];sign=-sign
        p=a[i][i]
        for j in range(i+1,n):
            for k in range(i+1,n):
                num=a[j][k]*p-a[j][i]*a[i][k]
                assert num%old==0
                a[j][k]=num//old
        for j in range(i+1,n):a[j][i]=0
        old=p
    return sign*a[-1][-1]


def row(k,d,x,y):
    return [comb(x+k,a)*comb(y+k,b) for a in range(d+1) for b in range(d+1-a)]


def independent(rows):
    out=[]
    for v in rows:
        if Matrix(out+[v]).rank()>len(out):out.append(v)
    return out


def plucker(rows,M):
    r=len(rows)
    data={J:det([[v[j] for j in J] for v in rows]) for J in combinations(range(M),r)}
    g=reduce(gcd,data.values(),0);assert g>0
    return {J:v//g for J,v in data.items()}


def wedge(omega,v,r):
    return [sum((-1)**(r+t)*v[j]*omega[J[:t]+J[t+1:]] for t,j in enumerate(J))
            for J in combinations(range(len(v)),r+1)]


def rough(x,k):
    for p in range(2,k+1):
        while x%p==0:x//=p
    return x


def norm2(v):return sum(t*t for t in v)


def lattice_checks():
    rng=Random(68641); cases=divisibilities=deletions=projections=0
    for d in (1,2,3):
        for repeat in range(12):
            k=5+repeat%3
            cells=rng.sample([(i,j) for i in range(1,k+1) for j in range(1,k+1)],3+repeat%3)
            mods=[p**(1+repeat%2) for p in (11,13,17,19,23)[:len(cells)]]
            n0,mod=map(int,crt(mods,[-j for i,j in cells]))
            m0,_=map(int,crt(mods,[-i for i,j in cells]))
            n=n0+4*mod;m=m0+6*mod
            assert m>=n+k and m+k<=2*(n+k)
            labels=[rough(gcd(m+i,n+j),k) for i,j in cells]
            for t,a in enumerate(labels):
                assert a%mods[t]==0
                assert all(gcd(a,b)==1 for b in labels[:t])
            v=row(k,d,m,n); M=len(v)
            rows=[row(k,d,-i,-j) for i,j in cells]
            basis=independent(rows); r=len(basis)
            w=plucker(basis,M); w2=norm2(w.values())
            R=1
            for a in labels:R*=a
            z=wedge(w,v,r);assert all(t%R==0 for t in z)
            divisibilities+=len(z)
            A=Matrix(basis);P=Matrix.eye(M)-A.T*(A*A.T).inv()*A
            proj=P*Matrix(v)
            assert norm2(z)==w2*(proj.T*proj)[0]
            projections+=1
            # Each deleted basis has a wedge; at least one is nonzero.
            nonzero=False
            for t,b in enumerate(basis):
                B=basis[:t]+basis[t+1:];wJ=plucker(B,M)
                Rj=1
                for bb in B:Rj*=labels[rows.index(bb)]
                zJ=wedge(wJ,v,r-1);assert all(a%Rj==0 for a in zJ)
                if any(zJ):
                    nonzero=True
                    assert Rj**2<=norm2(wJ.values())*norm2(v)
                    assert Rj**2*factorial(d)**2<=norm2(wJ.values())*M*(4*(n+k))**(2*d)
                deletions+=1
            assert nonzero
            # A two-vector wedge/Gram identity, including dependent projections.
            u=[rng.randrange(-3,4) for _ in range(M)];v2=[rng.randrange(-3,4) for _ in range(M)]
            zu=wedge(w,u,r)
            wu={J:a for J,a in zip(combinations(range(M),r+1),zu)}
            z2=wedge(wu,v2,r+1)
            U=P*Matrix.hstack(Matrix(u),Matrix(v2))
            assert norm2(z2)==w2*(U.T*U).det()
            projections+=1;cases+=1
    return cases,divisibilities,deletions,projections


def budget_checks():
    count=0
    for c in (F(1,4),F(1,2)):
        for eta in (F(1,4),F(1,10),F(1,25),F(1,50)):
            for k in (10**5,10**6,10**7,10**8):
                d=int(c*k*(1-eta/8));M=(d+1)*(d+2)//2
                q=int((1-eta/8)*M);K=-(-64*k*eta.denominator//eta.numerator)
                b=k.bit_length();u=k//(4096*b)
                lower=(M-q)*K-3*k*q-u*4*k*k*b
                assert lower>=F(9,2)*k*M
                assert F(lower,K+2)>=eta*M/16
                count+=1
    return count


def capacity_checks():
    count=0
    for c,p,ks in ((F(1,4),11,(44,88,132)),(F(1,2),5,(10,30,50,70))):
        for k in ks:
            cells=[(i,j) for i in range(1,k+1) for j in range(1,k+1) if (i+2*j)%p==0]
            z=F(p,k+p)
            assert len(cells)==k*k//p
            for f in (lambda i,j:i,lambda i,j:j,lambda i,j:i-j,lambda i,j:i+j):
                mass={}
                for i,j in cells:mass[f(i,j)]=mass.get(f(i,j),0)+z
                assert max(mass.values())<=1
            assert len(cells)*z==F(k*k,k+p)
            assert len(cells)*z*z==F(p*k*k,(k+p)**2)
            count+=1
    return count


if __name__=='__main__':
    print('lattice cases, wedge coordinates, deletions, projection identities:',lattice_checks())
    print('dimension-budget cases:',budget_checks())
    print('capacity-model cases:',capacity_checks())
