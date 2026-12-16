"""Exact finite-field tests of degree-sensitive projection after irreducibility.
No global ratio-four solution assumed. Python 3.10+, standard library.
"""
from random import Random
from math import prod,isqrt
from functools import lru_cache
rng=Random(686)
def prime(x):return x>=2 and all(x%d for d in range(2,isqrt(x)+1))
def mul(a,b,L,p):
    c=[0]*L
    for i,x in enumerate(a[:L]):
        if x:
            for j,y in enumerate(b[:L-i]):c[i+j]=(c[i+j]+x*y)%p
    return tuple(c)
def shift(a,c,p):return ((a[0]+c)%p,*a[1:])
def F(k,x,L,p):
    r=(1,)+(0,)*(L-1)
    for i in range(k):r=mul(r,shift(x,i,p),L,p)
    return r
@lru_cache(None)
def branch(k,i,j,L,p):
    x=[-i%p]+[0]*(L-1);y=(-j%p,1)+(0,)*(L-2);fy=F(k,y,L,p)
    inv=pow(prod(v-i for v in range(k) if v!=i)%p,-1,p)
    for h in range(1,L):x[h]=(4*fy[h]-F(k,x,L,p)[h])*inv%p
    assert F(k,x,L,p)==tuple(4*v%p for v in fy)
    return tuple(x),y

def rank(rows,p,n):
    rows=[list(r) for r in rows];s=0
    for j in range(n):
        q=next((i for i in range(s,len(rows)) if rows[i][j]%p),None)
        if q is None:continue
        rows[s],rows[q]=rows[q],rows[s];v=pow(rows[s][j],-1,p)
        rows[s]=[x*v%p for x in rows[s]]
        for i in range(s+1,len(rows)):
            a=rows[i][j]
            if a:rows[i]=[(x-a*y)%p for x,y in zip(rows[i],rows[s])]
        s+=1
        if s==len(rows):break
    return s

checks=forcing=margin=close_primes=offgrid=0
for k in range(4,9):
    cells=[(i,j) for i in range(k) for j in range(k)]
    p0=next(p for p in range(k+1,2*k+1) if prime(p))
    for p in (p0,19):
        for a,t in ((2,1),(3,1),(4,2)):
            L=a+t;top=(L+1)*k-2
            mons=sorted(((r,s) for r in range(k) for s in range(L*k)),key=lambda z:(sum(z),z))
            tab={}
            for i,j in cells:
                x,y=branch(k,i,j,L,p);one=(1,)+(0,)*(L-1);xp=[one];yp=[one]
                for _ in range(k-1):xp.append(mul(xp[-1],x,L,p))
                for _ in range(L*k-1):yp.append(mul(yp[-1],y,L,p))
                tab[i,j]=list(zip(*(mul(xp[r],yp[s],L,p) for r,s in mons)))
            for d in sorted({a*k-2,a*k-2-k//4}):
                e=top-d-1
                cap=(L*k*k-k*e-1)//L
                assert cap>=0
                for s in sorted({max(0,cap//2),cap}):
                    S=set(rng.sample(cells,s));O=set(cells)-S
                    assert L*len(O)>k*e and d+1<a*k
                    n=sum(sum(z)<=d for z in mons);q=sum(sum(z)<=e for z in mons)
                    A=[row[:n] for z in S for row in tab[z]]
                    B=[row[:q] for z in O for row in tab[z]]
                    assert rank(A,p,n)==L*s
                    assert rank(B,p,q)==q
                    checks+=1
                    if d==a*k-2:forcing+=1
                    else:margin+=1
                    if p==p0:close_primes+=1
                    # At an omitted grid point, degree d+1 can impose one
                    # additional value without compromising these contacts.
                    if O:
                        z=sorted(O)[0];m=sum(sum(v)<=d+1 for v in mons)
                        AA=[row[:m] for zz in S for row in tab[zz]]
                        assert rank(AA+[tab[z][0][:m]],p,m)==L*s+1
                        offgrid+=1
print('paired projection/injection tests',checks)
print('forcing boundary',forcing,'with extra degree margin',margin,'closest primes',close_primes)
print('additional omitted-point value tests',offgrid)
