from fractions import Fraction
from math import prod
from random import Random
from sympy import Matrix, ZZ
from sympy.matrices.normalforms import smith_normal_form

rng = Random(686)

def vp(x,p):
    x=Fraction(x)
    if not x: return float('inf')
    def v(n):
        n=abs(n); a=0
        while n%p==0: n//=p; a+=1
        return a
    return v(x.numerator)-v(x.denominator)

def poly(roots):
    a=[1]
    for r in roots:
        b=[0]*(len(a)+1)
        for j,c in enumerate(a): b[j]-=r*c; b[j+1]+=c
        a=b
    return a

def toeplitz(g,t):
    return Matrix(t,t,lambda i,j:g[i-j] if 0<=i-j<len(g) else 0)

def sm_exp(A,p):
    S=smith_normal_form(A,domain=ZZ)
    return [vp(int(S[i,i]),p) for i in range(min(A.shape))]

counts={'toeplitz':0,'unique_maximum':0,'tied_maximum':0,'singleton':0,'empty':0,'selector_blocks':0,'selector_off_diagonal':0}
for _ in range(1200):
    p=rng.choice([3,5,7,11,13,17]); t=rng.randint(1,8)
    roots=[p**rng.randint(1,4)*rng.choice([x for x in range(-12,13) if x%p]) for _ in range(rng.randrange(0,8))]
    g=poly(roots); A=toeplitz(g,t); e=sm_exp(A,p)
    inv=[Fraction(1,g[0])]
    for j in range(1,t): inv.append(-sum(g[i]*inv[j-i] for i in range(1,min(j+1,len(g))))/g[0])
    assert e[-1]==max(0,*[-vp(c,p) for c in inv])
    assert sum(e)==t*sum(vp(u,p) for u in roots)
    assert sum(x>0 for x in e)==min(t,len(roots))
    if roots:
        B=max(vp(u,p) for u in roots); S=sum(vp(u,p) for u in roots); r=sum(vp(u,p)==B for u in roots)
        assert S+max(0,t-r)*B<=e[-1]<=S+(t-1)*B
        if r==1:
            assert e[-1]==S+(t-1)*B
            counts['unique_maximum']+=1
        else: counts['tied_maximum']+=1
        if len(roots)==1:
            assert e==[0]*(t-1)+[t*B]
            counts['singleton']+=1
    else:
        assert e==[0]*t
        counts['empty']+=1
    counts['toeplitz']+=1

# Exact modular series tests for the explicit selector construction.
# Residual points here are finite-precision local points, not global solutions.
def mul(a,b,L,M):
    c=[0]*L
    for i,x in enumerate(a[:L]):
        for j,y in enumerate(b[:L-i]): c[i+j]=(c[i+j]+x*y)%M
    return c

def power(a,h,L,M):
    r=[1]+[0]*(L-1)
    for _ in range(h): r=mul(r,a,L,M)
    return r

def shift(a,c,M):
    b=a.copy(); b[0]=(b[0]+c)%M; return b

def Fseries(k,x,L,M):
    r=[1]+[0]*(L-1)
    for i in range(k): r=mul(r,shift(x,i,M),L,M)
    return r

def local_x(k,i,j,L,M):
    x=[-i%M]+[0]*(L-1); y=[-j%M,1]+[0]*(L-2)
    fy=Fseries(k,y,L,M); c=prod(l-i for l in range(k) if l!=i)
    for h in range(1,L):
        x[h]=(4*fy[h]-Fseries(k,x,L,M)[h])*pow(c,-1,M)%M
    assert all((u-4*v)%M==0 for u,v in zip(Fseries(k,x,L,M),fy))
    return x,y

def lift_x(k,i,n,p,M):
    m=-i%p; mod=p; target=4*prod(n+l for l in range(k)); c=prod(l-i for l in range(k) if l!=i)
    while mod<M:
        nextmod=mod*p; m=(m+mod*(((target-prod(m+l for l in range(k)))//mod)*pow(c,-1,p)%p))%nextmod
        mod=nextmod
    assert (prod(m+l for l in range(k))-target)%M==0
    return m

for _ in range(100):
    k=rng.randint(2,5); p=next(p for p in [7,11,13,17] if p>k); M=p**40
    a=rng.randint(0,2); t=rng.randint(1,4); L=a+t
    # L=1 needs a two-term y series internally, so use precision max(2,L).
    L=max(2,L)
    cells=rng.sample([(i,j) for i in range(k) for j in range(k)],rng.randint(1,min(5,k*k)))
    pts=[]
    for _ in range(rng.randint(0,5)):
        i,j=rng.choice(cells); u=p**rng.randint(1,3)*rng.randint(1,p-1); n=-j+u
        m=lift_x(k,i,n,p,M); pts.append((i,j,m,n))
    series={z:local_x(k,*z,L,M) for z in cells}
    for z in cells:
        i,j=z; roots=[n+j for ii,jj,m,n in pts if (ii,jj)==z]; g=poly(roots)
        target_cols=[]
        for ell in range(t):
            for v in cells:
                x,y=series[v]; u=shift(y,j,M)
                f=power(u,a+ell,L,M)
                for l in range(k):
                    if l!=i: f=mul(f,power(shift(x,l,M),a+t,L,M),L,M)
                    if l!=j: f=mul(f,power(shift(y,l,M),a+t,L,M),L,M)
                for ii,jj,m,n in pts:
                    if (ii,jj)==z: factor=shift(y,-n,M)
                    elif ii!=i: factor=shift(x,-m,M)
                    else: factor=shift(y,-n,M)
                    f=mul(f,factor,L,M)
                if v==z:
                    assert not any(f[:a]); target_cols.append(f[a:a+t])
                else:
                    assert not any(f[:a+t]); counts['selector_off_diagonal']+=1
        A=Matrix(t,t,lambda r,c:target_cols[c][r]); expected=sm_exp(toeplitz(g,t),p)
        # entries computed modulo p^40; expected valuations are below 40.
        assert max(expected)<40
        assert sm_exp(A,p)==expected
        counts['selector_blocks']+=1

for key,value in counts.items(): print(key,value)
