"""Integer tests for row-Hermite spectral bounds; no global ratio-four solution assumed."""
from math import factorial, lcm, prod, comb, log2
from random import Random
from collections import Counter
rng=Random(686)
C=Counter()

def vp(x,p):
    if not x:return float('inf')
    x=abs(x); a=0
    while x%p==0:x//=p;a+=1
    return a

def mul(a,b,L):
    c=[0]*L
    for i,x in enumerate(a[:L]):
        if x:
            for j,y in enumerate(b[:L-i]): c[i+j]+=x*y
    return c

def scale(a,c):return [c*x for x in a]
def shift(a,c):b=a.copy();b[0]+=c;return b

def branch(k,i,M,mult,L):
    lam=mult*factorial(k)//prod(j-i for j in range(k) if j!=i)
    U=[0]*L
    for n in range(1,L):
        P=U.copy()
        for j in range(k):
            if j!=i:P=mul(P,shift(scale(U,M//(j-i)),1),L)
        U[n]=(lam if n==1 else 0)-P[n]
    P=U.copy()
    for j in range(k):
        if j!=i:P=mul(P,shift(scale(U,M//(j-i)),1),L)
    assert P==([0,lam]+[0]*(L-2) if L>1 else [0])
    return shift(scale(U,M),-i)

def binom_series(x,r,L):
    f=[1]+[0]*(L-1)
    for j in range(r): f=mul(f,shift(scale(x,-1),-j),L)
    d=factorial(r);assert all(a%d==0 for a in f)
    return [a//d for a in f]

def matrix(k,e,L,mask,r=None):
    M=lcm(*range(1,k+1));r=k if r is None else r
    X=[[binom_series(branch(k,i,M,4,L),a,L) for a in range(r)] for i in range(k)]
    Y=[[binom_series(branch(k,j,M,1,L),b,L) for b in range(k)] for j in range(k)]
    mons=[(a,b,v) for a in range(r) for b in range(k) for v in range(L) if a+b+k*v<=e]
    rows=[]
    for i,j in sorted(mask):
        cols=[]
        for a,b,v in mons:cols.append([0]*v+mul(X[i][a],Y[j][b],L)[:L-v])
        rows.extend(zip(*cols))
    return list(map(list,rows)),mons

def smith_p(A,p,prec):
    mod=p**prec; A=[[x%mod for x in row] for row in A];m=len(A);n=len(A[0]);out=[]
    for j in range(min(m,n)):
        best=prec;pivot=None
        for i in range(j,m):
            for c in range(j,n):
                if A[i][c]:
                    v=vp(A[i][c],p)
                    if v<best:best=v;pivot=(i,c)
                    if not best:break
            if not best:break
        if pivot is None:break
        i,c=pivot;A[i],A[j]=A[j],A[i]
        if c!=j:
            for row in A:row[j],row[c]=row[c],row[j]
        out.append(best);D=p**best;mod1=mod//D;u=A[j];inv=pow(u[j]//D,-1,mod1)
        for i in range(j+1,m):
            a=A[i][j]
            if not a:continue
            assert a%D==0
            h=a//D*inv%mod1;A[i][j]=0
            for c in range(j+1,n):A[i][c]=(A[i][c]-h*u[c])%mod
    return out

# A row set J and an X-degree limit r with at least r cells per row.
# Check restricted exponents and interlacing in the full projection.
for k in range(2,9):
    M=lcm(*range(1,k+1));D=factorial(k-1)
    for typ in range(6):
        e=rng.randint(k-1,2*k+1)
        r=k if typ<2 else rng.randint(1,k)
        s=rng.randint(max(1,k//2),k)
        J=rng.sample(range(k),s)
        ell=e//s+1
        L=ell+rng.randrange(2)
        mask={(i,j) for j in J for i in rng.sample(range(k),r)}
        for i in range(k):
            for j in range(k):
                if rng.randrange(5)==0:mask.add((i,j))
        A,mons=matrix(k,e,L,mask)
        cols=[i for i,(a,b,v) in enumerate(mons) if a<r]
        R=len(cols);sub=[[row[i] for i in cols] for row in A]
        for p in (2,3,5,7,11):
            B=(ell+1)*vp(D,p)+4*(ell-1)*vp(M,p)
            E=smith_p(sub,p,int(B)+1)
            assert len(E)==R and max(E)<=B,(k,e,L,r,s,p,E,B)
            # With precision B+1, counted factors have valuation at most B.
            EF=smith_p(A,p,int(B)+1)
            assert len(EF)>=R
            C['restricted_prime_tests']+=1;C['interlacing_tests']+=1
            if r==k:C['largest_factor_tests']+=1
        # Every entry satisfies the explicit coefficient majorant.
        lam=4*k*2**(k-1);invR=8*k*M*M*lam
        for rowno,row in enumerate(A):
            n=rowno%L
            assert all(abs(x)<=3**(2*k+2)*invR**n for x in row)
        C['majorant_matrix_tests']+=1

# Arbitrary masks with positive omitted-grid margin; select r by row counts.
for k in range(3,9):
    M=lcm(*range(1,k+1));D=factorial(k-1)
    for _ in range(5):
        e=rng.randint(k,2*k);L=rng.randint(3,5)
        need=k*e//L
        if need+1>k*k:continue
        O=set(rng.sample([(i,j) for i in range(k) for j in range(k)],rng.randint(need+1,k*k)))
        h=len(O)-need;r=max(1,(h-1)//(2*k)+1)
        J=[j for j in range(k) if sum((i,j) in O for i in range(k))>=r]
        s=len(J);assert s*L>e
        ell=e//s+1;assert ell<=L
        # Shortest injective truncation, by Bezout.
        t=k*e//len(O)+1;assert t<=L and t*k>e
        A,mons=matrix(k,e,L,O);T,mons2=matrix(k,e,t,O)
        assert mons==mons2
        # Modulo p>k the whole short matrix is injective.
        p=11;assert len(smith_p(T,p,1))==len(mons)
        cols=[i for i,(a,b,v) in enumerate(mons) if a<r];R=len(cols)
        assert R*k>=r*len(mons)
        for p in (2,3,5):
            B=(ell+1)*vp(D,p)+4*(ell-1)*vp(M,p)
            E=smith_p([[row[i] for i in cols] for row in A],p,int(B)+1)
            assert len(E)==R
            assert len(smith_p(A,p,int(B)+1))>=R
            C['margin_prime_tests']+=1
        C['margin_masks']+=1;C['short_truncation_tests']+=1
print(dict(C))
