"""Exact tests for scaled Frobenius pairing and degree-sensitive Smith bounds.
Uses SymPy 1.14 or compatible. Local points are not global solutions.
"""
from math import factorial, comb, prod, lcm, gcd
from random import Random
from fractions import Fraction
from sympy import Matrix, ZZ
from sympy.matrices.normalforms import smith_normal_form
rng=Random(686)

def mul(a,b,L,M=None):
    out=[0]*L
    for i,x in enumerate(a[:L]):
        for j,y in enumerate(b[:L-i]):out[i+j]+=x*y
    return out if M is None else [v%M for v in out]

def scale(a,x):return [x*v for v in a]
def add(a,b):return [x+y for x,y in zip(a,b)]
def shift(a,x):
    b=a.copy();b[0]+=x;return b

def branch(k,i,M,mult,L,mod=None):
    lam=mult*factorial(k)//prod(j-i for j in range(k) if j!=i)
    U=[0]*L
    for s in range(1,L):
        f=U.copy()
        for j in range(k):
            if i!=j:f=mul(f,shift(scale(U,M//(j-i)),1),L,mod)
        U[s]=(lam if s==1 else 0)-f[s]
        if mod:U[s]%=mod
    return U

def binom_series(i,M,U,r,L):
    out=[0]*L
    for h in range(r+1):
        if h==0:term=[1]+[0]*(L-1)
        else:
            term=scale(U,-M//h)
            for j in range(1,h):term=mul(term,shift(scale(U,-M//j),-1),L)
        out=add(out,scale(term,comb(i,r-h) if i>=r-h else 0))
    return out

def inv_unit(a,L):
    assert abs(a[0])==1
    out=[a[0]]+[0]*(L-1)
    for h in range(1,L):out[h]=-a[0]*sum(a[j]*out[h-j] for j in range(1,h+1))
    assert mul(a,out,L)==[1]+[0]*(L-1)
    return out

def derivative_unit(k,i,M,U,L):
    # F'(-i+MU)/F'(-i) = derivative in U of U prod(1+MU/(l-i)).
    coeff=[1]
    for j in range(k):
        if j==i:continue
        b=[0]*(len(coeff)+1)
        for h,c in enumerate(coeff):b[h]+=c;b[h+1]+=c*(M//(j-i))
        coeff=b
    out=[0]*L;power=[1]+[0]*(L-1)
    for h,c in enumerate(coeff):
        out=add(out,scale(power,(h+1)*c));power=mul(power,U,L)
    return out

def grid(k,L):
    M=lcm(*range(1,k+1));cells=[(i,j) for i in range(k) for j in range(k)];n=k*k
    U=[branch(k,i,M,4,L) for i in range(k)];V=[branch(k,j,M,1,L) for j in range(k)]
    X=[[binom_series(i,M,U[i],r,L) for r in range(k)] for i in range(k)]
    Y=[[binom_series(j,M,V[j],s,L) for s in range(k)] for j in range(k)]
    E=[[[0]*n for _ in range(n)] for _ in range(L)]
    for z,(i,j) in enumerate(cells):
        for col,(r,s) in enumerate(cells):
            for h,c in enumerate(mul(X[i][r],Y[j][s],L)):E[h][z][col]=c
    E=list(map(Matrix,E));B=[E[0].inv()]
    for h in range(1,L):B.append(-B[0]*sum((E[j]*B[h-j] for j in range(1,h+1)),Matrix.zeros(n,n)))
    assert all(x.q==1 for A in B for x in A)
    # layer order in both input and output
    mat=Matrix.vstack(*(Matrix.hstack(*(E[h-v] if v<=h else Matrix.zeros(n,n) for v in range(L))) for h in range(L)))
    top_row=[]
    for h in range(L):top_row+=list(B[L-1-h][n-1,:])
    residues=[];weights=[]
    for i,j in cells:
        b=(-1)**(i+j)*comb(k-1,i)*comb(k-1,j)
        eta=scale(inv_unit(mul(derivative_unit(k,i,M,U[i],L),derivative_unit(k,j,M,V[j],L),L),L),b)
        assert M*M%abs(b)==0
        weights.append(eta)
    for h in range(L):residues.extend(w[L-1-h] for w in weights)
    assert top_row==residues
    degrees=[r+s+v*k for v in range(L) for r,s in cells]
    return M,cells,mat,degrees,weights

def snf(A):
    if not A.rows or not A.cols:return 0,1
    S=smith_normal_form(A,domain=ZZ);f=[abs(int(S[i,i])) for i in range(min(S.shape)) if S[i,i]]
    return len(f),f[-1] if f else 1

def vp(n,p):
    if not n:return 1000000
    a=0;n=abs(int(n))
    while n%p==0:n//=p;a+=1
    return a

def diffs(a):
    b=[]
    while a:b.append(a[0]);a=[y-x for x,y in zip(a,a[1:])]
    return b

def coeffs(I):
    a=[1]
    for i in I:
        b=[0]*(len(a)+1)
        for j,c in enumerate(a):b[j]+=c;b[j+1]+=i*c
        a=b
    return a

def ctop(k,g):
    r=len(g)-1;v=[Fraction(1)]+[Fraction(0)]*(r-1)
    for _ in range(k):
        lead=v[-1];v=[Fraction(0)]+v[:-1]
        v=[x-lead*g[r-i] for i,x in enumerate(v)]
    assert all(x==0 for x in v[1:]);return v[0]

counts=dict(pairing=0,dual_smith=0,projection_bounds=0,exact_lift=0,nonlift=0,assigned_linear=0,other_linear=0,unassigned_linear=0)
for k in range(2,4):
    for L in (2,3):
        M,cells,E,degree,weights=grid(k,L);n=k*k;top=(L+1)*k-2
        counts['pairing']+=1
        for _ in range(4):
            S=set(rng.sample(range(n),rng.randint(1,n)));O=set(range(n))-S;d=rng.randrange(top+1);e=top-d-1
            A=E.extract([h*n+z for h in range(L) for z in sorted(S)],[j for j,v in enumerate(degree) if v<=d]);B=E.extract([h*n+z for h in range(L) for z in sorted(O)],[j for j,v in enumerate(degree) if v<=e])
            ra,a=snf(A);rb,b=snf(B)
            assert (M*M*a)%b==0 and (M*M*b)%a==0
            counts['dual_smith']+=1
        for r in range(1,k):
            for typ in range(5):
                if typ==0:I=[list(range(r)) for j in range(k)] # constant row pattern, c0=0
                elif typ==1:I=[list((j+h)%k for h in range(r)) for j in range(k)]
                else:I=[rng.sample(range(k),r) for j in range(k)]
                O={i*k+j for j in range(k) for i in I[j]};S=set(range(n))-O;d=top-r-1
                A=E.extract([h*n+z for h in range(L) for z in sorted(S)],[j for j,v in enumerate(degree) if v<=d]);ra,a=snf(A)
                assert ra==L*len(S)
                seq=[coeffs(row) for row in I];witness=0
                for h in range(1,r+1):
                    for j in range(k-h-1):
                        delta=diffs([row[h] for row in seq[j:j+h+2]])[-1]
                        if delta:witness=delta;break
                    if witness:break
                if witness:
                    assert abs(witness)<=(2*(k-1))**r
                    assert (M*M*factorial(k-1)**2*abs(witness))%a==0
                    counts['nonlift']+=1
                else:
                    g=[Fraction(1)]+[Fraction((-1)**h*diffs([row[h] for row in seq[:h+1]])[-1],factorial(h)) for h in range(1,r+1)]
                    c=ctop(k,g);assert c in (-1,0,1)
                    assert (M**3*factorial(k-1)**3*factorial(k)*int(abs(4-c)))%a==0
                    counts['exact_lift']+=1
                counts['projection_bounds']+=1

# Check the degree-one point-dependent factors locally. Precision is only
# used for local evaluation; all Smith forms are exact on integer lifts.
for _ in range(80):
    k=rng.randrange(2,10);M=lcm(*range(1,k+1));p=rng.choice([2,3,5,7,11]);c=vp(M,p);t=rng.randrange(1,5);b=rng.randrange(1,4);mod=p**50;w0=p**b*rng.choice([a for a in range(1,8) if a%p]);i,j=rng.randrange(k),rng.randrange(k)
    u=branch(k,i,M,4,50,mod);v=branch(k,j,M,1,50,mod)
    m=(-i+M*sum(a*pow(w0,h,mod) for h,a in enumerate(u)))%mod;n=(-j+M*sum(a*pow(w0,h,mod) for h,a in enumerate(v)))%mod
    series=shift(scale(branch(k,j,M,1,t,mod),M),-j-n)
    E=Matrix(t,t,lambda x,y:series[x-y] if x>=y else 0);S=smith_normal_form(E,domain=ZZ);es=sorted(vp(S[h,h],p) for h in range(t));a=c+vp(factorial(k)//(factorial(j)*factorial(k-1-j)),p)
    assert es==[a]*(t-1)+[a+t*b] and a<=3*c
    counts['assigned_linear']+=1
    for ii,jj in rng.sample([(ii,jj) for ii in range(k) for jj in range(k) if (ii,jj)!=(i,j)],min(3,k*k-1)):
        if jj!=j:series=shift(scale(branch(k,jj,M,1,t,mod),M),-jj-n)
        else:series=shift(scale(branch(k,ii,M,4,t,mod),M),-ii-m)
        a=vp(series[0],p);assert a<=c and all(vp(x,p)>=a for x in series)
        counts['other_linear']+=1
    for _ in range(4):
        nn=rng.randrange(1,3000)
        if vp(comb(nn+k-1,k),p)>c:continue
        jj=rng.randrange(k);series=shift(scale(branch(k,jj,M,1,t,mod),M),-jj-nn);a=vp(series[0],p)
        assert a<=3*c and all(vp(x,p)>=a for x in series)
        counts['unassigned_linear']+=1
counts['larger_complement']=0
for k in range(4,8):
    for L in (2,3):
        M,cells,E,degree,weights=grid(k,L);n=k*k
        counts['pairing']+=1
        for r in range(1,min(k,4)):
            for typ in range(6):
                if typ==0:I=[list(range(r)) for j in range(k)]
                elif typ==1 and r==1:I=[[j] for j in range(k)]
                elif typ==2 and r==1:I=[[k-1-j] for j in range(k)]
                else:I=[rng.sample(range(k),r) for j in range(k)]
                O={i*k+j for j in range(k) for i in I[j]}
                A=E.extract([h*n+z for h in range(2) for z in sorted(O)],[j for j,v in enumerate(degree) if v<=r]);ra,a=snf(A)
                assert ra==A.cols
                seq=[coeffs(row) for row in I];witness=0
                for h in range(1,r+1):
                    for j in range(k-h-1):
                        delta=diffs([row[h] for row in seq[j:j+h+2]])[-1]
                        if delta:witness=delta;break
                    if witness:break
                if witness:
                    assert (factorial(k-1)**2*abs(witness))%a==0
                else:
                    g=[Fraction(1)]+[Fraction((-1)**h*diffs([row[h] for row in seq[:h+1]])[-1],factorial(h)) for h in range(1,r+1)]
                    c=ctop(k,g);assert c in (-1,0,1)
                    assert (M*factorial(k-1)**3*factorial(k)*int(abs(4-c)))%a==0
                counts['larger_complement']+=1
for k,v in counts.items():print(k,v)
