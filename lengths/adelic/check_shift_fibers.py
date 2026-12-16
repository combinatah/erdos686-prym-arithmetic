"""Constituent checks for weighted signature fibers; no global ratio-four solutions."""
from math import comb, prod, gcd
from collections import Counter
from random import Random
rng=Random(686); counts=Counter()
def vp(n,p):
    if not n: return float('inf')
    n=abs(n); e=0
    while n%p==0: n//=p; e+=1
    return e
def primes(n):
    s=bytearray(b'\1')*(n+1); s[:2]=b'\0\0'
    for i in range(2,int(n**.5)+1):
        if s[i]: s[i*i::i]=b'\0'*((n-i*i)//i+1)
    return [i for i in range(2,n+1) if s[i]]
ps=primes(10000)
def B(k,i): return (-1)**i*comb(k-1,i)
def F(k,x): return prod(x+j for j in range(k))
def uv(k,a,x):
    if a>=0: return prod(x+k+r for r in range(a)),prod(x+r for r in range(a))
    return prod(x-r for r in range(1,1-a)),prod(x+k-r for r in range(1,1-a))
def P(k,a,b,x,y):
    u,v=uv(k,a,x); w,z=uv(k,b,y); q,r=divmod(u*z-v*w,k); assert r==0; return q
# Verify short-difference quotient identity, and exact product form of weighted collision bound.
for k in range(3,51):
    vals=[B(k,i) for i in range(k)]
    for a in range(1,k):
        for i in range(a,k):
            D=(-1)**a*comb(i,a)-comb(k-1-i+a,a)
            assert ((vals[i]-vals[i-a])==0)==(D==0)
            assert abs(D)<=2*comb(k-1,a)
            # B_i/B_(i-a) is inverse of the derivative ratio
            assert vals[i-a]*comb(k-1-i+a,a)==(-1)**a*vals[i]*comb(i,a)
            counts['binomial_differences']+=1
    # A finite sample of primes with assigned exponents; exact product inequality, no logs.
    supply=[(p,rng.randint(1,2)) for p in ps if k<p<=5*k]
    for d in set([1,2,3,k//2,k]):
        if not 1<=d<=k:continue
        rhs=1; lhs=1
        for a in range(1,d):
            for i in range(a,k):
                D=(-1)**a*comb(i,a)-comb(k-1-i+a,a)
                if D:rhs*=D*D
        for p,e in supply:
            q=p**e
            C=sum(2 for a in range(1,d) for i in range(a,k) if vals[i]!=vals[i-a] and (vals[i]-vals[i-a])%q==0)
            lhs*=q**C
        assert rhs%lhs==0
        counts['weighted_collision_products']+=1
# Cauchy fiber bound in arbitrary index intervals, exact modular counting.
for _ in range(2500):
    k=rng.randint(3,100); p=rng.choice([p for p in ps if k<p<=10*k]); q=p**rng.randint(1,2)
    vals=[B(k,i) for i in range(k)]; d=rng.randint(1,k)
    l1=rng.randint(1,d);l2=rng.randint(1,d); a=rng.randint(0,k-l1);b=rng.randint(0,k-l2)
    I=range(a,a+l1);J=range(b,b+l2)
    r=vals[rng.randrange(k)]*pow(vals[rng.randrange(k)],-1,q)%q
    x=Counter(vals[i]%q for i in I);y=Counter(vals[i]%q for i in J)
    count=sum(n*y.get(r*v%q,0) for v,n in x.items())
    assert count==sum((vals[j]-r*vals[i])%q==0 for i in I for j in J)
    C=sum(2 for a in range(1,d) for i in range(a,k) if vals[i]!=vals[i-a] and (vals[i]-vals[i-a])%q==0)
    kap=1 if k%2==0 else 2
    assert count*count<=sum(n*n for n in x.values())*sum(n*n for n in y.values())<=(kap*d+C)**2
    counts['window_fiber_checks']+=1
# For all two-step retained cells, lift local data to precision 3e, then compare.
# Prime cutoff is larger than 5k^2; primes may be reused for separate controls.
for _ in range(3000):
    k=rng.randint(3,35);p=next(p for p in ps if p>5*k*k);e=rng.randint(1,2);q=p**e
    i,j=rng.randrange(k),rng.randrange(k); n=q*(1+p*rng.randrange(1,6))-j
    m=(-i)%p; mod=p
    for t in range(1,3*e):
        der=sum(prod(m+s for s in range(k) if s!=v) for v in range(k))
        digit=(-(F(k,m)-4*F(k,n))//mod*pow(der,-1,p))%p
        m+=mod*digit;mod*=p
    m+=mod
    assert vp(F(k,m),p)==vp(F(k,n),p)==e
    assert (F(k,m)-4*F(k,n))%q**3==0
    for a in range(-2,3):
        for b in range(-2,3):
            if not (a or b) or not(0<=i-a<k and 0<=j-b<k):continue
            z=P(k,a,b,m,n)
            assert vp(z,p)<=e
            shifted=F(k,m+a)-4*F(k,n+b)
            assert vp(shifted,p)==e+vp(z,p)
            assert shifted%q**3!=0
            counts['third_order_isolation']+=1
print(dict(counts))
