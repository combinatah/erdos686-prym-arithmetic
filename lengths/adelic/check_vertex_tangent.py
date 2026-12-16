"""Exact constituent checks for clipped tangent congruences and degree-two identities.
Synthetic local data are NOT positive ratio-four solutions.
"""
from math import comb, lcm, gcd, prod
from fractions import Fraction as F
from random import Random
from collections import Counter
rng=Random(686); C=Counter()
def coeffs(k):return [(-1)**i*comb(k-1,i) for i in range(k)]
def harm(k):
    H=[F(0)]
    for i in range(1,k):H.append(H[-1]+F(1,i))
    return [H[k-1-i]-H[i] for i in range(k)]
def vp(x,p):
    x=F(x)
    if not x:return float('inf')
    def v(z):
        z=abs(z);r=0
        while z%p==0:z//=p;r+=1
        return r
    return v(x.numerator)-v(x.denominator)
# Exact nonzero second coefficient at every admissible rational tangent slope.
for k in range(2,101):
    lam=coeffs(k);S=harm(k);M=lcm(*range(1,k+1))
    assert all((M*z).denominator==1 for z in S)
    for i in range(k):
        for j in range(k):
            C['tangent_pairs']+=1
            z=F(4*lam[i],lam[j])
            if 1<z<4:
                a,b=z.numerator,z.denominator
                assert a*S[i]!=b*S[j]
                assert abs(a*S[i]-b*S[j])<=5*b*sum(F(1,t) for t in range(1,k))
                C['admissible_tangent_pairs']+=1
# Prime-adic scaled product expansions, including g not divisible by M globally.
for _ in range(1000):
    k=rng.randint(2,35);p=rng.choice([2,3,5,7,11,37,41]);e=rng.randint(1,5)
    M=lcm(*range(1,k+1));g=p**(vp(M,p)+e)*rng.randrange(1,20)
    z=F(g,M);ell=vp(z,p);i,j=[rng.randrange(k) for _ in range(2)]
    a,b=rng.randint(1,50),rng.randint(1,50);lam=coeffs(k);S=harm(k)
    U=prod(1+F(g*a,s-i) for s in range(k) if s!=i)
    V=prod(1+F(g*b,s-j) for s in range(k) if s!=j)
    E=lam[j]*a*U-4*lam[i]*b*V
    assert vp(E-(lam[j]*a-4*lam[i]*b),p)>=ell
    assert vp((U-V)/z-M*(a*S[i]-b*S[j]),p)>=ell
    C['first_congruence_checks']+=1;C['second_congruence_checks']+=1
# Every vertex's clipped residual: arbitrary independent blocks with equal
# aggregate valuations up to prescribed slack, checked prime by prime.
for _ in range(500):
    k=rng.randint(2,70);p=rng.choice([2,3,5,7,11,13,73]);h=vp(lcm(*range(1,k+1)),p)
    # Generate real residue-pattern low levels, then choose high levels so
    # aggregate valuations have difference delta=0 or 2 (for p=2 only).
    n=rng.randrange(1,10000);m=n+rng.randint(k,10000)
    aa=[min(h,vp(m+i,p)) for i in range(k)];bb=[min(h,vp(n+j,p)) for j in range(k)]
    assert abs(sum(aa)-sum(bb))<=h
    delta=rng.choice([0,2]) if p==2 else 0
    EA=max(0,delta+sum(bb)-sum(aa));EB=max(0,-delta+sum(aa)-sum(bb))
    # If high extension is nonzero it needs a position with low valuation h.
    # Such a position always exists for p^h<=k (also h=0).
    if EA:aa[aa.index(h)]+=EA
    if EB:bb[bb.index(h)]+=EB
    assert sum(aa)-sum(bb)==delta
    q=min(max(0,max(aa)-h),max(0,max(bb)-h))
    aa[aa.index(max(aa))]-=q;bb[bb.index(max(bb))]-=q
    assert max(aa)<=2*h+delta and max(bb)<=2*h
    C['residual_prime_controls']+=1
# CRT synthetic local configurations with two nontrivial coprime labels.
# The congruences hold exactly; the full consecutive-product equality is not assumed.
for _ in range(200):
    k=rng.randint(3,20);lam=coeffs(k);p,q=23,29
    u,v=p**rng.randint(1,2),q**rng.randint(1,2);r=rng.randint(1,20)
    i=rng.randrange(k);j1,j2=rng.sample(range(k),2);A=r*u*v
    # Row: choose n so both tangent congruences hold mod u²,v².
    a=(lam[j1]*A*pow(4*lam[i],-1,u*u)-j1)%(u*u)
    b=(lam[j2]*A*pow(4*lam[i],-1,v*v)-j2)%(v*v)
    n=a+u*u*((b-a)*pow(u*u,-1,v*v)%(v*v))+u*u*v*v
    B1,B2=n+j1,n+j2
    assert B1%u==0 and B2%v==0
    h1,rem=divmod(lam[j1]*A-4*lam[i]*B1,u*u);assert rem==0
    h2,rem=divmod(lam[j2]*A-4*lam[i]*B2,v*v);assert rem==0
    assert r*r*(lam[j1]*A-4*lam[i]*B1)*(lam[j2]*A-4*lam[i]*B2)==h1*h2*A*A
    C['row_quadratic_identities']+=1
    # Column analogue.
    j=rng.randrange(k);i1,i2=rng.sample(range(k),2);B=r*u*v
    a=(4*lam[i1]*B*pow(lam[j],-1,u*u)-i1)%(u*u)
    b=(4*lam[i2]*B*pow(lam[j],-1,v*v)-i2)%(v*v)
    m=a+u*u*((b-a)*pow(u*u,-1,v*v)%(v*v))+u*u*v*v
    A1,A2=m+i1,m+i2
    assert A1%u==0 and A2%v==0
    h1,rem=divmod(lam[j]*A1-4*lam[i1]*B,u*u);assert rem==0
    h2,rem=divmod(lam[j]*A2-4*lam[i2]*B,v*v);assert rem==0
    assert r*r*(lam[j]*A1-4*lam[i1]*B)*(lam[j]*A2-4*lam[i2]*B)==h1*h2*B*B
    C['column_quadratic_identities']+=1
print(dict(C))
