from math import gcd, prod
from random import Random
rng = Random(686)
checks = 0
# exhaustive residue test of local normal form, including singular E
for q in (2, 3, 4, 5, 7, 8, 9, 11):
    for C in range(q):
        if gcd(C,q)!=1: continue
        for E in range(q):
            r=(-E*pow(C,-1,q))%q
            for U in range(q*q):
                for V in range(q*q):
                    assert ((U%q==V%q==0 and (C*V+E*U)%(q*q)==0) == (U%q==0 and (V-r*U)%(q*q)==0))
                    checks+=1
print('local residue equivalence:',checks)
# simultaneous CRT normal form with arbitrary coprime prime powers
for _ in range(1000):
    qs=(4,9,5); Q=prod(qs)
    js=[rng.randrange(30) for q in qs]; ds=[rng.randrange(-30,30) for q in qs]; rs=[rng.randrange(q) for q in qs]
    def crt(vals, mods):
        P=prod(mods)
        return sum(v*(P//m)*pow(P//m,-1,m) for v,m in zip(vals,mods))%P
    J=crt(js,[q*q for q in qs]); D=crt(ds,[q*q for q in qs]); R=crt(rs,qs)
    h=rng.randrange(-100,100); n=Q*rng.randrange(-100,100)-J*h; d=R*(n+J*h)+Q*Q*rng.randrange(-100,100)-D*h
    if rng.randrange(2): n+=rng.randrange(1,Q)
    lhs=all((n+j*h)%q==0 and (d+de*h-r*(n+j*h))%(q*q)==0 for q,j,de,r in zip(qs,js,ds,rs))
    rhs=(n+J*h)%Q==0 and (d+D*h-R*(n+J*h))%(Q*Q)==0
    assert lhs==rhs
print('global CRT checks: 1000')
# Verify modular tangent identity via exact polynomial products
for _ in range(2000):
    k=rng.randrange(2,30); i=rng.randrange(k); j=rng.randrange(k); q=rng.randrange(2,100); x=q*rng.randrange(-100,100); y=q*rng.randrange(-100,100)
    A=prod(x+r-i for r in range(k)); B=prod(y+r-j for r in range(k)); ci=prod(r-i for r in range(k) if r!=i); cj=prod(r-j for r in range(k) if r!=j)
    assert (A-4*B-ci*x+4*cj*y)%(q*q)==0
print('tangent identity checks: 2000')
