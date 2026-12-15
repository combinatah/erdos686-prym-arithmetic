"""Exact checks of finite ingredients. Standard Python only."""
from fractions import Fraction as F
from itertools import product
from math import isqrt


def need(ok):
    if not ok:
        raise ArithmeticError("check failed")


def identities():
    # The first identity has bidegree at most (4,2) in (u,t).
    # The second has bidegree at most (6,2). Use a determining grid.
    for u,t in product([F(i,7) for i in range(7)], [F(j,3) for j in range(3)]):
        l = 1-t
        A = (1-u)/3
        B = (1-u)*(3-7*u)/15
        G = (1-u)*(3-18*u+31*u*u)/21
        d2 = B*(1+l)/2-l*A*A
        d3 = G*(1+l+l*l)/3-B*l*l*A-A*l*(d2+t*A*A/2)
        b = d2-t*A*A/4
        c = d3-t*A*d2/2+t*t*A**3/24
        need(b==F(4,45)-t/60-4*u/9+t*u/6+16*u*u/45-3*t*u*u/20)
        need(42525*(2*b*b-A*c)==(1-u)**2*(
            (1-t)*(12+1524*u-6288*u*u)+t*t*(-17+781*u-2852*u*u)))
    for k in range(5,51):
        offsets=range(1-k,k,2)
        need(21*sum(v**6 for v in offsets)==k*(k*k-1)*(3*k**4-18*k*k+31))
    print("Taylor identities passed on a 7 by 3 determining grid and 46 sixth moments passed.")


def margins():
    need(F(3,2)*(F(19,100)+F(16,34))<1)
    need(F(2,15)+F(1,54)+F(1,30)+F(1,648)<F(19,100))
    K=1024
    u=F(1,K**2)
    t=F(3,K)
    bound = (1-u)**3*((1-t)*12-17*t*t)/(3*42525)
    need(bound>F(8,10**5))
    e2,e3=F(24,10**6),F(62,10**6)
    for j,e in [(2,e2),(3,e3)]:
        need(2**j*((1-2*u)**(-j-1)-1)<e)
    need((F(19,100)+F(1,8))*e2+e3/4+2*e2*e3<F(3,10**5))
    need(F(21,K**7)+F(40*2**21,K**4)/(1-2*u)<F(1,2))
    need(32*10**10<K**9)
    print("Tail, determinant, truncation and inverse bounds passed.")


def prime_checks():
    # Compare direct divisibility with a one-step floor difference.
    count=0
    for k in range(2,65):
        primes=[p for p in range(2*k+1,3*k+1)
                if all(p%q for q in range(2,isqrt(p)+1))]
        for p in primes:
            for n in range(p):
                need(((n+k)//p-n//p)==int(any((n+i)%p==0 for i in range(1,k+1))))
                count+=1
    print("Prime interval membership checks",count)
    # Deterministic illustrations of two-sided separation only.
    for k in (1024,4096,16384):
        ps=[p for p in range(2*k+1,3*k+1)
            if all(p%q for q in range(2,isqrt(p)+1))]
        values=[]
        for n in (k*k//3,k*k, k**4+1,k**8+17):
            for d in (k,k+1,2*k,5*k//2,10*k,k**2+1,n):
                m=n+d
                counts=[((x+k)//p-x//p,(y+k)//p-y//p)
                        for p in ps for x,y in [(n,m)]]
                values.append(min(counts.count((0,1)),counts.count((1,0))))
        print("k",k,"primes",len(ps),"minimum one-sided count over 28 examples",min(values))


if __name__=='__main__':
    identities()
    margins()
    prime_checks()
