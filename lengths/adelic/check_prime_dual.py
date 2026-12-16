"""Exact rational controls of prime-size duality; numerical variance illustration.
No synthetic label system is asserted to be a ratio-four representation.
"""
from fractions import Fraction as Q
from random import Random
from math import log, fsum
from collections import Counter
rng = Random(686)
C = Counter()
for _ in range(3000):
    # Distinct increasing surrogate logarithms, with all > K.
    K = Q(rng.randint(1,20))
    a = [K + K*Q(i+1,100) for i in range(300)]
    x = K*Q(rng.randint(100,300),100)
    T = rng.randint(1,30)
    P = rng.randint(T, min(3*T,100))
    ps = rng.sample(range(len(a)),P)
    labs = [[ps[i]] for i in range(T)]
    for p in ps[T:]: labs[rng.randrange(T)].append(p)
    exps = {p:rng.randint(1,4) for p in ps}
    w = [sum(exps[p]*a[p] for p in lab) for lab in labs]
    S = sum(w); E = sum(z*z for z in w)
    supply = x*S - sum(v*(x-v) for v in a if v<x)
    omission = sum(v*(x-v) for i,v in enumerate(a) if v<x and i not in ps)
    outside = sum(a[i]*(a[i]-x) for i in ps if a[i]>x)
    defect = Q(0); mult = sum(exps.values())
    for lab,z in zip(labs,w):
        u = sum(a[p] for p in lab); v = z-u
        cross = 2*sum(a[p]*a[q] for i,p in enumerate(lab) for q in lab[i+1:])
        assert z*(z-x)-sum(a[p]*(a[p]-x) for p in lab)==cross+v*(2*u+v-x)
        assert cross>=2*(len(lab)-1)*K*K
        assert v*(2*u+v-x)>=(3*K-x)*v
        defect += cross+v*(2*u+v-x)
        C['cell_identity']+=1
    assert E-supply==omission+outside+defect>=0
    assert defect>=min(2*K*K,(3*K-x)*K)*(mult-T)
    C['dual_defect']+=1
    # Optimize the piecewise-linear dual on an artificial mass budget.
    t=rng.randint(1,180); theta=sum(a[:t]); rho=a[t]*Q(rng.randrange(100),100)
    ss=theta+rho; optimum=sum(v*v for v in a[:t])+a[t]*rho
    assert a[t]*ss-sum(v*(a[t]-v) for v in a if v<a[t])==optimum
    for xx in (a[t], a[t-1], a[t+1], x, Q(0)):
        assert xx*ss-sum(v*(xx-v) for v in a if v<xx)<=optimum
        C['dual_optimization']+=1
print(dict(C))
# Numeric illustration only: actual prime logarithms and population variance.
def primes(n):
    s=bytearray(b'\1')*(n+1); s[:2]=b'\0\0'
    for i in range(2,int(n**.5)+1):
        if s[i]: s[i*i::i]=b'\0'*((n-i*i)//i+1)
    return [i for i in range(2,n+1) if s[i]]
ps=primes(4_000_000)
for k in (50,100,200,500,1000):
    t=k*k//8; b=[p for p in ps if p>k][:t]; assert len(b)==t
    z=list(map(log,b)); mean=fsum(z)/t
    variance=fsum((v-mean)**2 for v in z)/t
    print(f'k={k}, t={t}, actual-prime log variance={variance:.8f}')
# Exact CRT count inequality on ordinary intervals: no ratio-four equation.
from math import comb, prod
from itertools import combinations
for _ in range(160):
    k=rng.randint(2,8); pool=[p for p in ps if p>k][:8]
    r=rng.randint(1,2); M=len(pool); h=rng.randint(r,M)
    N=rng.randint(max(pool)**r, max(pool)**r+2000)
    hits=[sum(any((n+j)%p==0 for j in range(k)) for p in pool) for n in range(1,N+1)]
    count=sum(z>=h for z in hits)
    lhs=count*comb(h,r)
    moment=sum(comb(z,r) for z in hits if z>=r)
    rhs=sum((N//prod(P)+1)*k**r for P in combinations(pool,r))
    assert lhs<=moment<=rhs
    C['crt_count_controls']+=1
print('CRT controls:', C['crt_count_controls'])
