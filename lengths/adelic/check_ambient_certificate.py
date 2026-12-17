"""Exact parameter and multiplicity inequalities; no global solutions tested."""
from math import isqrt
from random import Random
from collections import Counter
rng = Random(686)
C = Counter()

def ceil_sqrt(v):
    r = isqrt(v)
    return r + (r*r != v)

def check(k,s):
    assert k>=10 and 1<=s and 10*s<=3*k*k
    a=256*(s+1); mu=a//4
    t=s*a*(a+1)+a*a//128
    d=ceil_sqrt(t)+1
    assert 25*d<=14*a*k
    N=(d+1)*(d+2)//2
    R=s*a*(a+1)//2
    assert N-R>=a*a//256
    gap=s*a*(a-1)+mu*(mu-1)-d*(d-1)
    assert 64*gap>=a*a
    assert s*a*a+mu*mu>d*d
    den=(2*a-1)*k+2*mu-1
    assert 160*k*gap>=a*den
    # Bounds in units of ak*log(2Y0), with L0>=40 and log 2<7/10.
    # 0.56+0.10+0.56*0.7/40 < 0.675.
    assert 56*40*10+10*40*10+56*7 < 675*40
    C['parameter_controls']+=1
for k in range(10,161):
    for s in range(1,3*k*k//10+1):check(k,s)
for _ in range(2000):
    k=rng.randint(161,100000);s=rng.randint(1,3*k*k//10);check(k,s)
# Pointwise product inequality after removing a repeated factor of local order g.
for _ in range(10000):
    a=rng.randint(1,10000);g=rng.randint(0,2*a)
    assert max(a-g,0)*max(a-1-g,0)>=a*(a-1)-(2*a-1)*g
    C['local_product_controls']+=1
# Grid multiplicity budget for a product of lines (synthetic controls).
for _ in range(300):
    k=rng.randint(2,25);lines=[]
    for j in range(rng.randint(1,20)):
        u,v=rng.randint(-4,4),rng.randint(-4,4)
        if not(u or v):u=1
        c=rng.randint(-k,k);e=rng.randint(1,5);lines.append((u,v,c,e))
    r=sum(e for u,v,c,e in lines)
    total=sum(sum(e for u,v,c,e in lines if u*i+v*j+c==0) for i in range(k) for j in range(k))
    assert total<=k*r
    C['grid_budget_controls']+=1
print(dict(C))
