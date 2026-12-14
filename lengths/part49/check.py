"""Exact rank certificates for synthetic circuits. No solution search."""
from math import prod
from fractions import Fraction as Q
from itertools import product

if not __debug__:
    raise SystemExit("enable assertions")


def rank(points,d):
    # Fraction-free row elimination with primitive normalization.
    from math import gcd
    piv={}
    for x,y in points:
        a=[x**j*y**(t-j) for t in range(d+1) for j in range(t+1)]
        for i,z in enumerate(a):
            if not z:
                continue
            if i not in piv:
                piv[i]=a
                break
            b=piv[i]
            a[:]=[b[i]*u-z*v for u,v in zip(a,b)]
            g=gcd(*a)
            if g:
                a[:]=[u//g for u in a]
    return len(piv)


def weight(X,x):
    return Q(1,prod(x-z for z in X if z!=x))


def M(d):
    return (d+1)*(d+2)//2 if d>=0 else 0


def test(C,w,d,s):
    assert all(w) and len(C)==len(w)==len(set(C))
    for t in range(d+1):
        for a in range(t+1):
            assert sum(v*x**a*y**(t-a) for (x,y),v in zip(C,w))==0
    assert rank(C,d)==len(C)-1
    assert rank(C,s-1)==M(s-1) and rank(C,s)<M(s)
    assert len(C)>=s*(d+3-s)
    # Even after removing a distinguished point, the same forms vanish.
    b=min(d,d+2-s)
    for t in {s,b}:
        assert rank(C[:-1],t)==rank(C,t)==M(t)-M(t-s)


count=0
for s in range(1,6):
    for r in range(s+3,s+7):
        X,Y=range(1,s+1),range(1,r+1)
        C=list(product(X,Y))
        w=[weight(X,x)*weight(Y,y) for x,y in C]
        test(C,w,s+r-3,s)
        count+=1
for d in range(6,11):
    X=range(1,2*d+3)
    test([(x,x*x) for x in X],[weight(X,x) for x in X],d,2)
    a=3*d//2
    X=[i for i in range(-a,a+1) if i or d%2]
    assert len(X)==3*d and sum(X)==0
    test([(x,x**3) for x in X],[weight(X,x) for x in X],d,3)
    count+=2
print("exact circuits",count)
for d in range(2,101):
    for s in range(1,d//2+1):
        for g in range(1,s+1):
            D=d-s+g
            b=D//2
            assert M(b)-M(b-g)+M(D-b)-M(D-b-g)==g*(d+3-s)
            assert g*(d+3-s)-1>g*g
print("residual dimension checks through degree 100 PASS")
