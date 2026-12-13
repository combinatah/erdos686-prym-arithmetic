"""Exact finite checks supporting Addendum.tex; not an impossibility verifier."""
from math import gcd, prod, factorial
from sympy import symbols, resultant, diff, discriminant, expand, div, Poly
x,t,K=symbols('x t K')
for k in (2,4,6):
    f=prod(x+j for j in range(1,k+1))
    R=resultant(diff(f,x),t-f,x)
    S=resultant(R,R.subs(t,4*t),t)
    assert S != 0
    print('smooth characteristic-zero check k=',k, 'resultant=',abs(S))
for k in range(4,10):
    r=(k+1)//2
    assert (r+1)**k>4*r**k
for H in [4*(t+K-1)*(t+K)-(t-1)*t,4*(t+1)*(t+2)-(t+K+1)*(t+K+2)]:
    assert expand(discriminant(H,t)-(16*K*K+9))==0
for k in range(2,16):
    f=prod(t+j for j in range(1,k+1))
    for u in range(1-k,k):
        I=[j for j in range(1,k+1) if 1<=j+u<=k]
        B=prod(t+j for j in I)
        H,rem=div(4*f-f.subs(t,t-u), B, t)
        assert rem==0 and Poly(H,t).degree()==abs(u) and Poly(H,t).LC()==3
        for n in range(30):
            for d in range(k,k+30):
                a=d+u
                C=gcd(a,prod(n+j for j in I))
                G=prod(gcd(a,n+j) for j in I)
                assert G%C==0 and factorial(len(I)-1)%(G//C)==0
                if int((4*f-f.subs(t,t-u)).subs(t,n))%a==0:
                    assert int(H.subs(t,n))%(a//C)==0
print('All residual-polynomial, finite convergent-denominator and diagonal-budget tests passed.')
