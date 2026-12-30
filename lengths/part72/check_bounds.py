"""Exact constant checks for Part LXXII. Python 3.10+, standard library only."""
from fractions import Fraction as F
from math import comb, factorial, prod, gcd

if not __debug__:
    raise SystemExit("enable assertions")
L = 2**24
J = 1850000
# k: (root exponent, max log_y(g), lower and upper log_y(Q),
#     radical exponent, reciprocal abc increment, three pairs (D,t))
params = {
    7: (7, F("0.1465"), F("6.26"), F("6.34"), F(29,25), 54,
        [(167,1142),(798,126),(498,182)]),
    9: (3, F("0.115"), F("61.7"), F("62.6"), F(28,25), 220,
        [(196,1708),(875,14),(650,28)])
}


def contact(k,D,t,weights):
    N = k*(D+1) - k*(k-1)//2
    total = t*sum(weights)
    square = t*t*sum(w*w for w in weights)
    cost = (16+3*D)*total + 18*(square-total)
    assert 3*N < 2**16 and D < 1024 and (N-total)*J > cost
    assert N<2**14 and k*(J+14)+14*D < L and D+14+J < F(12,100)*L
    value = (D+F(12,100))/t + F(20*sum(weights),L)
    print(k,D,t,sum(weights),sum(w*w for w in weights),N-total,(N-total)*J-cost)
    return value


def verify(k):
    d,a,lo,hi,rho,den,par = params[k]
    n = k-1
    W = [(-1)**j*comb(n,j) for j in range(k)]
    h = [(w-1)//d for w in W]
    assert W==W[::-1] and all(d*b+1==w for b,w in zip(h,W))
    assert len(set(W))==k//2+1
    assert all(sum(w*(i-k//2)**r for i,w in enumerate(W))==0 for r in range(n))
    assert sum(w*(i-k//2)**n for i,w in enumerate(W))==factorial(n)
    # Local branch. Integer derivative ratios after scaling.
    deriv = [factorial(i)*factorial(n-i) for i in range(k)]
    assert all(840%j==0 for j in range(1,k))
    assert all((4*840*b)%c==0 and 4*b<=280*c for b in deriv for c in deriv)
    assert F(31,32)**8/32 > F(280,65536)*(1+F(1,65536))**8
    assert 840**2 < 2**20 and all(p**(1+sum(840**2%p**j==0 for j in range(1,20)))>8
                                for p in [2,3,5,7])
    M = [max(0,x-y) for x in h for y in h]
    T = [max(x,0)+max(-y,0)-max(x-y,0) for x in h for y in h]
    assert min(T)>=0 and max(M)<=42 and max(map(abs,h))<=23
    Cstar = (factorial(8)**84)*4**23
    assert Cstar < 2**1400 and Cstar % (840**2) == 0
    assert sum(map(abs,h))<=85 and sum(max(i,0) for i in h)<=41
    c,m,t = [contact(k,D,r,v) for (D,r),v in zip(par,([1],M,T))]
    assert c < a and m+F(46,L)<hi and sum(map(abs,h))-t-F(1600,L)>lo
    # The punctured row and column in the corollary to Section 4.
    D,r,xi,beta,cells = ((596,345,F("1.728"),F(2,15),18) if k==7
                         else (689,384,F("1.795"),F(1,10),32))
    assert contact(k,D,r,[1]*(2*n)) < xi
    assert (1-xi/2-beta)*L > 1402
    assert sum(a>0 for a in M)==cells
    assert all(sum(i-j==s for i in range(k) for j in range(k))==k-abs(s)
               for s in range(-n,n+1))
    # Radical, gaps, and reconstructed centre.
    assert 30*k*210<2**16 and 4*factorial(n-1)*2**n<2**23
    assert (n-rho*(k-2+a))*L>500000+23+16*rho
    assert (1-a-d*hi/F(den))*L>500000+40+F(2,den)
    assert (6*(k-2+a+F(16,L))<5*lo if k==7 else
            26*(k-2+a+F(16,L))<3*lo)
    low,high = (F("6.04"),F("6.06")) if k==7 else (F("2.87"),F(23,8))
    assert (d-low)*lo>n and (n-(d-high)*hi)*L>23
    assert F(11,10)**k<4 and F(11,10)**n>F(3,2)
    assert F(32,31)**10<2
    assert factorial(n-1)*(2*72*16+8*n)+1<2**24
    assert (2**21)**2 < (2**16)**(n-2)
    assert factorial(n-1)>=3*40
    # Auxiliary weight exponents from the central row or column.
    powers = sorted(set(M)-{0})
    if k==9:
        assert h[k//2]-max(h[:k//2])==14 and min(powers)==3
    else:
        assert min(h[:k//2])-h[k//2]==2
    print("PASS k =",k,"positive exponents",powers)


if __name__=="__main__":
    print("k D t sumW sumW2 surplus countingSlack")
    for k in params:
        verify(k)
    print("PASS eight pigeonhole inequalities and the numerical consequences")
