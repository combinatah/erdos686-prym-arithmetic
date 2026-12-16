"""Exact rational resultant tests for the k=2 mod 4 Gauss-norm bound."""
from fractions import Fraction
from random import Random
from math import factorial, lcm
import sympy as S

x,y,w=S.symbols('x y w')
rng=Random(686)
def vp(q,p=2):
    q=Fraction(q)
    if not q: return float('inf')
    def v(n):
        n=abs(n); a=0
        while n%p==0: n//=p; a+=1
        return a
    return v(q.numerator)-v(q.denominator)
def gauss(P,T,weight):
    return min((vp(c)+weight*i[0] for i,c in S.Poly(P,T).terms() if c),default=float('inf'))
def pred(H,k):
    r=k//2
    coeff=[S.Poly(H,x).nth(i) for i in range(k)]
    vX=-2+Fraction(1,r)
    vB=2-2*r-Fraction(1,2*r)
    return min(min(gauss(coeff[i]+2*y**r*coeff[i+r],y,-2)+i*vX,
                   gauss(coeff[i+r],y,-2)+i*vX+vB) for i in range(r))
def F(k,T): return S.prod(T+i for i in range(k)).expand()
counts={}
for k in (2,6,10,14):
    r=k//2; f=F(k,x)-4*F(k,y)
    Hs=[1,x**(r-1),x**r-2*y**r,x**r+2*y**r,
        (x**r-2*y**r)*x**(r-1),x**r-2*y**r+1,
        (x**r-2*y**r)*(y+1)+x**(r-1)]
    for _ in range(12):
        H=sum(rng.randint(-7,7)*x**rng.randrange(k)*y**rng.randrange(4) for _ in range(4))
        if H!=0: Hs.append(H)
    for H in Hs:
        R=S.resultant(f,H,x)
        assert R!=0
        actual=gauss(R,y,-2)
        assert actual==k*pred(H,k),(k,H,actual,pred(H,k))
    counts[k]=len(Hs)
# Check the entire iterated norm, with the w scaling used in the theorem.
norms=0
for k in (2,6):
    r=k//2; K=factorial(k)*lcm(*range(1,k+1)); D=vp(K)+2*k
    for H in [x**r-2*y**r, x**r-2*y**r+1, (x**r-2*y**r)*x**(r-1), x+y+1]:
        R=S.resultant(F(k,x)-4*F(k,y),H,x)
        N=S.resultant(F(k,y)-K*w,R,y)
        assert gauss(N,w,-D)==k*k*pred(H,k)
        assert S.Poly(N,w).degree()<=k*S.Poly(H,x,y).total_degree()
        norms+=1
# Boundary control: for k divisible by four, the proposed Z-1 valuation
# formula is not valid; at B=2 the relative correction has valuation >2.
for k in (4,8,12,16,20,24,32):
    r=k//2
    coeff=S.Poly(F(k,x),x)
    vx=-2+Fraction(1,r)
    v=min(vp(coeff.nth(k-j))-j*vx for j in range(1,k) if coeff.nth(k-j))
    assert v>2
print('resultants by length:',counts,'total',sum(counts.values()))
print('iterated norm checks:',norms)
print('boundary controls:',7)
