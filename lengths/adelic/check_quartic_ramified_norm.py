"""Exact resultant tests for k=4 mod 8, weighted 2-adic norm formula."""
from fractions import Fraction
from random import Random
from math import factorial, lcm
import sympy as S
x,y,w=S.symbols('x y w')
rng=Random(686)
def vp(q):
    q=Fraction(q)
    if not q: return float('inf')
    def v(n):
        n=abs(n); return (n & -n).bit_length()-1
    return v(q.numerator)-v(q.denominator)
def gauss(P,T,weight):
    return min((vp(c)+weight*i[0] for i,c in S.Poly(P,T).terms() if c),default=float('inf'))
def F(k,T): return S.prod(T+i for i in range(k)).expand()
def basis(k):
    r=k//4; U=x*(x+k-1); V=y*(y+k-1); B=Fraction(r+1,2*r)
    ans=[]
    for eta in range(2):
        for j in range(r):
            for eps in range(2):
                ans.append((S.expand(x**eps*U**j*(U**r-2*V**r)**eta),-Fraction(eps,2)-j+(1-r)*eta))
    return ans

def pred(H,k):
    r=k//4; B=Fraction(r+1,2*r); H=S.Poly(H,x); out=[]
    for h,v in reversed(basis(k)):
        h=S.Poly(h,x); assert h.LC()==1
        c=H.nth(h.degree()); H=H-S.Poly(c,x)*h
        out.append(gauss(c,y,-B)+v)
    assert H.is_zero
    return min(out)
counts={}
for k in (4,12):
    r=k//4; B=Fraction(r+1,2*r); U=x*(x+k-1); V=y*(y+k-1)
    assert sum(i*(k-1-i)//2 for i in range(2*r))%2==1
    f=F(k,x)-4*F(k,y)
    Hs=[1,x,U**r-2*V**r, U**r+2*V**r, x*U**(r-1)*(U**r-2*V**r), U**r-2*V**r+1]
    Hs += [sum(rng.randint(-7,7)*x**rng.randrange(k)*y**rng.randrange(3) for _ in range(3)) for _ in range(6)]
    Hs += [sum(rng.randint(-5,5)*h*y**rng.randrange(3) for h,v in rng.sample(basis(k),3)) for _ in range(4)]
    Hs=[S.expand(h) for h in Hs if h!=0]
    for H in Hs:
        R=S.resultant(f,H,x)
        assert R!=0
        actual=gauss(R,y,-B)
        assert actual==k*pred(H,k),(k,H,actual,pred(H,k))
    counts[k]=len(Hs)
    print('first resultants',k,len(Hs),flush=True)
norms=0
for k in (4,):
    r=k//4; K=factorial(k)*lcm(*range(1,k+1)); D=vp(K)+2*r+2; U=x*(x+k-1); V=y*(y+k-1)
    for H in [U**r-2*V**r, U**r-2*V**r+1, x*U**(r-1)*(U**r-2*V**r),x+y+1]:
        R=S.resultant(F(k,x)-4*F(k,y),H,x)
        N=S.resultant(F(k,y)-K*w,R,y)
        assert gauss(N,w,-D)==k*k*pred(H,k)
        assert S.Poly(N,w).degree()<=k*S.Poly(H,x,y).total_degree()
        norms+=1
        print('iterated norm',k,norms,flush=True)
print('TOTAL',sum(counts.values()),norms)
