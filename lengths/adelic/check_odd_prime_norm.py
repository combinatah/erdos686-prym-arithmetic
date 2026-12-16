"""Exact resultant and square-series checks; no global solutions assumed."""
from fractions import Fraction
from math import factorial, lcm, gcd
from random import Random
import sympy as S
x,y,w,u,T=S.symbols('x y w u T')
rng=Random(686)
def vp(q,p):
    q=Fraction(q)
    if not q:return float('inf')
    def v(n):
        n=abs(n); a=0
        while n%p==0:n//=p;a+=1
        return a
    return v(q.numerator)-v(q.denominator)
def gauss(P,T,B,p):
    return min((vp(c,p)-B*i[0] for i,c in S.Poly(P,T).terms() if c),default=float('inf'))
def F(k,z):return S.prod(z+i for i in range(k)).expand()
def data(k,p):
    q=1;r=k
    while r%p==0:q*=p;r//=p
    assert S.Poly(T**r-4,T,modulus=p).is_irreducible
    if q>1:assert pow(4,p-1,p*p)!=1
    B=Fraction(1,k) if q==1 else (Fraction(1,p-1) if q==p and r>1 else Fraction(2,p-1))
    return q,r,B
def basis(k,p):
    q,r,B=data(k,p)
    return [(S.expand(x**i*(x**r-4*y**r)**j),-B*(i+r*j)+Fraction(j,q)) for j in range(q) for i in range(r)]
def pred(H,k,p):
    q,r,B=data(k,p); H=S.Poly(H,x); vals=[]
    for b,v in reversed(basis(k,p)):
        b=S.Poly(b,x);assert b.LC()==1
        c=H.nth(b.degree());H=H-S.Poly(c,x)*b
        if c:vals.append(gauss(c,y,B,p)+v)
    assert H.is_zero and vals
    return min(vals)
counts={}
for k,p in [(3,3),(5,5),(7,7),(9,3),(3,7),(9,7),(5,11),(11,11)]:
    q,r,B=data(k,p); f=F(k,x)-4*F(k,y)
    Bs=basis(k,p); Hs=[1,x,x**(k-1),Bs[-1][0],Bs[-1][0]+1]
    if q>1:Hs += [x**r-4*y**r,x**r-4*y**r+p*y**r]
    for _ in range(4):
        H=sum(rng.randint(-5,5)*h*y**rng.randrange(3) for h,v in rng.sample(Bs,min(3,k)))
        if H: Hs.append(H)
    for H in Hs:
        R=S.resultant(f,H,x);assert R!=0
        assert gauss(R,y,B,p)==k*pred(H,k,p),(k,p,H,gauss(R,y,B,p),pred(H,k,p))
    counts[k,p]=len(Hs)
    print('resultants',k,p,len(Hs),flush=True)
# Mixed unramified and ramified example with k=21 and p=7.
k,p=21,7;q,r,B=data(k,p)
for H in [x**r-4*y**r, x**r-4*y**r+7*y**r,x**(r-1)]:
    R=S.resultant(F(k,x)-4*F(k,y),H,x)
    assert gauss(R,y,B,p)==k*pred(H,k,p)
    counts[k,p]=counts.get((k,p),0)+1
print('mixed resultants',counts[k,p],flush=True)
# Iterated norms at representative tame and ramified examples.
num=0
for k,p in [(3,3),(3,7),(5,5)]:
    q,r,B=data(k,p);K=factorial(k)*lcm(*range(1,k+1));D=vp(K,p)+k*B
    Hs=[x+y+1,x**r-4*y**r] if r<k else [x+y+1,x*x+y]
    for H in Hs:
        R=S.resultant(F(k,x)-4*F(k,y),H,x)
        N=S.resultant(F(k,y)-K*w,R,y)
        assert gauss(N,w,D,p)==k*k*pred(H,k,p)
        assert S.Poly(N,w).degree()<=k*S.Poly(H,x,y).total_degree()
        num+=1
# Check symmetric-square congruence and integral root coefficients.
# Compute sqrt by recurrence 2*a_j = q_j - sum_{i=1}^{j-1}a_i*a_{j-i}.
sc=0; coeffs=0
for k in range(8,257,8):
    s=vp(k,2);m=k//2
    P=S.Poly(S.prod(u+i*(k-1-i) for i in range(m)),u)
    q=[int(P.nth(m-j)) for j in range(m+1)]
    assert all(a%2**(s-1)==0 for a in q[1:])
    a=[1]
    for j in range(1,2*m+5):
        v=(q[j] if j<=m else 0)-sum(a[i]*a[j-i] for i in range(1,j))
        assert v%2==0;a.append(v//2);assert a[j]%2==0
        coeffs+=1
    for j in range(len(a)):
        assert sum(a[i]*a[j-i] for i in range(j+1))==(q[j] if j<=m else 0)
    sc+=1
# Emulate the Wieferich obstruction with a multiplier whose unit lift
# satisfies c^(p-1)=1 mod p^2; same proof works for c in place of four.
p=7;k=21;r=3;B=Fraction(1,p-1)
c=next(a for a in range(4,p*p,p) if pow(a,p-1,p*p)==1)
for H,v in [(x**r-c*y**r,-r*B+Fraction(1,p)),(x*(x**r-c*y**r),-(r+1)*B+Fraction(1,p)),((x**r-c*y**r)**2,-2*r*B+Fraction(2,p))]:
    R=S.resultant(F(k,x)-c*F(k,y),H,x)
    assert gauss(R,y,B,p)==k*v
# Restricted X-degree norm at the split 2-adic lengths.
low=0
for k in (8,16):
    B=Fraction(1); f=F(k,x)-4*F(k,y); q=k//2
    for H in [1,x,x**(q-1),x**(q-1)+y, x**(q-1)*y+2*x+1]:
        P=S.Poly(H,x)
        val=min(gauss(P.nth(i),y,B,2)+i*(-B+Fraction(2,k)) for i in range(q) if P.nth(i))
        R=S.resultant(f,H,x)
        assert gauss(R,y,B,2)==k*val
        low+=1
print('Teichmuller multiplier controls:',3,'split low-degree norm controls:',low)
print('first resultant checks:',sum(counts.values()),'iterated norms:',num,'square congruences:',sc,'square root coefficients:',coeffs,flush=True)
