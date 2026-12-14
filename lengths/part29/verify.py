"""Exact constituents of Part XXIX. No integral-point exclusion search."""
from math import prod, factorial, gcd, lcm
from itertools import product
from sympy import symbols, Poly, ZZ, QQ, Rational
X,Y,S,T,Z=symbols('X Y S T Z')
def F(k,t): return prod(t+j for j in range(1,k+1))
def poly(x): return Poly(x,X,Y,domain=ZZ)
def quot_grid(G,k):
    f=poly(F(k,X)); g=poly(F(k,Y))
    A,R=poly(G).div(f); B,R=R.div(g)
    assert R.is_zero and A*f+B*g==poly(G)
    Q=4*A+B
    assert Q.total_degree()<=poly(G).total_degree()-k
    return A.as_expr(),B.as_expr(),Q.as_expr()
def covers(k):
    plus=prod(X+Y+u for u in range(2,2*k+1))
    minus=prod(X-Y+v for v in range(1-k,k))
    def row(i,a):return prod(X+l for l in range(1,k+1) if l!=i)*F(k,Y+a*(X+i))
    def col(j,a):return prod(Y+l for l in range(1,k+1) if l!=j)*F(k,X+a*(Y+j))
    return [plus,minus,row(1,1),row(k,1),col(1,1),col(k,1),row(1,2)]
def factors_at(k,u,v):
    I,J=u+v,u-v
    if I%2:return 6, [2*l-I for l in range(2,k+1)]+[2*j-J+2*(2-I) for j in range(1,k+1)]
    i,j=I//2,J//2
    if 1<=i<=k and 1<=j<=k:return None,[]
    if i<1: z=3; a=k
    elif i>k: z=2; a=1
    elif j<1: z=5; a=k
    else: z=4; a=1
    if z in (2,3):return z,[2*(l-i) for l in range(1,k+1) if l!=a]+[2*(b-j+a-i) for b in range(1,k+1)]
    return z,[2*(l-j) for l in range(1,k+1) if l!=a]+[2*(b-i+a-j) for b in range(1,k+1)]
def evalxy(P,x,y):return P.subs({X:x,Y:y},simultaneous=True)
def symbolic(k):
    G=covers(k); triples=[quot_grid(g,k) for g in G]; Q=[q for a,b,q in triples]
    assert all(poly(q).total_degree()<=k-1 for q in Q)
    Dp=prod(Z+u for u in range(2,2*k+1));Dm=prod(Z+v for v in range(1-k,k))
    for i,j in product(range(1,k+1),repeat=2):
        ci=(-1)**(i-1)*factorial(i-1)*factorial(k-i)
        cj=(-1)**(j-1)*factorial(j-1)*factorial(k-j)
        for l,a,b,P,v in [(0,1,1,Dp,i+j),(1,1,-1,Dm,i-j)]:
            val=evalxy(Q[l],-i,-j)
            dp=Poly(P,Z).diff().eval(-v)
            assert ci*cj*val==(4*a*cj+b*ci)*dp
    G2=poly(G[0]*G[1]); a,r=G2.div(poly(F(k,X)));b,r=r.div(poly(F(k,Y)))
    assert r.is_zero
    for h in (a,b):
        _,r=h.div(poly(F(k,X)));_,r=r.div(poly(F(k,Y)));assert r.is_zero
    for u,v in product(range(2,2*k+1),range(1-k,k)):
        I,J=u+v,u-v; idx,fac=factors_at(k,u,v)
        x,y=Rational(-I,2),Rational(-J,2)
        H=prod(-I+2*i for i in range(1,k+1))-4*prod(-J+2*j for j in range(1,k+1))
        if idx is None:
            assert H==0
        else:
            assert H!=0 and all(0<abs(t)<=10*k for t in fac)
            assert len(fac)==2*k-1
            assert evalxy(G[idx],x,y)==Rational(prod(fac),2**(2*k-1))
    return G,triples
def bezout(k,G,triples):
    B=lcm(*range(1,10*k+1)); C=2**(2*k+2)*factorial(2*k-2)**3*B**(2*k-1)
    def st(f):return Poly(f.subs({X:(S+T)/2,Y:(S-T)/2},simultaneous=True),S,T,domain=QQ)
    Gs=[st(g) for g in G]; Qs=[st(q) for a,b,q in triples]
    Gp=Gs[0];Gm=Gs[1]
    Cp=[Poly(0,S,T,domain=QQ) for _ in G]; Cg=Cp.copy()
    Lp={u:Poly(prod(S+w for w in range(2,2*k+1) if w!=u),S,T,domain=QQ) for u in range(2,2*k+1)}
    for u in Lp:Lp[u]=Lp[u].mul_ground(Rational(1,prod(w-u for w in range(2,2*k+1) if w!=u)))
    Lm={v:Poly(prod(T+w for w in range(1-k,k) if w!=v),S,T,domain=QQ).mul_ground(Rational(1,prod(w-v for w in range(1-k,k) if w!=v))) for v in range(1-k,k)}
    for u,v in product(Lp,Lm):
        h=Lp[u]*Lm[v];idx,fac=factors_at(k,u,v)
        if idx is None:
            i=(u+v)//2
            ci=(-1)**(i-1)*factorial(i-1)*factorial(k-i)
            dp=prod(w-u for w in range(2,2*k+1) if w!=u)
            dm=prod(w-v for w in range(1-k,k) if w!=v)
            Cp[0]+=h.mul_ground(Rational(ci,8*dp));Cp[1]+=h.mul_ground(Rational(ci,8*dm))
        else:Cg[idx]+=h.mul_ground(Rational(2**(2*k-1),prod(fac)))
    E=sum((a*q+b*g for a,q,b,g in zip(Cp,Qs,Cg,Gs)),Poly(0,S,T,domain=QQ))
    residual=(Poly(1,S,T,domain=QQ)-E).mul_ground(C)
    residual.set_domain(ZZ)
    U,R=residual.div(Gp);V,R=R.div(Gm);assert R.is_zero
    Cg[0]+=U.mul_ground(Rational(1,C)); Cg[1]+=V.mul_ground(Rational(1,C))
    def xy(p):return poly(p.mul_ground(C).as_expr().subs({S:X+Y,T:X-Y},simultaneous=True))
    coeffQ=[xy(c) for c in Cp];coeffG=[xy(c) for c in Cg]
    assert sum((a*poly(q)+b*poly(g) for a,(x,y,q),b,g in zip(coeffQ,triples,coeffG,G)),poly(0))==poly(C)
    f=poly(F(k,Y)); curve=poly(F(k,X)-4*F(k,Y))
    coeff=[a+b*f for a,b in zip(coeffQ,coeffG)]
    coeffPhi=sum((b*poly(a) for b,(a,_,q) in zip(coeffG,triples)),poly(0))
    assert sum((a*poly(q) for a,(_,_,q) in zip(coeff,triples)),poly(0))+coeffPhi*curve==poly(C)
    assert all(a.total_degree()<=5*k-4 for a in coeff) and coeffPhi.total_degree()<=5*k-5
    print('verified full integral Bezout identity, k=',k,'constant digits',len(str(C)),flush=True)
def vp(n,p):
    assert n!=0
    t=0
    while n%p==0:t+=1;n//=p
    return t
def fixed_divisors():
    count=0
    for k,n,A in product(range(2,11),range(0,18),range(1,40)):
        N=F(k,n)
        if 4*N%A:continue
        q=[4*F(k,n+a*A)//A for a in range(1,k+2)]
        g=gcd(*q)
        assert (4*factorial(k-1)*lcm(*range(1,k+1)))%g==0
        for p in (2,3,5,7,11,13,17,19,23,29,31,37):
            s=vp(A,p);c=[vp(n+j,p) for j in range(1,k+1)]
            t=sum(x>=s for x in c)
            expect=vp(4,p)+sum(min(x,s) for x in c)-s+vp(factorial(t),p)
            assert vp(g,p)==expect
        count+=1
    assert count==3946
    print('exact fixed-divisor examples',count,flush=True)
if __name__=='__main__':
    if not __debug__:raise RuntimeError("Run without -O")
    for k in range(2,9):
        G,tr=symbolic(k)
        if k<=5:bezout(k,G,tr)
        print('grid quotient and intersection checks k=',k,flush=True)
    fixed_divisors()
    print("All Part XXIX exact constituents passed.")
