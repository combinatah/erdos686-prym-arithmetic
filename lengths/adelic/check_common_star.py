"""Exact constituent tests for exceptional-curve contact localization.
No constructed example is claimed to solve the ratio-four equation.
"""
from random import Random
from collections import Counter
from math import comb, lcm, factorial, prod, gcd
from itertools import product
import sympy as S
from sympy.polys.matrices import DomainMatrix
rng=Random(686); C=Counter(); x,y=S.symbols('x y')
def poly(z): return S.Poly(z,x,y,domain=S.ZZ)
def norm(P): return sum(abs(int(z)) for z in P.coeffs())
def randompoly(d):
    return poly(sum(rng.randint(-4,4)*x**i*y**j for i in range(d+1) for j in range(d+1-i)))
# Exact factor and resultant height checks, with varied degrees.
for _ in range(150):
    A=randompoly(rng.randint(1,4));B=randompoly(rng.randint(1,4))
    if A.is_zero or B.is_zero: continue
    P=A*B;D=P.total_degree()
    assert norm(A)<=4**D*norm(P) and norm(B)<=4**D*norm(P)
    C['factor_height_checks']+=1
    if A.gcd(B).total_degree()==0 and (A.degree(x)>0 or B.degree(x)>0):
        R=S.Poly(S.resultant(A.as_expr(),B.as_expr(),x),y)
        assert not R.is_zero
        assert sum(abs(int(c)) for c in R.coeffs())<=norm(A)**B.degree(x)*norm(B)**A.degree(x)
        C['resultant_height_checks']+=1
# Low-height recovery of an irreducible polynomial through > f^2 grid points.
# Explicit irreducible polynomial y+g(x) gives enough zeros for k large.
for d in (1,2,3,4):
    k=300000;F=poly(y+x**d); pts=[(-j,-((-j)**d)) for j in range(d*d+1)]
    assert all(abs(a)<k and abs(b)<k and F.eval({x:a,y:b})==0 for a,b in pts)
    mons=[(i,j) for i in range(d+1) for j in range(d+1-i)]
    A=S.Matrix([[a**i*b**j for i,j in mons] for a,b in pts]);V=DomainMatrix.from_Matrix(A).convert_to(S.ZZ).nullspace().to_Matrix()
    assert V.rows==1
    v=[int(c) for c in V.row(0)]; g=gcd(*v);v=[c//g for c in v]
    G=poly(sum(c*x**i*y**j for c,(i,j) in zip(v,mons)))
    assert G==F or G==-F
    N=len(mons); assert norm(G)<=N*(N*k**d)**(N-1)
    C['grid_recovery_checks']+=1
# Local branch computations: standalone integral recurrence, same normalization as prior note.
def mul(a,b,t):
    c=[0]*t
    for i,u in enumerate(a[:t]):
        for j,v in enumerate(b[:t-i]): c[i+j]+=u*v
    return c
def branch(k,i,M,mult,t):
    lam=mult*factorial(k)//prod(j-i for j in range(k) if j!=i)
    U=[0]*t
    def series(U):
        P=U[:]
        for j in range(k):
            if j!=i:
                V=[a*(M//(j-i)) for a in U];V[0]+=1;P=mul(P,V,t)
        return P
    for n in range(1,t): U[n]=(lam if n==1 else 0)-series(U)[n]
    X=[M*u for u in U];X[0]-=i
    return X
def jets(P,X,Y,t):
    xp=[[1]+[0]*(t-1)];yp=[xp[0]]
    for _ in range(P.degree(x)):xp.append(mul(xp[-1],X,t))
    for _ in range(P.degree(y)):yp.append(mul(yp[-1],Y,t))
    z=[0]*t
    for (a,b),c in P.terms():
        z=[u+int(c)*v for u,v in zip(z,mul(xp[a],yp[b],t))]
    return z
for _ in range(80):
    k=rng.randint(3,12);i,j=rng.randrange(k),rng.randrange(k);M=lcm(*range(1,k+1));t=8
    X=branch(k,i,M,4,t);Y=branch(k,j,M,1,t)
    lam=[(-1)**v*comb(k-1,v) for v in range(k)]
    G=poly((lam[j]*(x+i)-4*lam[i]*(y+j))**2)
    F=poly(x+i+1);P=G*F**rng.randint(1,3)
    assert F.eval({x:-i,y:-j})==1
    a=jets(G,X,Y,t);b=jets(P,X,Y,t)
    assert all(z==0 for z in a[:4]) and all(z==0 for z in b[:4])
    assert next((h for h,z in enumerate(a) if z),t)==next((h for h,z in enumerate(b) if z),t)
    C['contact_removal_checks']+=1
    for p in (2,3,7):
        mod=p**4;xx=sum(z*p**h for h,z in enumerate(X))%mod;yy=sum(z*p**h for h,z in enumerate(Y))%mod
        assert G.eval({x:xx,y:yy})%mod==0
        C['local_divisibility_checks']+=1
# Replace a linear factor with a vertical/horizontal line if its contact
# at all selected star cells is at most its degree. The replacement cannot
# decrease contact; use generic transverse lines for exact controls.
for _ in range(60):
    k=rng.randint(3,12);i,j=rng.randrange(k),rng.randrange(k);M=lcm(*range(1,k+1));t=7
    X=branch(k,i,M,4,t);Y=branch(k,j,M,1,t)
    F=poly(y+j);V=poly(x+i);G=poly((x+i)*(y+j)+1)
    a=rng.randint(1,4);P=G*F**a;R=G*V**a
    assert P.total_degree()==R.total_degree()
    assert P.exquo(F**a)==G and R.gcd(F).total_degree()==0
    assert next(h for h,z in enumerate(jets(P,X,Y,t)) if z)==a
    assert next(h for h,z in enumerate(jets(R,X,Y,t)) if z)==a
    C['line_replacement_checks']+=1
# Synthetic nonnegative mass matrices obey top-r capacity off an exceptional mask.
# Verify implications for bad vertices and heavy cells, not arithmetic realizability.
for _ in range(200):
    k=rng.randint(5,30);r=rng.randint(1,k);E=set(rng.sample(list(product(range(k),repeat=2)),rng.randint(0,k)))
    W={(i,j):rng.randrange(1,20) if (i,j) in E else rng.randrange(0,8) for i,j in product(range(k),repeat=2)}
    off=sorted((w for z,w in W.items() if z not in E),reverse=True);B=sum(off[:r]);L=B+1
    assert sum(w*r>B for z,w in W.items() if z not in E)<r
    bad=0
    for axis in (0,1):
        for i in range(k):
            z=[z for z,w in W.items() if z[axis]==i and w];mass=sum(W[v] for v in z)
            if len(z)<=r and mass>=L:
                assert any(v in E for v in z);bad+=1
    assert bad<=2*len(E)
    C['exceptional_incidence_controls']+=1
print(dict(C))
