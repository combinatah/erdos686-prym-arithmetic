"""Exact checks of the single-polynomial residual-multiplicity certificate.
No positive integral ratio-four solution is assumed. Requires SymPy and the
existing check_row_hermite_spectrum.py in the same directory.
"""
from pathlib import Path
from math import factorial, lcm, gcd, prod
from random import Random
from collections import Counter
from functools import reduce
import sympy as S
x,y=S.symbols('x y'); rng=Random(686); counts=Counter()
ns={};exec(Path(__file__).with_name('check_row_hermite_spectrum.py').read_text().split('# A row set J')[0],ns)
branch=ns['branch'];mul=ns['mul'];matrix=ns['matrix']

def F(k,z):return S.prod(z+i for i in range(k)).expand()
def basis(k,mons):
    K=factorial(k)*lcm(*range(1,k+1)); fy=F(k,y)
    return [S.Poly(S.Rational(1,factorial(i)*factorial(j)*K**v)*S.prod(-x-h for h in range(i))*S.prod(-y-h for h in range(j))*fy**v,x,y,domain=S.QQ) for i,j,v in mons]
def primitive(P):
    _,P=P.clear_denoms(convert=True)
    return P.primitive()[1]
def resultant_residual(k,H):
    R=S.Poly(S.resultant(F(k,x)-4*F(k,y),H.as_expr(),x),y,domain=S.ZZ)
    assert not R.is_zero
    orig=R.degree();orders=[]
    for j in range(k):
        f=S.Poly(y+j,y,domain=S.ZZ);t=0
        while R.eval(-j)==0:R=R.exquo(f);t+=1
        orders.append(t)
    assert R.degree()+sum(orders)==orig
    factors=R.sqf_list()[1]
    mu=max((m for f,m in factors if f.degree()>0),default=0)
    return R,mu,orders,orig

def D(k,H):
    return S.Poly(4*S.diff(F(k,y),y)*H.diff(x).as_expr()+S.diff(F(k,x),x)*H.diff(y).as_expr(),x,y,domain=S.ZZ)
def norm1(H):return sum(abs(int(c)) for c in H.coeffs())
def evalmod(H,X,Y,mod):return sum(int(c)*pow(X,i,mod)*pow(Y,j,mod) for (i,j),c in H.terms())%mod

def certificate(k,O,a):
    g0=k*(k-3)//2
    d=max(k-1,(a*len(O)+g0+1+k-1)//k)
    assert d<a*k
    A,mons=matrix(k,d,a,O)
    B=basis(k,mons)
    null=S.Matrix(A).nullspace();assert null
    # Try several exact kernel vectors and one generic combination.
    V=list(null[:3]);V.append(sum((rng.randrange(1,8)*v for v in null),S.zeros(len(mons),1)))
    for v in V:
        H=primitive(sum((c*P for c,P in zip(v,B)),S.Poly(0,x,y,domain=S.QQ)))
        assert H.total_degree()<=d and H.degree(x)<k
        R,mu,orders,orig=resultant_residual(k,H)
        assert orig<=k*d
        for j in range(k):assert orders[j]>=a*sum(jj==j for _,jj in O)
        counts['exact_resultants']+=1
        slack=k*a-d-(2*k-2)*mu
        if slack>0 and (mu<=1 or v is V[-1]):break
    else:return None
    # Check coefficient degree/height bounds for the tangent derivation.
    G=H;fac=1;C=5*int(S.diff(F(k,x),x).subs(x,1));derivs=[]
    for t in range(mu+1):
        assert G.is_zero or G.total_degree()<=d+t*(k-2)
        assert norm1(G)<=norm1(H)*fac
        derivs.append(G);fac*=C*(d+t*(k-2));G=D(k,G)
        counts['derivative_bounds']+=1
    # At every selected cell, use scaled branch series at small primes,
    # not a putative global point. Test the exact divisibility predicted
    # by loss of at most one contact per differentiation.
    M=lcm(*range(1,k+1));L=a+2
    for i,j in O:
        Xs=branch(k,i,M,4,L);Ys=branch(k,j,M,1,L)
        for p in (2,3,7):
            for b in (1,2):
                w=p**b;mod=p**(b*a)
                X=sum(z*pow(w,h,mod) for h,z in enumerate(Xs))%mod
                Y=sum(z*pow(w,h,mod) for h,z in enumerate(Ys))%mod
                for t,G in enumerate(derivs):
                    if t<a:
                        assert evalmod(G,X,Y,p**(b*(a-t)))==0,(k,i,j,p,b,t)
                        counts['local_derivative_divisibilities']+=1
    counts['masks_with_positive_slack']+=1
    counts['squarefree_residuals']+=mu<=1
    counts['positive_residual_degree']+=R.degree()>0
    # Exact integer threshold Y^slack <= T. Print only bit lengths,
    # not enormous integers. It is conservative and candidate-independent.
    T=norm1(H)*C**mu*prod(d+t*(k-2) for t in range(mu))*2**(d+mu*(k-2))*(k**k*M)**(a-mu)
    assert slack>0 and T>0
    print('mask',k,len(O),'a,d',a,d,'residual_degree',R.degree(),'mu',mu,'slack',slack,'log2_bound_ceiling',(T.bit_length()+slack-1)//slack,flush=True)
    return H,R

for k in (3,4,5,6):
    cells=[(i,j) for i in range(k) for j in range(k)]
    masks=[{(i,i) for i in range(max(1,k//2))},set(rng.sample(cells,max(2,k*k//4))),set(rng.sample(cells,k*k//3))]
    for O in masks:
        a=5
        assert certificate(k,O,a) is not None

# Sharp residual root multiplicity controls on nonintegral rational points
# of the length-two curve: X=tY, Y=(4-t)/(t^2-4).
for t in (S.Integer(3),S.Rational(5,2),S.Rational(7,3)):
    Y=(4-t)/(t*t-4);X=t*Y
    assert Y>0 and F(2,x).subs(x,X)==4*F(2,y).subs(y,Y)
    for m in range(1,6):
        H=primitive(S.Poly((x-t*y)**m,x,y,domain=S.QQ));R,mu,orders,orig=resultant_residual(2,H)
        assert mu==m and R.eval(Y)==0
        G=H
        for j in range(m):
            assert G.as_expr().subs({x:X,y:Y})==0
            G=D(2,G)
        assert G.as_expr().subs({x:X,y:Y})!=0
        counts['sharp_multiplicity_controls']+=1
print(dict(counts),flush=True)
