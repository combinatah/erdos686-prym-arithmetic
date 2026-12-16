"""Exact checks of the normal-derivative lifting lemma; no positive solution assumed."""
from pathlib import Path
from random import Random
from math import factorial,lcm
from collections import Counter
import sympy as S
ns={};exec(Path(__file__).with_name('check_row_hermite_spectrum.py').read_text().split('# A row set J')[0],ns)
x,y=S.symbols('x y');rng=Random(686);counts=Counter()
def F(k,z):return S.prod(z+i for i in range(k)).expand()
def mons(k,d):return [(i,j) for i in range(min(k,d+1)) for j in range(d-i+1)]
def jetmat(k,mon,L,mask):
    M=lcm(*range(1,k+1));rows=[]
    for i,j in sorted(mask):
        X=ns['branch'](k,i,M,4,L);Y=ns['branch'](k,j,M,1,L)
        xp=[[1]+[0]*(L-1)];yp=[xp[0]]
        for h in range(max(a for a,b in mon)):xp.append(ns['mul'](xp[-1],X,L))
        for h in range(max(b for a,b in mon)):yp.append(ns['mul'](yp[-1],Y,L))
        rows.extend(zip(*(ns['mul'](xp[a],yp[b],L) for a,b in mon)))
    return S.Matrix(rows)
def pol(v,m):return S.Poly(sum(c*x**i*y**j for c,(i,j) in zip(v,m)),x,y,domain=S.QQ)
def jets(k,P,L,mask):
    terms=P.terms();m=[z for z,c in terms]
    return jetmat(k,m,L,mask)*S.Matrix([c for z,c in terms])
def residual(k,H):
    R=S.Poly(S.resultant(F(k,x)-4*F(k,y),H.as_expr(),x),y,domain=S.QQ)
    assert not R.is_zero
    for j in range(k):
        while R.eval(-j)==0:R=R.exquo(S.Poly(y+j,y,domain=S.QQ))
    return R
for k in (3,4,5):
    cells=[(i,j) for i in range(k) for j in range(k)]
    for t,a in ((1,4),(2,6)):
        if k==5 and t==2:continue
        s=max(1,k*k//4);mask=set(rng.sample(cells,s));d=t*k+((a-t)*s+k*(k-3)+3+k-1)//k
        assert d<(a-t)*k+t
        mo=mons(k,d);A=jetmat(k,mo,a,mask);null=A.nullspace();assert null
        # A generic combination is used only for small exact controls.
        for attempt in range(5):
            H=pol(sum((rng.randint(1,7)*v for v in null),S.zeros(len(mo),1)),mo);R=residual(k,H)
            if R.degree()>0 and R.gcd(R.diff()).degree()==0:break
        else:raise AssertionError((k,t,a,s,d,'squarefree'))
        C=S.Poly(F(k,x)-4*F(k,y),x,y,domain=S.QQ);Cx=C.diff(x);P=H
        for j in range(1,t+1):
            L=a-j;mm=mons(k,d-j*k);Q=jetmat(k,mm,L,mask);assert Q.rank()==L*s
            D=P
            for _ in range(j):D=D.diff(x)
            num=jets(k,D,L,mask);den=jets(k,factorial(j)*Cx**j,L,mask);target=[]
            for v in range(s):
                u=list(num[v*L:(v+1)*L]);b=list(den[v*L:(v+1)*L]);assert b[0];q=[]
                for h in range(L):q.append((-u[h]-sum(q[h-i]*b[i] for i in range(1,h+1)))/b[0])
                target.extend(q)
            sol,params=Q.gauss_jordan_solve(S.Matrix(target));sol=sol.subs({v:0 for v in params});P=P+C**j*pol(sol,mm)
            assert P.total_degree()<=d;counts['normal_lifts']+=1
        assert S.rem(P.as_expr()-H.as_expr(),C.as_expr(),x)==0
        _,P=P.clear_denoms(convert=True);P=P.primitive()[1]
        for i in range(t+1):
            for j in range(t+1-i):
                D=P
                for _ in range(i):D=D.diff(x)
                for _ in range(j):D=D.diff(y)
                assert jets(k,D,a-i-j,mask)==S.zeros((a-i-j)*s,1)
                counts['mixed_contact_checks']+=1
                for p in (2,3,7):
                    M=lcm(*range(1,k+1));L=a+1
                    for ii,jj in mask:
                        X=ns['branch'](k,ii,M,4,L);Y=ns['branch'](k,jj,M,1,L)
                        xx=sum(c*p**h for h,c in enumerate(X));yy=sum(c*p**h for h,c in enumerate(Y));mod=p**(a-i-j)
                        assert sum(int(c)*pow(xx,r,mod)*pow(yy,s0,mod) for (r,s0),c in D.terms())%mod==0
                        counts['prime_power_checks']+=1
        counts['masks']+=1;counts['squarefree_residuals']+=1
        print(k,t,a,s,d,'slack',(a-t)*k-d+t,'residual',R.degree(),'bits',max(abs(int(c)).bit_length() for c in P.coeffs()),flush=True)
print(dict(counts),flush=True)
