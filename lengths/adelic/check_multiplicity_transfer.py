"""Exact constituent checks for multiplicity transfer, not global solutions."""
from fractions import Fraction
from math import comb, gcd, lcm, factorial
from random import Random
from collections import Counter
from pathlib import Path
import sympy as S
ns={};exec(Path(__file__).with_name('check_row_hermite_spectrum.py').read_text().split('# A row set J')[0],ns)
rng=Random(686); C=Counter()

def mul(a,b,L): return ns['mul'](a,b,L)
def vp(n,p):
    n=Fraction(n)
    if not n:return float('inf')
    def v(x):
        x=abs(x);a=0
        while x%p==0:x//=p;a+=1
        return a
    return v(n.numerator)-v(n.denominator)

# A root at a rational parameter U/V, with V a local unit, transfers
# its multiplicity to the first nonzero coefficient of a series at zero.
# Synthetic curve sections are constructed from the parameter w itself.
w=S.symbols('w');x,y=S.symbols('x y')
for p in (2,3,5,7,11):
    for _ in range(80):
        b=rng.randrange(0,6);t=rng.randrange(1,6);e=rng.randrange(1,5)
        U=p**e*rng.choice([u for u in range(1,12) if u%p]);V=rng.choice([v for v in range(1,12) if v%p and gcd(U,v)==1])
        A=[rng.choice([i for i in range(1,13) if i%p])]+[rng.randint(-5,5) for _ in range(4)]
        G=S.Poly(w**b*(V*w-U)**t*sum(a*w**j for j,a in enumerate(A)),w)
        assert G.nth(b)!=0 and all(G.nth(j)==0 for j in range(b))
        assert vp(G.nth(b),p)==t*e
        for j in range(t):
            assert sum(c*comb(i[0],j)*S.Rational(U,V)**(i[0]-j) for i,c in G.terms() if i[0]>=j)==0
        C['local_polynomial_transfer']+=1
        # Multiply by an actual integral scaled branch series with nonzero constant.
        k=rng.randrange(2,10); i=rng.randrange(k);M=lcm(*range(1,k+1));L=b+t+5
        X=ns['branch'](k,i,M,4,L);X[0]+=i+1
        H=mul([int(G.nth(j)) for j in range(L)],X,L)
        assert all(H[j]==0 for j in range(b)) and vp(H[b],p)==t*e
        C['scaled_branch_transfer']+=1

# Check the dimension count, the coefficient-majorant, and the degree
# budget on concrete nonzero sections with prescribed contacts.
for k in (3,4,5):
    for _ in range(3):
        a=2;d=k+1; L=a
        cells=[(i,j) for i in range(k) for j in range(k)]
        T=set(rng.sample(cells, max(1,k*k//5)))
        A,mons=ns['matrix'](k,d,L,T);N=len(mons);q=a*len(T);assert N>q
        Q=32*k*k*lcm(*range(1,k+1))**2*2**(k-1);B=3**(2*k+2)*Q**(a-1)
        assert all(abs(v)<=B for row in A for v in row)
        h=S.Matrix(A).nullspace()[0];den=lcm(*(int(c.q) for c in h));h=[int(c*den) for c in h]
        assert any(h) and all(sum(v*c for v,c in zip(row,h))==0 for row in A)
        K=factorial(k)*lcm(*range(1,k+1));F=lambda z:S.prod(z+i for i in range(k))
        H=S.Poly(sum(c*S.prod(-x-i for i in range(r))*S.prod(-y-j for j in range(s))*F(y)**v/S.Integer(factorial(r)*factorial(s)*K**v) for c,(r,s,v) in zip(h,mons)),x,y)
        assert H.total_degree()<=d and H.degree(x)<k
        R=S.Poly(S.resultant(F(x)-4*F(y),H.as_expr(),x),y)
        assert not R.is_zero and R.degree()<=k*d
        assert sum(next(j for j in range(R.degree()+1) if R.diff((y,j)).eval(-i)!=0) for i in range(k))>=a*len(T)
        C['grid_degree_and_contact_checks']+=1
        # Verify the row majorant at deeper orders on the same normal basis.
        A2,m2=ns['matrix'](k,d,k*d+1,T)
        assert m2==mons
        Hmax=max(map(abs,h));base=3**(2*k+2);total=0
        for z in range(len(T)):
            J=[sum(v*c for v,c in zip(row,h)) for row in A2[z*(k*d+1):(z+1)*(k*d+1)]]
            order=next(j for j,c in enumerate(J) if c)
            assert order>=a and abs(J[order])<=N*Hmax*base*Q**order
            total+=order
            C['first_jet_majorants']+=1
        assert total<=k*d
print(dict(C))
