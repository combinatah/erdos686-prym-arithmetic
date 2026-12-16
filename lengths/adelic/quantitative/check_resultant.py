"""Supporting exact tests for norm content and the automatic-degree lemma."""
from math import factorial, gcd
from fractions import Fraction
from random import Random
from sympy import symbols, Poly, prod, resultant, ZZ
X,Y=symbols('X Y'); rng=Random(686)
def vp(n,p):
    n=abs(int(n)); s=0
    if not n: return float('inf')
    while n%p==0:n//=p;s+=1
    return s
counts={'resultants':0,'positive_content':0,'degree_controls':0}
for k in range(2,9):
    F=prod(X+i for i in range(k)); fY=prod(Y+i for i in range(k))
    for p in [2,3,5,7,11]:
        for r in range(1,min(k,4)):
            # X^r-Y is irreducible over F_p(Y) by Eisenstein at Y.
            H=X**r-Y+p*sum(rng.randint(-3,3)*X**i*Y**j for i in range(r) for j in range(r-i+1))
            G=F-4*fY
            _,R=Poly(G,X,domain=ZZ[Y]).div(Poly(H,X,domain=ZZ[Y]))
            rc=Poly(R.as_expr(),X,Y,domain=ZZ).coeffs(); s=min(vp(a,p) for a in rc)
            RH=Poly(resultant(H,G,X),Y,domain=ZZ)
            assert not RH.is_zero and min(vp(a,p) for a in RH.coeffs())==r*s
            counts['resultants']+=1
            counts['positive_content']+=s>0
        # Nonzero-content linear controls: c congruent to one, H close to X-Y.
        b=rng.randint(1,6); c=1+p**b
        H=X-Y+p**b*rng.randint(1,5)
        G=F-c*fY
        Q,R=Poly(G,X,domain=ZZ[Y]).div(Poly(H,X,domain=ZZ[Y]))
        s=min(vp(a,p) for a in Poly(R.as_expr(),Y,domain=ZZ).coeffs())
        RH=Poly(resultant(H,G,X),Y,domain=ZZ)
        assert min(vp(a,p) for a in RH.coeffs())==s and s>=b
        counts['resultants']+=1; counts['positive_content']+=1
        if k%p and c%p:
            # A degree overflow by a multiple of the modulus does not
            # affect monic division modulo that modulus.
            H2=H+p**b*Y**(k+3)
            Q2,R2=Poly(G,X,domain=ZZ[Y]).div(Poly(H2,X,domain=ZZ[Y]))
            assert all(int(a)%(p**b)==0 for a in Poly(R2.as_expr(),Y,domain=ZZ).coeffs())
            for fac,d in [(H2,1),(Q2.as_expr(),k-1)]:
                assert all(int(a)%(p**b)==0 for (i,j),a in Poly(fac,X,Y,domain=ZZ).terms() if i+j>d)
            counts['degree_controls']+=1
for a,b in counts.items(): print(a,b)
