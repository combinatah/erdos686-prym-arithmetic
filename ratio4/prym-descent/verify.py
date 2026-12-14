"""Finite constituents of the complementary Prym descent.
Uses SymPy for exact polynomial arithmetic; no search for integral points.
"""
from itertools import permutations
from math import prod
from sympy import Poly, symbols, resultant, discriminant, factorint
x,T=symbols("x T")
P=lambda t:t**5-5*t**3+4*t
P1=lambda t:5*t**4-15*t**2+4
P2=lambda t:20*t**3-30*t
F=x**5-2
assert discriminant(F,x)==50000
# Eisenstein at 2 and at 5 after translation by 2; local power bases
# are integral bases. Minkowski's bound uses pi>3.14, sqrt(50000)<224.
assert 16*120*224*10000 < 14*5**5*314**2
for p,shift in [(2,0),(5,2)]:
    c=Poly((x+shift)**5-2,x).all_coeffs()
    assert c[0]==1 and all(a%p==0 for a in c[1:]) and c[-1]%(p*p)!=0
norms=[(x,2),(x+1,3),(1+x**2,5),(1+x+x**2,7),
       (1+x+x**2+x**4,13),(x**3+x**2-1,1),
       (x**4-x**3+x**2-x+1,81)]
def matrix_norm(h):
    cs=[int(Poly(h,x).nth(i)) for i in range(5)]
    M=[[cs[i-j] if j<=i else 2*cs[5+i-j] for j in range(5)] for i in range(5)]
    return sum((-1)**sum(t[i]>t[j] for i in range(5) for j in range(i+1,5))*
               prod(M[i][t[i]] for i in range(5)) for t in permutations(range(5)))
for h,n in norms:
    assert resultant(F,h,x)==matrix_norm(h)==n
    print("norm",h,n)
for p,expect in [(2,[(1,5)]),(3,[(1,1),(4,1)]),(5,[(1,5)]),
                 (7,[(1,1),(4,1)]),(11,[(5,1)]),(13,[(1,1),(4,1)])]:
    fs=Poly(F,x,modulus=p).factor_list()[1]
    assert sorted((f.degree(),e) for f,e in fs)==expect
    print("splitting",p,expect)
eta=x**3+x**2-1
beta=x**4-x**3+x**2-x+1
assert Poly((x+1)*beta-(x**5+1),x).is_zero
assert int(eta.subs(x,-1))%3==2
assert int(beta.subs(x,-1))%3!=0
R=resultant(P1(x),T-P(x),x)
assert R==3125*T**4-47500*T**2+82944
assert factorint(int(resultant(R,R.subs(T,4*T),T)))=={2:36,3:12,5:24,139:2,349:2}
for p,rr,pairs,res in [(139,[45,52,87,94],[(52,94),(87,45)],[30,109]),
                      (349,[46,128,221,303],[(128,303),(221,46)],[69,280])]:
    roots=[a for a in range(p) if P1(a)%p==0]
    assert roots==rr and len(roots)==4 and all(P2(a)%p for a in roots)
    actual=[(a,b) for a in roots for b in roots if (P(a)-4*P(b))%p==0]
    assert actual==pairs
    assert [(P(a)-4*P(b))//p%p for a,b in pairs]==res and all(res)
    assert ((-pairs[0][0])%p,(-pairs[0][1])%p)==pairs[1]
    print("regular nodes",p,pairs,res)
G=9*x**6+64*x**5-200*x**3+64*x+144
assert Poly(G,x,modulus=7).is_irreducible
print("All finite descent certificates passed.")
