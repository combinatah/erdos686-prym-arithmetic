"""Exact identities and finite arithmetic for Part XXI; no integral search."""
from math import gcd
from sympy import symbols, expand, Poly
p,q,g,h,y,a,b,c,d,e=symbols("p q g h y a b c d e")
A=4*q**5-p**5;B=4*q**3-p**3;C=4*q-p;N=17*(g*q)**2-5
R=p**2+4*p*q+16*q**2
K=5*R-g**2*(p**4+4*p**3*q+16*p**2*q**2+64*p*q**3+256*q**4)
assert expand(5*B-g**2*A-60*q**3*N-C*K)==0
assert expand(64*(h+300*q**3)-g**2*(80*h*R-64*A)-64*(h-5*B+g**2*A)+80*R*(g**2*h-4*C))==0
assert expand(240*N-4080*g**2*q**2+1200)==0
assert expand((17*y)**2-85-17*(17*y**2-5))==0
assert expand((a*c+85*b*d)**2-85*(a*d+b*c)**2-(a*a-85*b*b)*(c*c-85*d*d))==0
# Field arithmetic: Minkowski bound <5; prime 2 inert, prime 3 split.
T=symbols("T")
assert 85<100
f=T*T-T-21
assert Poly(f,T,modulus=2).is_irreducible
assert Poly(f,T,modulus=3).factor_list()[1][0][0].degree()==1
assert (11**2-85)//4==9 and (9**2-85)//4==-1
assert (5+0)%3!=0 and (5+1)%3==0
assert {x*x%5 for x in range(5)}.isdisjoint({12%5,-12%5})
assert 255<256
# Dyadic assertions, uniformly by residues. No search over solutions.
assert {(17*i*i-5)%8 for i in range(8)}=={3,4,7}
for p0 in range(8):
    for q0 in range(8):
        if p0%2==0 and q0%2==1:
            assert (4*q0**5-p0**5)%8==(4*q0**3-p0**3)%8==4
g,p,q,h=4,16,13,9
x,y=g*p,g*q
P=lambda t:t**5-5*t**3+4*t
assert gcd(p,q)==1 and 4*(4*q-p)==g*g*h
assert 240*(17*y*y-5)%h==0 and 64*(h+300*q**3)%(g*g)==0
assert 300%gcd(h,g*g)==0 and h%17 and h%128
assert x>=y+5 and x**5<4*y**5
assert P(x)-4*P(y)==-445573440
print("All Part XXI polynomial, quadratic-field, parity and counterexample checks passed.")
