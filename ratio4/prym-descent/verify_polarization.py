"""Independent exact finite checks for Part XXXIV.
The full class-group and local-image computation is rank.gp, not this script.
"""
from fractions import Fraction as Q
from math import prod
from sympy import Poly, symbols, factor_list, discriminant, sturm, LC, sign
from itertools import permutations
x,U=symbols("x U")
G=9*x**6+64*x**5-200*x**3+64*x+144
P=lambda t:t**5-5*t**3+4*t
for p,ds in [(7,[6]),(11,[1,5]),(37,[1,1,1,1,2])]:
    g=Poly(G,x,modulus=p)
    assert g.gcd(g.diff()).degree()==0
    fs=factor_list(g)[1]
    assert sorted([f.degree() for f,e in fs for _ in range(e)])==ds
    print("Frobenius factor degrees",p,ds)
# Explicit infinity lifts and limit of the quotient coordinate.
assert P(1)==P(2)==0 and 2*1**2-5==-3 and 2*2**2-5==3
# Exact dyadic lifting polynomials.
for t,coeff,mult in [(Q(-1,9),(236197,-1181385,971028),-59049),
                       (Q(2,9),(59041,-294435,223074),Q(-59049,4))]:
    f=Poly(mult*((t**5-4)*U**2-5*(t**3-4)*U+4*(t-4)),U)
    a,b,c=coeff
    assert f==Poly(a*U**2+b*U+c,U)
    assert (a+b+c)%8==0 and (2*a+b)%2==1
    assert G.subs(x,t)!=0
    print("dyadic lift",t,"polynomial",coeff)
for t in [1,-1,-2]:
    assert P(t)==4*P(1)
# Real root count by exact Sturm signs at infinity.
S=[Poly(f,x) for f in sturm(G,x)]
plus=[int(sign(f.LC())) for f in S]
minus=[v*(-1)**f.degree() for f,v in zip(S,plus)]
def var(v):return sum(a*b<0 for a,b in zip(v,v[1:]))
assert plus==[1,1,1,1,1,-1,1] and minus==[1,-1,1,-1,1,1,1]
assert var(minus)-var(plus)==2
print("Sturm signs",minus,plus,"real roots",2)
# Kummer characters including infinity column (monic degree-two leading units).
M=[]
for p,h in [(13,x**2+3*x+4),(17,x**2-5*x-1),(19,x**2-8*x-2),(37,(x+4)*(x+12))]:
    f=Poly(h,x,modulus=p);assert f.LC()==1
    assert Poly(G,x,modulus=p).rem(f).is_zero
    a=int(f.eval(4))%p
    row=[int(pow(int(f.eval(t))*pow(a,-1,p)%p,(p-1)//2,p)==p-1) for t in [-2,-1,0,2]]
    M.append(row+[0])
assert M==[[0,0,1,1,0],[1,0,1,0,0],[1,0,0,0,0],[0,1,1,1,0]]
D=sum((-1)**sum(t[i]>t[j] for i in range(4) for j in range(i+1,4))*prod(M[i][t[i]] for i in range(4)) for t in permutations(range(4)))
assert D%2==1
# Every possible odd-subset label up to complement fails invariance under
# a six-cycle and a five-cycle, independent of the ordering of the latter.
full=63
def act(v,s):return sum(((v>>i)&1)<<s[i] for i in range(6))
odd=[v for v in range(64) if v.bit_count()%2 and v< (full^v)]
c6=[1,2,3,4,5,0]
c5=[1,2,3,4,0,5]
assert not any(all(act(v,s) in [v,full^v] for s in [c6,c5]) for v in odd)
print("five independent norm classes: character matrix and infinity obstruction verified")
print("All Part XXXIV finite constituent checks passed.")
