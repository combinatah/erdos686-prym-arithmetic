"""Part XVIII: exact finite norm-character and dyadic square-class computations.
No integral-point exclusion range is used."""
from itertools import product, permutations
from math import prod
from sympy import Poly, symbols, discriminant
x=symbols("x")
G=9*x**6+64*x**5-200*x**3+64*x+144
P=lambda t:t**5-5*t**3+4*t
ts=[-2,-1,0,2]
M=[]
for p,h in [(13,x**2+3*x+4),(17,x**2-5*x-1),
            (19,x**2-8*x-2),(37,(x+4)*(x+12))]:
    g=Poly(h,x,modulus=p)
    assert discriminant(G,x)%p!=0
    assert Poly(G,x,modulus=p).rem(g).is_zero and g.gcd(g.diff()).degree()==0
    v=[int(g.eval(t))%p for t in ts+[4]]
    assert all(v)
    row=[int(pow(a*pow(v[-1],-1,p)%p,(p-1)//2,p)==p-1) for a in v[:-1]]
    assert all(P(t)==0 for t in ts)
    print("norm character",p,v,row)
    M.append(row)
assert M==[[0,0,1,1],[1,0,1,0],[1,0,0,0],[0,1,1,1]]
det=sum((-1)**sum(t[i]>t[j] for i in range(4) for j in range(i+1,4))*
        prod(M[i][t[i]] for i in range(4)) for t in permutations(range(4)))
assert det%2==1
assert pow(4,5,7)==2 and 15*(4**4-1)%7==3 and 3 not in {a*a%7 for a in range(7)}
# The second fiber t=-1/2 has y^2=4 and 48/43=16*3/43;
# the latter is a square in Q2 because the odd unit 3/43 is 1 mod 8.
assert Poly(-129*x**4+660*x**2-576+3*(43*x**2-48)*(x**2-4),x).is_zero
assert 3*pow(43,-1,8)%8==1
# Ring O_(F,2)/(theta^11), theta^5=2.
moduli=[8,4,4,4,4]
one=(1,0,0,0,0)
def mul(a,b):
    c=[0]*5
    for i in range(5):
        for j in range(5):
            c[(i+j)%5]+=a[i]*b[j]*(2 if i+j>=5 else 1)
    return tuple(x%m for x,m in zip(c,moduli))
# Enumerate all 1024 units, not merely a parity sample.
units=[a for a in product(*map(range,moduli)) if a[0]%2]
sq={mul(a,a) for a in units}
assert len(units)==1024 and len(sq)==16
assert sq=={mul((1,*e),(1,*e)) for e in product([0,1],repeat=4)}
u=(-1,1,0,0,0)
eta=(-1,0,1,1,0)
beta=(1,-1,1,-1,1)
d=(-15,0,0,0,15)
c=(-27,0,-27,0,54)
def products(basis):
    out=[]
    for e in product([0,1],repeat=len(basis)):
        a=one
        for z,b in zip(e,basis):
            if z:a=mul(a,b)
        out.append((e,a))
    return out
W=products([u,eta,beta])
L=products([d,c])
assert [e for e,a in W if a in sq]==[(0,0,0)]
assert [e for e,a in L if a in sq]==[(0,0)]
hits=[(e,f) for e,a in W for f,b in L if mul(a,b) in sq]
assert hits==[((0,0,0),(0,0)),((1,0,1),(1,0))]
print("dyadic square residues:",sorted(sq))
print("global/local intersection:",hits)
print("All norm-character and local square-class certificates passed.")
