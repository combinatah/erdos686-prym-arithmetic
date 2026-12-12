"""Identify the Kummer relation and doubling map by characteristic-zero
interpolation. Modular elimination only supplies lower bounds on ranks.
"""
from fractions import Fraction as Q
from itertools import combinations
from math import prod
from height import F,E

points = [
    (-20,1,19308), (-2,1,12), (-1,1,15), (0,1,12), (1,1,9), (2,1,36),
    (4,1,300), (-1,2,93), (1,2,99), (-38,5,55764), (-34,5,18492),
    (2,7,4308), (-19,9,1395), (14,11,10740), (-20,17,81324),
    (-34,43,1050828), (-53,55,2441349),
]
f = [144,64,0,-200,0,64,9]
def ev(poly,x):
    return sum(c*x**i for i,c in enumerate(poly))
def deriv(x):
    return sum(i*c*x**(i-1) for i,c in enumerate(f) if i)
def mul(v,w):
    out=[0]*(len(v)+len(w)-1)
    for i,a in enumerate(v):
        for j,b in enumerate(w):
            out[i+j]+=a*b
    return out
def kummer(s,p,n):
    polar=288+64*s-200*s*p+64*s*p*p+18*p**3
    return [Q(1),s,p,(polar-2*n)/(s*s-4*p)]

def double(a,u,b,v):
    # H interpolates the value and slope of the two points on z^2=f(t).
    slope=(v-u)/(b-a)
    A=(deriv(a)/(2*u)-slope)/(a-b)
    B=(deriv(b)/(2*v)-slope)/(b-a)
    c=(B-A)/(b-a)
    q=[a*b,-a-b,1]
    H=mul(q,[A-c*a,c])
    H[0]+=u-slope*a
    H[1]+=slope
    residual=[x-y for x,y in zip(f,mul(H,H))]
    L=residual[6]
    if not L: return None
    s=-residual[5]/L-2*(a+b)
    p=residual[4]/L-(a+b)**2-2*a*b-2*(a+b)*s
    assert residual==mul(mul(q,q),[L*p,-L*s,L])
    if s*s==4*p: return None
    # H modulo t^2-st+p, then its norm.
    r=H[0]-p*H[2]-s*p*H[3]
    t=H[1]+s*H[2]+(s*s-p)*H[3]
    return kummer(s,p,r*r+r*t*s+t*t*p)

prime=1009
assert all(prime%i for i in range(2,32))
def rank_step(basis,K,degree):
    if any(x.denominator%prime==0 for x in K): return
    a,b,c,d=[x.numerator*pow(x.denominator,-1,prime)%prime for x in K]
    row=[pow(a,i,prime)*pow(b,j,prime)*pow(c,k,prime)*pow(d,degree-i-j-k,prime)%prime
         for i in range(degree+1) for j in range(degree+1-i)
         for k in range(degree+1-i-j)]
    for i in range(len(row)):
        if not row[i]: continue
        if i not in basis:
            inv=pow(row[i],-1,prime)
            basis[i]=[x*inv%prime for x in row]
            return
        row=[(x-row[i]*y)%prime for x,y in zip(row,basis[i])]

pts=[(Q(a,b),Q(c,b**3)) for a,b,c in points]
assert all(u and u*u==ev(f,a) for a,u in pts)
basis4,basis8={},{}
checked=0
for (a,u),(b,w) in combinations(pts,2):
    for v in [w,-w]:
        K=kummer(a+b,a*b,u*v)
        mons=[prod(x**e for x,e in zip(K,m)) for m in E]
        zero,*D=[sum(c*t for c,t in zip(row,mons)) for row in F]
        assert zero==0
        rank_step(basis4,K,4)
        expected=double(a,u,b,v)
        if expected is None: continue
        assert D[0] and D==[D[0]*t for t in expected]
        rank_step(basis8,K,8)
        checked+=1
print('Exact doubles checked',checked,'evaluation ranks',len(basis4),len(basis8))
assert checked==270 and len(basis4)==34 and len(basis8)==130
