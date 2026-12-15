from random import Random
from fractions import Fraction
from math import gcd, comb
rng = Random(686)
counts = dict(pair_det=0, grid_direction=0, tangent=0, secant_det=0, strip_det=0, reduced_residue=0)
for _ in range(20000):
    q,r = (rng.randint(1,10000) for _ in range(2))
    a,b,c,d = (rng.randint(-10000,10000) for _ in range(4))
    assert ((q*a)*(r*d)-(q*b)*(r*c)) == q*r*(a*d-b*c)
    counts['pair_det']+=1
    R=rng.randint(-10000,10000)
    x,y=q*a,q*b
    v,w=R*x+q*q*c,R*y+q*q*d
    assert x*w-y*v == q**3*(a*d-b*c)
    counts['secant_det']+=1
    if a:
        g=gcd(a,R*a+q*c)
        A=a//g; B=(R*a+q*c)//g
        assert (g*(B-R*A))%q==0
        assert g%(q//gcd(q,B-R*A))==0
        counts['reduced_residue']+=1
    W=rng.randint(0,10000); y=rng.randint(0,10000); x=rng.randint(0,y)
    e,f,g=(rng.randint(0,W) for _ in range(3))
    assert abs(x*(g-e)-y*(f-e))<=y*W
    counts['strip_det']+=1
for k in range(3,251):
    for b in range(1,k):
        for a in range(b+1,min(k,b+3)):
            if k*(a-b)<2*b:
                assert a==b+1
                counts['grid_direction']+=1
for _ in range(20000):
    k=rng.randint(3,250); i=rng.randrange(k); j=rng.randrange(k)
    if (i-j)%2==0: continue
    a=rng.randint(1,k-1); b=rng.randint(1,k-1)
    C=(-1)**i*comb(k-1,j); D=(-1)**j*comb(k-1,i)
    assert 0<abs(C*a-4*D*b)<=5*(k-1)*2**(k-1)
    counts['tangent']+=1
for name,count in counts.items(): print(f'{name}: {count:,}')
print(f'total: {sum(counts.values()):,}')
