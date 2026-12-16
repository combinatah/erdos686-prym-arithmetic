"""Exact tests of bounded-shift precision; synthetic modular data, not solutions."""
from math import prod, factorial
from random import Random
from collections import Counter
rng=Random(686); C=Counter()

def F(k,x): return prod(x+j for j in range(k))
def c(k,i): return (-1)**i*factorial(i)*factorial(k-1-i)
def uv(k,a,x):
    if a>=0: return prod(x+k+r for r in range(a)),prod(x+r for r in range(a))
    return prod(x-r for r in range(1,1-a)),prod(x+k-r for r in range(1,1-a))
def shift_poly(k,a,b,x,y):
    u,v=uv(k,a,x); w,z=uv(k,b,y)
    r=u*z-v*w
    assert r%k==0
    return r//k

def vp(n,p):
    if not n:return float('inf')
    n=abs(n); e=0
    while n%p==0:n//=p;e+=1
    return e

def prime(n): return n>=2 and all(n%d for d in range(2,int(n**.5)+1))
ps=[p for p in range(3,200) if prime(p)]
for _ in range(1200):
    k=rng.randint(4,55);x=rng.randint(k+1,5000);y=rng.randint(k+1,5000)
    a,b=rng.randint(-k+1,k-1),rng.randint(-k+1,k-1)
    if not (a or b):continue
    h=abs(a)+abs(b);u,v=uv(k,a,x);w,z=uv(k,b,y)
    P=shift_poly(k,a,b,x,y)
    assert F(k,x+a)*v==F(k,x)*u and F(k,y+b)*z==F(k,y)*w
    assert (F(k,x+a)-4*F(k,y+b))*v*z==(F(k,x)-4*F(k,y))*u*z+4*F(k,y)*k*P
    assert abs(P)<=h*(max(x,y)+2*k)**(h-1)
    C['shift_identity_and_size']+=1
# Local precision on retained cells, using synthetic CRT lifts for original pair.
for _ in range(1800):
    k=rng.randint(4,35);p=rng.choice([p for p in ps if p>2*k]); e=rng.randint(1,2)
    i,j=rng.randrange(k),rng.randrange(k);a,b=rng.randint(i-k+1,i),rng.randint(j-k+1,j)
    if not(a or b):continue
    t=rng.randint(2,4);q=p**e;n=q*(1+p*rng.randint(1,5))-j
    # Lift the unique root with residue -i to precision t*e.
    m=(-i)%p; mod=p
    for _ in range(1,t*e):
        der=sum(prod(m+s for s in range(k) if s!=v) for v in range(k))
        digit=(-(F(k,m)-4*F(k,n))//mod*pow(der,-1,p))%p
        m+=mod*digit;mod*=p
    m+=mod*rng.randint(1,4)
    assert vp(F(k,m),p)==vp(F(k,n),p)==e
    assert (F(k,m)-4*F(k,n))%mod==0
    u,v=uv(k,a,m);w,z=uv(k,b,n);assert v%p and z%p
    P=shift_poly(k,a,b,m,n)
    assert ((F(k,m+a)-4*F(k,n+b))%mod==0)==(P%p**((t-1)*e)==0)
    P0=shift_poly(k,a,b,-i,-j);h=abs(a)+abs(b)
    assert abs(P0)<=h*(k-1)**(h-1)
    assert P%q==P0%q
    C['local_precision_and_grid_bound']+=1
# Exhaustive retained-cell classification of all nonzero shifts in [-2,2]^2.
for k in range(3,29):
    p=5*k*k+1
    while not prime(p):p+=1
    for i in range(k):
      for j in range(k):
       for a in range(-2,3):
        for b in range(-2,3):
         if not (a or b) or not (0<=i-a<k and 0<=j-b<k):continue
         ii=i if a>=0 else k-1-i; jj=j if b>=0 else k-1-j
         aa,bb=abs(a),abs(b)
         if aa==bb: expect=ii==jj
         elif aa==0 and bb==2: expect=2*jj==k+1
         elif bb==0 and aa==2: expect=2*ii==k+1
         else: expect=False
         P=shift_poly(k,a,b,-i,-j)
         assert (P%p==0)==(P==0)==expect
         assert (c(k,i-a)*c(k,j)==c(k,j-b)*c(k,i))==expect
         C['two_step_classifications']+=1
print(dict(C))
