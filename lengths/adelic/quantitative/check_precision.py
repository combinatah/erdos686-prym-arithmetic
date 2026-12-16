"""Exact tests for the quantitative prime-power factor theorem.
Standard library only. Finite tests are not a proof.
"""
from math import factorial, comb, prod
from fractions import Fraction
from itertools import product
from collections import Counter
from random import Random
C = Counter()

def vp(x,p):
    x=Fraction(x)
    if not x: return float('inf')
    def v(n):
        n=abs(n); s=0
        while n%p==0: n//=p; s+=1
        return s
    return v(x.numerator)-v(x.denominator)

def bound(k,p,c):
    return 10*vp(factorial(2*k),p)+2*vp(c,p)+vp(c*c-1,p)

def mul(A,B):
    out={}
    for (i,j),a in A.items():
        for (r,s),b in B.items():
            z=(i+r,j+s); out[z]=out.get(z,0)+a*b
    return {z:a for z,a in out.items() if a}

def subtract(A,B):
    out=A.copy()
    for z,a in B.items(): out[z]=out.get(z,0)-a
    return {z:a for z,a in out.items() if a}

def F(k,c):
    X={(0,0):1}; Y={(0,0):1}
    for h in range(k):
        X=mul(X,{(1,0):1,(0,0):h});Y=mul(Y,{(0,1):1,(0,0):h})
    return subtract(X,{z:c*a for z,a in Y.items()})

def modpoly(A,m): return {z:a%m for z,a in A.items() if a%m}

def divmonic(A,H,r,m=None):
    R=A.copy(); J={}
    if m: R=modpoly(R,m)
    while R and max(i for i,j in R)>=r:
        i=max(i for i,j in R)
        row={(i-r,j):v for (h,j),v in R.items() if h==i}
        J.update(row); R=subtract(R,mul(row,H))
        if m: R=modpoly(R,m)
    return J,R

def evaluate(H,x,y): return sum(a*x**i*y**j for (i,j),a in H.items())

def univar_eval(k,u,v,m):
    # F(uY+v)-4F(Y), by coefficients, not only values.
    A=[1]; B=[1]
    for i in range(k):
        a=[0]*(len(A)+1); b=[0]*(len(B)+1)
        for j,x in enumerate(A): a[j]=(a[j]+x*(v+i))%m; a[j+1]=(a[j+1]+x*u)%m
        for j,x in enumerate(B): b[j]=(b[j]+x*i)%m; b[j+1]=(b[j+1]+x)%m
        A,B=a,b
    return all((a-4*b)%m==0 for a,b in zip(A,B))

# Exhaustive monic linear factors modulo small prime powers.
max_linear={}
for k in range(2,13):
    for p,bmax in [(2,6),(3,4),(5,2),(7,2)]:
        for b in range(1,bmax+1):
            m=p**b; hits=0
            for u,v in product(range(m),repeat=2):
                C['linear_candidates']+=1
                if univar_eval(k,u,v,m):
                    assert b<=bound(k,p,4)
                    hits+=1; C['linear_factors']+=1
            if hits: max_linear[k,p]=b
            C['linear_modulus_cases']+=1

# Exhaustive degree-two factors with small moduli; the complementary
# factor is uniquely determined by monic division in X.
max_quadratic={}
for k in range(3,8):
    for p,bmax in [(2,3),(3,1),(5,1)]:
        for b in range(1,bmax+1):
            m=p**b; target=F(k,4); hits=0
            for a0,a1,b0,b1,b2 in product(range(m),repeat=5):
                H=modpoly({(2,0):1,(1,0):a0,(1,1):a1,(0,0):b0,(0,1):b1,(0,2):b2},m)
                J,R=divmonic(target,H,2,m); C['quadratic_candidates']+=1
                if not R:
                    assert J.get((k-2,0))==1 and all(i+j<=k-2 for i,j in J)
                    assert not modpoly(subtract(target,mul(H,J)),m)
                    assert b<=bound(k,p,4)
                    C['quadratic_factors']+=1; hits+=1
            if hits: max_quadratic[k,p]=b
            C['quadratic_modulus_cases']+=1

# High-precision controls c = +/-1 modulo p^b. Use exact factors
# of F(X)-eps F(Y), then perturb coefficients by multiples of p^b.
rng=Random(686)
for k in range(2,18):
    for p in [2,3,5,7,11,19,37]:
        D=vp(factorial(k-1),p)
        b=max(2*D+3, rng.randint(3,15)); m=p**b
        eps=rng.choice([1,-1]) if k%2 else 1
        c=eps+m*rng.randint(1,4)
        H={(1,0):1,(0,1):-1} if eps==1 else {(1,0):1,(0,1):1,(0,0):k-1}
        J,R=divmonic(F(k,eps),H,1); assert not R
        # Perturbation to ensure we are not just checking an exact factor.
        H[(0,0)]=H.get((0,0),0)+m*rng.randint(-3,3)
        J[(0,0)]=J.get((0,0),0)+m*rng.randint(-3,3)
        assert not modpoly(subtract(F(k,c),mul(H,J)),m)
        assert b<=bound(k,p,c)
        # Recover the graph from the valuation threshold.
        I=list(range(0,-k,-1))
        graph={(x,y) for x in I for y in I if vp(evaluate(H,x,y),p)>=b-D}
        for x in I:
            assert sum((x,y) in graph for y in I)==1
            assert sum((y,x) in graph for y in I)==1
        for x,y in product(I,repeat=2):
            v1,v2=vp(evaluate(H,x,y),p),vp(evaluate(J,x,y),p)
            assert min(v1,v2)<=D and max(v1,v2)>=b-D
            C['control_grid_cells']+=1
        C['high_precision_controls']+=1

# Exact Rodrigues norms and valuation budgets, including degree k-1.
for k in range(2,21):
    for j in range(k):
        def f(x): return prod((x-i)*(x-k-i) for i in range(j))
        P=[Fraction(factorial(j),factorial(2*j))*sum((-1)**(j-h)*comb(j,h)*f(x+h) for h in range(j+1)) for x in range(k)]
        norm=Fraction(factorial(j)**4,factorial(2*j))*comb(k+j,2*j+1)
        assert sum(v*v for v in P)==norm
        assert all(sum(P[x]*x**l for x in range(k))==0 for l in range(j))
        C['Gram_norms']+=1
        for p in [2,3,5,7,11,19,37]:
            A=vp(factorial(2*k),p)
            assert vp(norm,p)<=5*A
            assert vp(factorial(2*j),p)<=A
            C['valuation_budgets']+=1

for name,value in sorted(C.items()): print(name,value)
print('maximum linear precision observed:',max(max_linear.values(),default=0))
print('maximum quadratic precision observed:',max(max_quadratic.values(),default=0))
print('linear maxima:',sorted(max_linear.items()))
print('quadratic maxima:',sorted(max_quadratic.items()))
