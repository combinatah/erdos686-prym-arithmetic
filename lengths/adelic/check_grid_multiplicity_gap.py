"""Finite controls for Grid-Multiplicity-Gap.tex. Python 3.10+, standard library.
No asymptotic constants are inferred. No global solution is assumed or tested.
"""
from collections import Counter
from itertools import product
from math import comb, factorial, gcd, isqrt, prod, lcm
from fractions import Fraction
from random import Random

rng = Random(686)
count = Counter()


def primes(n):
    return [p for p in range(2,n+1)
            if all(p%a for a in range(2,isqrt(p)+1))]


def add(G, i, j, c):
    G[i,j] = G.get((i,j),0)+c
    if not G[i,j]:
        del G[i,j]


def mul(G,H):
    J = {}
    for (i,j),v in G.items():
        for (a,b),w in H.items():
            add(J,i+a,j+b,v*w)
    return J


def slice_coeff(G,x,axis):
    c=Counter()
    for ij,v in G.items():
        c[ij[1-axis]]+=v*x**ij[axis]
    return list(c.values())


def mult(G,x,y):
    if sum(v*x**i*y**j for (i,j),v in G.items()):
        return 0
    J=Counter()
    for (i,j),v in G.items():
        for a in range(i+1):
            for b in range(j+1):
                J[a,b]+=v*comb(i,a)*comb(j,b)*x**(i-a)*y**(j-b)
    return min(a+b for (a,b),v in J.items() if v)


def fold_test(k,p,G):
    # The slice inequalities need no absolute irreducibility.
    g=max(i+j for i,j in G)
    assert gcd(*G.values())==1
    I=range(k)
    X,Y=[{i for i in range(p)
          if all(v%p==0 for v in slice_coeff(G,i,axis))}
         for axis in (0,1)]
    for axis in (0,1):
        assert all(any(slice_coeff(G,i,axis)) for i in I)
    v,h=len(X),len(Y)
    assert v+h<=g
    M=[[mult(G,i,j) for j in I] for i in I]
    d=[g-sum(col) for col in M]
    assert min(d)>=0 and max(map(sum,zip(*M)))<=g
    D=sum(d)
    assert v*(k-2*h)<=2*g*v+D and h*(k-2*v)<=2*g*h+D
    assert max(v,h)*(k-3*g)<=D
    if v and h:
        count["both_axes_exceptional"]+=1
    mis=0
    for i in range(k-p):
        mis+=sum(bool(M[i][j])!=bool(M[i+p][j]) for j in range(k-p,p))
        if i in X:
            continue
        u,w=[[sum(M[s][j::p]) for j in range(p)] for s in (i,i+p)]
        assert sum(map(max,u,w))<=g
        assert sum(abs(a-b) for a,b in zip(u,w))<=d[i]+d[i+p]
        count["nonzero_fold_pairs"]+=1
    assert mis<=D+k*v
    count["slice_examples"]+=1


for k in range(7,25):
    for p in primes(k-1):
        if 2*p<=k:
            continue
        for g in sorted({2,3, max(2,(k-1)//3)}):
            # Dense simple diagonals, repeated lines and mixed factors.
            B={(0,0):1}
            for i in range(g):
                B=mul(B,{(1,0):1,(0,1):-1,(0,0):-i})
            fold_test(k,p,B)
            T={(1,0):1,(0,1):-1}
            C={(0,0):1}
            for i in range(g):
                C=mul(C,T)
            fold_test(k,p,C)
            # Identically zero columns and rows after reduction, including
            # simultaneous exceptions. Perturb the product by p times a unit.
            D={(0,0):1}
            for i in range(g):
                D=mul(D,{(1-i%2,i%2):1,(0,0):-(i//2)})
            add(D,0,0,p)
            fold_test(k,p,D)
            a=rng.randrange(k)
            fold_test(k,p,{(g,0):1,(0,1):-p,(0,0):p*a})
            fold_test(k,p,{(1,0):-p,(0,g):1,(0,0):p*a})


# The mixing estimate for the exact finite conditional kernel (odd
# factors only). Test all two-colourings mod 3 and 5 and random mod 15.
for m in [3,5,15]:
    phi=sum(gcd(i,m)==1 for i in range(m))
    sets=(list(product([0,1],repeat=m)) if m<10 else
          [tuple(rng.randrange(2) for _ in range(m)) for _ in range(32)])
    for a,b in product(sets,repeat=2):
        cross=sum(a[i]!=b[j] for i in range(m) for j in range(m)
                  if gcd(i-j,m)==1)
        assert 2*cross*m >= phi*(m*(sum(a)+sum(b))-2*sum(a)*sum(b))
        count["parity_kernel"]+=1


# Binomial denominators, including a prime k<p<=d. Build the rational
# polynomial binom(T+i,u) and check valuation loss by direct subtraction.
for k in range(4,17):
    d=3*k
    D=factorial(d)
    M=lcm(*range(1,d+1))
    for i in range(k):
        coeff=[Fraction(1)]
        for u in range(d+1):
            for b,c in enumerate(coeff[:5]):
                assert (c*M**b).denominator==1
                count["jet_denominators"]+=1
            assert all((D*c).denominator==1 for c in coeff)
            for p in primes(d):
                if p<=k:
                    continue
                x=p**rng.randint(1,2)
                r=min(u+1,rng.randint(1,4))
                tail=comb(i+x,u)-sum(c*x**b for b,c in enumerate(coeff[:r]))
                assert (D*tail/x**r).denominator==1
                count["taylor_divisibility"]+=1
            coeff=[(lo+(i-u)*hi)/(u+1) for lo,hi in
                   zip([Fraction(0)]+coeff,coeff+[Fraction(0)])]


# Test the interpolation criterion on small, nontrivial configurations.
# Check the actual row rank in a large prime field.
def rank_mod(A,p=1000003):
    piv={}
    for row in A:
        r=[x%p for x in row]
        for j in range(len(r)):
            c=r[j]
            if not c:
                continue
            if j not in piv:
                ci=pow(c,-1,p)
                piv[j]=[x*ci%p for x in r]
                break
            r=[(x-c*y)%p for x,y in zip(r,piv[j])]
    return len(piv)


def jet_test(S, a, P, d):
    basis=[(i,j) for i in range(d+1) for j in range(d+1-i)]
    rows=[]
    for (x,y),m in [(z,a) for z in S]+[(z,1) for z in P]:
        for r in range(m):
            for s in range(m-r):
                rows.append([comb(i,r)*comb(j,s)*x**(i-r)*y**(j-s)
                             if i>=r and j>=s else 0 for i,j in basis])
    assert rank_mod(rows)==len(rows)
    count["jet_rank_cases"]+=1
    count["jet_rows"]+=len(rows)


for k in range(4,9):
    for a in (2,3):
        for _ in range(4):
            # One point per row and column. Small examples are controls,
            # not a claim on the asymptotic threshold.
            S=list(enumerate(rng.sample(range(k),k)))
            P=[(20+k+i,11+2*i) for i in range(k)]
            jet_test(S,a,P,a*k-1)


# Local witnesses for arbitrary selected cells. Verify lifts to p^4,
# and CRT combination at small lengths, without imposing a global height.
def F(k,t):
    return prod(t+j for j in range(k))


for k in range(4,13):
    cells=rng.sample(list(product(range(k),repeat=2)),k)
    mod=1
    X=Y=0
    for (i,j),p in zip(cells,[p for p in primes(500) if p>k]):
        y=p-j
        x=-i
        inv=pow(prod(t-i for t in range(k) if t!=i),-1,p)
        for r in (1,2,3):
            x+=p**r*(-((F(k,x)-4*F(k,y))//p**r)*inv%p)
        q=p**4
        assert (F(k,x)-4*F(k,y))%q==0 and (x+i)%p**2!=0
        X+=mod*((x-X)*pow(mod,-1,q)%q)
        Y+=mod*((y-Y)*pow(mod,-1,q)%q)
        mod*=q
        count["local_lifts"]+=1
    assert (F(k,X)-4*F(k,Y))%mod==0
    count["CRT_products"]+=1
print(dict(count))

