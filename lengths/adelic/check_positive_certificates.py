from math import prod, comb, gcd
from random import Random
from itertools import combinations
from fractions import Fraction
rng=Random(686)
counts={"deletion_sign":0,"radial_identity":0,"radial_monotonicity":0,"double_contacts":0,"local_lifts":0,"primitive_cone_example":0}

def F(k,t): return prod(t+i for i in range(k))
for _ in range(5000):
    k=rng.randrange(2,51); n=rng.randrange(1,10000); m=n+rng.randrange(k,k+1000)
    ell=rng.randrange(0,k); U=set(rng.sample(range(k),ell)); V=set(rng.sample(range(k),ell))
    AU=prod(m+i for i in U); AR=prod(m+i for i in range(k) if i not in U)
    BV=prod(n+j for j in V); BC=prod(n+j for j in range(k) if j not in V)
    rho=Fraction(AU*AR,BV*BC)
    assert AR>BC and 0<rho*BV-AU<rho*BV
    assert (rho*BV-AU)*AR==rho*BV*(AR-BC)
    counts['deletion_sign']+=1

def esym(a):
    E=[1]
    for v in a:
        E.append(0)
        for j in range(len(E)-1,0,-1): E[j]+=v*E[j-1]
    return E

def P(k,E,r,x):
    return sum((-1)**(j-r)*comb(j,r)*E[j]*x**(k-2*j) for j in range(r,len(E)))

def fd(roots,x): return prod(x-z for z in roots if z!=x)
for _ in range(2000):
    k=rng.randrange(2,41); roots=list(range(1-k,k,2)); a=[z for z in roots if z>0]
    E=esym([z*z for z in a]); r=rng.randrange(1,len(E)); Y=rng.randrange(k,k+200); X=Y+rng.randrange(1,300)
    vals=[]
    for t in (Y,X):
        f=prod(t-z for z in roots); p=P(k,E,r,t)
        er=esym([Fraction(z*z,t*t-z*z) for z in a])[r]
        assert Fraction(p,f)==er
        assert 0<p<=E[r]*t**(k-2*r)
        counts['radial_identity']+=1
        vals.append(Fraction(p,f))
    assert vals[0]>vals[1]
    counts['radial_monotonicity']+=1

# A strictly sign-definite degree-five polynomial for k=7.
roots=list(range(-6,7,2)); E=esym([4,16,36]); P7=lambda t:t*(t*t-16)*(t*t-6)
for t in range(-30,31):
    assert 1176*P7(t)==sum(c*P(7,E,r,t) for r,c in enumerate((21,9,13),1))
    counts['primitive_cone_example']+=1
Pd=lambda t:5*t**4-66*t*t+96
contacts=[]
for x in roots:
    for y in roots:
        if 4*P7(y)==P7(x) and fd(roots,x)*Pd(y)==fd(roots,y)*Pd(x): contacts.append((x,y))
assert set(contacts)=={(x,y) for x in (-4,0,4) for y in (-4,0,4)}
counts['double_contacts']=len(contacts)
for x,y in contacts:
    for p in (11,13,17,19,23,29,31,37,41,43):
        for a in (1,2,3):
            q=p**a; C=fd(roots,x); D=fd(roots,y)
            for v in range(1,11):
                if gcd(v,p)!=1: continue
                u=(4*D*v*pow(C,-1,q))%q
                X=x+q*u; Y=y+q*v
                f=lambda t:prod(t-z for z in roots)
                assert (f(X)-4*f(Y))%q**2==0
                assert (4*P7(Y)-P7(X))%q**2==0
                counts['local_lifts']+=1
for name,value in counts.items(): print(f'{name}: {value:,}')
print(f'total: {sum(counts.values()):,}')
# Independent exhaustive check of the mod-2 Littlewood multiplicity bound
# for all balanced partitions of the first k consecutive integers, k <= 16.
partitions=0
for k in range(2,17,2):
    v2=(k & -k).bit_length()-1
    for R in combinations(range(k),k//2):
        R=set(R); C=set(range(k))-R
        mult=next(j for j in range(1,k) if sum(i**j for i in R)!=sum(i**j for i in C))
        assert mult<=2**v2-1
        partitions+=1
print(f'balanced partitions: {partitions:,}')
print(f'combined total: {sum(counts.values())+partitions:,}')
