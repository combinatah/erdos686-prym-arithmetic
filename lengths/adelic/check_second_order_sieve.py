"""Exact controls for prime-power list and translation inequalities.
No constructed modular solution is claimed to satisfy the integer equation.
"""
from math import prod, factorial, comb, gcd
from fractions import Fraction
from collections import Counter
from random import Random
from itertools import combinations

rng = Random(686)
C = Counter()

def F(k, n):
    return prod(n+i for i in range(k))

def c(k, i):
    return (-1)**i * factorial(i) * factorial(k-1-i)

def vp(n, p):
    if n == 0:
        return float('inf')
    n = abs(n); e = 0
    while n % p == 0:
        n //= p; e += 1
    return e

primes = [p for p in range(2, 200) if all(p%d for d in range(2, int(p**0.5)+1))]

def lifts(k, target, p, precision):
    # Every initial root is simple: check each digit lift exactly.
    roots = [(-i) % p for i in range(k)]
    assert len(set(roots)) == k
    q = p
    for _ in range(1, precision):
        new = []
        for r in roots:
            der = sum(prod(r+j for j in range(k) if j != i) for i in range(k))
            assert gcd(der, p) == 1
            digit = (-(F(k,r)-target)//q * pow(der,-1,p)) % p
            rr = r + q*digit
            assert (F(k,rr)-target) % (p*q) == 0
            # All other digits fail by the nonzero linear coefficient.
            assert (F(k,r)-target) % q == 0
            new.append(rr)
            C['unique_digit_lifts'] += 1
        roots = new; q *= p
    assert len(set(roots)) == k
    return roots

for _ in range(240):
    k = rng.randint(2, 14); p = rng.choice([p for p in primes if p > k]); e = rng.randint(1, 3)
    j = rng.randrange(k); n = p**e * (1+p*rng.randrange(1,6))-j
    assert n > 0 and vp(F(k,n),p) == e
    roots = lifts(k,4*F(k,n),p,2*e)
    assert all(vp(F(k,r),p)==e for r in roots)
    if e == 1 and p <= 17:
        assert set(roots) == {r for r in range(p*p) if (F(k,r)-4*F(k,n))%(p*p)==0}
        C['exhaustive_lifts'] += 1
    C['root_sets'] += 1

# One-coordinate translation at fixed earlier block. Use actual integers
# satisfying the local equation at p, and compare with the binomial test.
for _ in range(2400):
    k = rng.randint(2,40); p = rng.choice([p for p in primes if p>2*k]); e=rng.randint(1,3)
    a = rng.randint(1,k-1); i = rng.randrange(a,k); j = rng.randrange(k)
    q = p**e; V = 1+p*rng.randrange(1,6)
    U = 4*c(k,j)*V*pow(c(k,i),-1,q)%q + q*rng.randrange(1,6)
    m = q*U-i; n = q*V-j
    assert vp(F(k,m),p)==vp(F(k,n),p)==e
    assert (F(k,m)-4*F(k,n))%(q*q)==0
    D = (-1)**a*comb(i,a)-comb(k-1-i+a,a)
    assert abs(D)<=2*comb(k-1,a)
    assert (D==0)==(a%2==0 and 2*i==k-1+a)
    assert ((F(k,m+a)-4*F(k,n))%(q*q)==0)==(D%q==0)
    if a==1:
        assert D==-k and D%q!=0
    C['one_axis_translation_checks']+=1

# Eight neighboring shifts at locally matched prime powers.
for _ in range(400):
    k=rng.randint(2,25); p=rng.choice([p for p in primes if p>2*k]); e=rng.randint(1,2)
    q=p**e; i=rng.randrange(k); j=rng.randrange(k); V=1+p*rng.randrange(1,8)
    U=4*c(k,j)*V*pow(c(k,i),-1,q)%q+q*rng.randrange(1,8)
    m=q*U-i; n=q*V-j
    assert (F(k,m)-4*F(k,n))%(q*q)==0
    for a in (-1,0,1):
        for b in (-1,0,1):
            if a==b==0: continue
            mm,nn=m+a,n+b
            retained=(0<=i-a<k and 0<=j-b<k)
            got=(vp(F(k,mm),p)==e and vp(F(k,nn),p)==e and (F(k,mm)-4*F(k,nn))%(q*q)==0)
            expect=retained and ((a==b and i==j) or (a==-b and a!=0 and i+j==k-1))
            assert got==expect
            if got:
                if a==b: assert (m-n)%q==0
                else: assert (m+n+k-1)%q==0
            C['neighbor_checks']+=1

# Exact pair-collision inequality and the list bound, without floating logs.
# Use primes genuinely dividing an arbitrary earlier block; include no p<=k.
# Check over selected prime subsets, and use exact product comparisons for eta.
for _ in range(180):
    k=rng.randint(2,6); n=rng.randint(1,2500); N=rng.randint(20,400)
    fn=F(k,n)
    B=[(p,vp(fn,p)) for p in primes if p>k and fn%p==0]
    if not B: continue
    R=prod(p**e for p,e in B)
    eta=rng.choice([Fraction(1,2),Fraction(3,4),Fraction(1)])
    a,b=eta.numerator,eta.denominator
    M=[]
    for m in range(1,N+1):
        rr=prod(p**e for p,e in B if (F(k,m)-4*fn)%(p**(2*e))==0)
        if rr**b>=R**a: M.append(m)
    # Cap expensive Vandermonde controls; small N throughout.
    V=prod(y-x for x,y in combinations(M,2))
    divis=1
    for p,e in B:
        q=p**(2*e)
        counts=Counter(m%q for m in M if (F(k,m)-4*fn)%q==0)
        assert len(counts)<=k
        s=sum(counts.values()); pairs=sum(comb(v,2) for v in counts.values())
        assert 2*k*pairs>=s*s-k*s
        divis*=q**pairs
    assert V%divis==0
    # Rearranged list bound: (2 eta^2 M/k-2) log R <= (M-1) log N.
    if M:
        g=Fraction(2*a*a*len(M),b*b*k)-2
        if g>0: assert R**g.numerator <= N**((len(M)-1)*g.denominator)
        C['nonempty_list_controls']+=1
        if R**(2*a*a)>N**(b*b*k): C['positive_denominator_controls']+=1
    C['pair_collision_controls']+=1

# Exact separation on arbitrary starts; shared high-precision primes may be empty.
for _ in range(300):
    k=rng.randint(2,18); n=rng.randint(1,5000); m=rng.randint(1,6000); a=rng.randint(1,200)
    fn=F(k,n); fm=F(k,m); fma=F(k,m+a)
    shared=1
    for p in primes:
        if p<=2*k: continue
        e=vp(fn,p)
        if e and (fm-4*fn)%p**(2*e)==0 and (fma-4*fn)%p**(2*e)==0:
            shared*=p**e
    if a>=k:
        assert prod(a+u for u in range(1-k,k))%shared==0
    else:
        D=prod(abs((-1)**a*comb(i,a)-comb(k-1-i+a,a)) for i in range(a,k) if (-1)**a*comb(i,a)!=comb(k-1-i+a,a))
        if a%2==0 and k%2==1: D*=m+(k-1+a)//2
        assert D%shared==0
    C['pair_spacing_controls']+=1
print(dict(C))
# Force nonempty lists by constructing an earlier start with local roots
# for an already chosen later start. No global equality is assumed.
for _ in range(80):
    k=rng.randint(2,5); m0=rng.randint(150,1800); N=m0+rng.randint(0,100)
    fm=F(k,m0); B=[(p,vp(fm,p)) for p in primes if p>k and fm%p==0]
    if not B: continue
    n,Q=0,1
    for p,e in B:
        q=p**(2*e); target=fm*pow(4,-1,q)%q
        r=rng.choice(lifts(k,target,p,2*e))
        n+=Q*((r-n)*pow(Q,-1,q)%q); Q*=q
    if n==0:n=Q
    fn=F(k,n)
    assert all(vp(fn,p)==e for p,e in B)
    R=prod(p**e for p,e in B)
    M=[m for m in range(1,N+1) if all((F(k,m)-4*fn)%p**(2*e)==0 for p,e in B)]
    assert m0 in M
    g=Fraction(2*len(M),k)-2
    if g>0: assert R**g.numerator<=N**((len(M)-1)*g.denominator)
    if R**2>N**k:
        C['constructed_positive_denominator_lists']+=1
        assert R**(2*len(M)) <= R**(2*k)*N**(k*(len(M)-1))
    C['constructed_nonempty_lists']+=1
print('Final:',dict(C))
