"""Exact checks of all-prime diagonal-cover bounds; no positive ratio-four solution assumed."""
from math import factorial, prod, gcd, lcm, comb, isqrt
from fractions import Fraction as Q
from random import Random
from collections import Counter
rng=Random(686); counts=Counter()

def val(n,p):
    v=0
    while n%p==0: n//=p;v+=1
    return v

def factor(n):
    out={};p=2
    while p*p<=n:
        if n%p==0:
            out[p]=val(n,p);n//=p**out[p]
        p+=1
    if n>1:out[n]=1
    return out

def F(k,n):return prod(range(n,n+k))

def upper_beta(k,den=10**6):
    lo=0;hi=2*den
    while hi-lo>1:
        mid=(lo+hi)//2
        if (den+mid)**k>=4*den**k:hi=mid
        else:lo=mid
    return Q(hi,den)

for k in range(11,32):
    b=upper_beta(k)
    assert (1/b**2-Q(1,4))**k > (Q(3,2)*Q(201,200))**(2*k)*factorial(k)**2
    counts['finite_constant_certificates']+=1
assert (1+Q(71,50*32))**32>4
assert sum(Q(1,factorial(i)) for i in range(7))>Q(2718,1000)
assert Q(2718,1000)**31>32*Q(7,3)**32
assert Q(50,71)**2-Q(1,4*32**2)>Q(7,10)**2
counts['uniform_constant_checks']+=4

# Test the gap comparison under the necessary archimedean inequality
# 4 >= (1+d/(n+(k-1)/2))**k, without assuming equality of products.
for k in range(11,101):
    b=upper_beta(k);c=Q(201,200) if k<32 else Q(49,45)
    for d in (k,k+1,2*k,7*k,100*k):
        # choose the smallest n satisfying the archimedean inequality by integer bisection
        lo=0;hi=k*d+1
        while hi-lo>1:
            n=(lo+hi)//2
            if (2*n+k-1+2*d)**k<=4*(2*n+k-1)**k:hi=n
            else:lo=n
        n=hi;B=comb(n+k-1,k)
        assert Q(B,F(k,d))>=c**k,(k,d,n)
        counts['gap_comparisons']+=1

# Consecutive interval lcm bounds, and arbitrary unions of runs.
for _ in range(400):
    k=rng.randrange(2,45);d=rng.randrange(k,50*k)
    D=sorted(rng.sample(range(1-k,k),rng.randrange(1,k+1)))
    runs=[]
    for a in D:
        if runs and a==runs[-1][-1]+1:runs[-1].append(a)
        else:runs.append([a])
    c=prod(factorial(len(r))//lcm(*range(1,len(r)+1)) for r in runs)
    l=lcm(*(d+a for a in D));P=prod(d+a for a in D)
    assert P%(c*l)==0
    assert P*d**(k-len(D))<=F(k,d)
    counts['run_lcm_bounds']+=1

# All-prime carry assignment: existence of a term with the whole binomial prime power.
# The two independent blocks are arbitrary; no ratio-four equality is presumed here.
for _ in range(300):
    k=rng.randrange(2,50);n=rng.randrange(1,5000)
    # factor individual small terms, not the potentially huge binomial
    vals=[factor(n+i) for i in range(k)]; primes=set().union(*(set(v) for v in vals))
    for p in primes:
        e=sum(v.get(p,0) for v in vals)-val(factorial(k),p)
        assert 0<=e<=max(v.get(p,0) for v in vals)
        counts['carry_assignment_checks']+=1

# For arbitrary coprime labels on admissible cells, captured mass divides
# the product of lcms of all chosen line runs. Labels here are synthetic,
# constructed from actual common prime powers, not a ratio-four solution.
for _ in range(300):
    k=rng.randrange(3,30);n=rng.randrange(1,2000);d=rng.randrange(k,1000);m=n+d
    A=[factor(m+i) for i in range(k)];B=[factor(n+j) for j in range(k)]
    ps=set().union(*(set(v) for v in A)) & set().union(*(set(v) for v in B))
    fam=[(1,-1),(1,0),(0,1),(1,1)]; shifts=[]
    for a,b in fam:
        offs=sorted({a*i+b*j for i in range(k) for j in range(k)})
        shifts.append(set(rng.sample(offs,rng.randrange(1,min(k,len(offs))+1))))
    captured=1
    for p in ps:
        e=min(max(v.get(p,0) for v in A),max(v.get(p,0) for v in B))
        I=[i for i,v in enumerate(A) if v.get(p,0)>=e];J=[j for j,v in enumerate(B) if v.get(p,0)>=e]
        if any(a*i+b*j in D for a,b in fam for D in [shifts[fam.index((a,b))]] for i in I for j in J):captured*=p**e
    cap=prod(lcm(*(a*m+b*n+c for c in D)) for (a,b),D in zip(fam,shifts))
    assert cap%captured==0
    counts['mixed_cover_checks']+=1
print(dict(counts))
# Finite second-moment certificates for arbitrary translate intervals.
# Integer comparisons define the prime band exactly, including endpoints.
def primes_upto(n):
    z=bytearray(b'\x01')*(n+1);z[:2]=b'\x00\x00'
    for p in range(2,isqrt(n)+1):
        if z[p]:z[p*p::p]=b'\x00'*((n-p*p)//p+1)
    return [p for p in range(2,n+1) if z[p]]
for k in (128,256,512,1024,2048,4096,8192,16384,32768):
    P=[p for p in primes_upto(k) if p**16>=k and p**8<=k**3]
    N=2*k-1;v=len(P);mu=sum((Q(1,p) for p in P),Q(0));
    if not P:continue
    bound=max(0,N*mu-v)**2/(N*(mu+mu*mu)+v*v)
    for d in (k,2*k+7,10**6+19,10**20+1234567):
        I=list(range(d-k+1,d+k));c=[sum(x%p==0 for p in P) for x in I]
        assert sum(c)>=N*mu-v and sum(x*x for x in c)<=N*(mu+mu*mu)+v*v
        assert sum(x>0 for x in c)>=bound
        # Worst choice for the band-count lower bound, plus a random subset.
        for ids in (sorted(range(N),key=lambda i:c[i])[:k],rng.sample(range(N),k)):
            sel=[I[i] for i in ids];good=sum(c[i]>0 for i in ids)
            assert good>=max(0,bound-(N-k))
            cnt=[sum(x%p==0 for x in sel) for p in P]
            # The repeated first-power contribution to the product/lcm.
            exponent=sum(max(0,x-1) for x in cnt)
            assert exponent>=max(0,good-v)
            counts['sieve_subset_checks']+=1
        counts['sieve_interval_checks']+=1
print('including sieve:',dict(counts))
