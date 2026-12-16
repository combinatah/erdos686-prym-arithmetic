"""Exact constituent checks of localized fragmentation; not ratio-four solutions."""
from fractions import Fraction as F
from math import prod, isqrt, factorial, lcm
from itertools import product
from random import Random
from collections import Counter, defaultdict
rng=Random(686); count=Counter()

def ceil_log2_fraction(num,den):
    h=0
    while den*(1<<h)<num: h+=1
    return h

# Check explicit choice h = 16 ceil(log2(2+8k/c)), and cheap-part selection.
for _ in range(500):
    k=rng.randint(2,10**6); c=rng.randint(1,2*k)
    h=16*ceil_log2_fraction(2*c+8*k,c)
    assert (1<<h)*c*c>(c+8*k*h)**2
    count['group_size_inequalities']+=1
for _ in range(250):
    k=rng.randint(2,300); c=rng.randint(1,2*k)
    s=[1]*c; w=[0]*c
    for j in range(2*k-c): s[rng.randrange(c)]+=1
    # Integer synthetic incident masses, sum 2W, not actual log masses.
    for j in range(100): w[rng.randrange(c)]+=2*rng.randint(0,20)
    W=sum(w)//2
    good=[i for i in range(c) if c*s[i]<=8*k and c*w[i]<=8*W]
    assert 2*len(good)>=c
    count['cheap_part_selection']+=1

# Exact synthetic transports: all selected-part union denominators divide
# the product of incident crossing edges, even with repeated small primes.
for _ in range(120):
    k=rng.randint(2,7); c=rng.randint(2,min(2*k,8))
    lab=list(range(c))+[rng.randrange(c) for _ in range(2*k-c)];rng.shuffle(lab)
    T=[[rng.choice([1,1,2,3,5,7]) for j in range(k)] for i in range(k)]
    a=[0]*k;a[rng.randrange(k)]+=1;a[rng.randrange(k)]+=1
    A=[2**a[i]*prod(T[i]) for i in range(k)]; B=[prod(T[i][j] for i in range(k)) for j in range(k)]
    G=set(rng.sample(range(c),rng.randint(1,c)))
    Q=prod(T[i][j] for i in range(k) for j in range(k) if lab[i]!=lab[k+j] and (lab[i] in G or lab[k+j] in G))
    Qis=[prod(T[i][j] for i in range(k) for j in range(k) if lab[i]!=lab[k+j] and (lab[i]==u or lab[k+j]==u)) for u in G]
    assert prod(Qis)%Q==0
    for bits in product([0,1],repeat=len(G)):
        S={u for u,b in zip(sorted(G),bits) if b}
        x=F(prod(A[i] for i in range(k) if lab[i] in S),prod(B[j] for j in range(k) if lab[k+j] in S))
        assert (4*Q)%x.denominator==0 and (4*Q)%x.numerator==0
        count['local_denominator_checks']+=1

# Consecutive blocks near the real slope; their ratio is <5, not assumed 4.
# For equal row/column counts, oriented ratios have diameter <=20 k^2/n.
for _ in range(100):
    k=rng.randint(3,9); n=10**7+rng.randrange(1000); c=rng.randint(2,min(2*k,9))
    lo=n;hi=2*n
    while hi-lo>1:
        mid=(lo+hi)//2
        if mid**k<=4*n**k: lo=mid
        else: hi=mid
    m=hi; lab=list(range(c))+[rng.randrange(c) for _ in range(2*k-c)];rng.shuffle(lab)
    G=set(rng.sample(range(c),rng.randint(1,c))); bins=defaultdict(list)
    for bits in product([0,1],repeat=len(G)):
        S={u for u,b in zip(sorted(G),bits) if b}
        I=[i for i in range(k) if lab[i] in S];J=[j for j in range(k) if lab[k+j] in S]
        x=F(prod(m+i for i in I),prod(n+j for j in J))
        y=1/x if len(I)>=len(J) else x
        assert 0<y<=5
        if len(I)!=len(J):
            if len(I)>len(J): assert x>=n**(len(I)-len(J))
            else: assert x<=F(5,n**(len(J)-len(I)))
            count['imbalance_size_checks']+=1
        bins[len(I),len(J)].append(y)
    for vals in bins.values():
        assert max(vals)-min(vals)<=F(20*k*k,n)
        D=lcm(*(v.denominator for v in vals));assert len(set(vals))<=1+D*(max(vals)-min(vals))
        count['local_diameter_checks']+=1

# Distinct balanced-component sizes consume at least 1+...+r rows.
for k in range(1,1001):
    r=(isqrt(8*k+1)-1)//2
    assert r*(r+1)//2<=k<(r+1)*(r+2)//2
    count['balanced_size_bounds']+=1

# Canonical maximum-first partial transport: clipping at M leaves at most (k-1)! M.
def factors(n):
    a={};p=2
    while p*p<=n:
        while n%p==0: a[p]=a.get(p,0)+1;n//=p
        p+=1
    if n>1:a[n]=1
    return a
for _ in range(250):
    k=rng.randint(2,35);n=rng.randint(1,3000);m=n+rng.randint(k,1000)
    A=[factors(m+i) for i in range(k)];B=[factors(n+j) for j in range(k)]
    P=set().union(*(set(a) for a in A+B));M=lcm(*range(1,k+1));D=factors(factorial(k-1)*M) if k<8 else None
    remainder=1
    for p in P:
        a=[u.get(p,0) for u in A];b=[u.get(p,0) for u in B];t=min(sum(a),sum(b));s=min(max(a),max(b))
        clip=0;power=p
        while power<=k:clip+=1;power*=p
        kept=max(0,s-clip)
        remainder*=p**(t-kept)
    assert (factorial(k-1)*M)%remainder==0
    count['clipped_transport_remainder_checks']+=1
print(dict(count))
