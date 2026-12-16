from math import prod, factorial
from fractions import Fraction
from random import Random
from sympy import factorint

counts = dict(moment=0, ratio=0, matching=0, cutoff=0, search=0)

def partition(k):
    s = (k & -k).bit_length()-1
    mask=(1<<s)-1
    A=[i for i in range(k) if (i&mask).bit_count()%2]
    B=[i for i in range(k) if not (i&mask).bit_count()%2]
    return s,A,B

for k in range(2,129,2):
    s,A,B=partition(k)
    assert len(A)==len(B)==k//2
    for h in range(s):
        assert sum(i**h for i in A)==sum(i**h for i in B)
        counts['moment']+=1
    assert sum(i**s for i in A)!=sum(i**s for i in B)
    counts['moment']+=1
    for n in (1,2,3,k,k*k,10**6):
        a=prod(n+i for i in A); b=prod(n+i for i in B)
        assert a>b
        assert sum((Fraction(1,n+i) for i in A), Fraction()) < sum((Fraction(1,n+i) for i in B), Fraction())
        assert prod(n+1+i for i in A)*b < prod(n+1+i for i in B)*a
        counts['ratio']+=1

# Removing a maximal term: valid even for blocks not satisfying ratio four.
rng=Random(686)
for _ in range(1500):
    k=rng.randint(2,32); n=rng.randint(1,2000)
    powers=[factorint(n+i) for i in range(k)]
    primes=set().union(*(set(d) for d in powers))
    residual=prod(p**(sum(d.get(p,0) for d in powers)-max(d.get(p,0) for d in powers)) for p in primes)
    assert factorial(k-1)%residual==0
    counts['matching']+=1

s,A,B=partition(8)
for n in range(1,101):
    assert prod(n+i for i in A)-prod(n+i for i in B)==16*n+56
    counts['cutoff']+=1
assert 139**8>factorial(7)*(16*139+56)**4
counts['cutoff']+=1
for n in range(1,139):
    f=prod(n+i for i in range(8))
    for d in range(8,(n+7)//4+1):
        assert prod(n+d+i for i in range(8))!=4*f
        counts['search']+=1
for name,count in counts.items(): print(f'{name}: {count}')
print('total:',sum(counts.values()))
