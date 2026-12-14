"""Exact finite constituents of Part XXIV, not an enumeration of solutions."""
from itertools import product
from math import isqrt

def prime(p):
    return p >= 2 and all(p % d for d in range(2, isqrt(p)+1))

def cutoff(k):
    ps, total, p = [], 0, 1
    while total <= k-1:
        p += 1
        if prime(p):
            ps.append(p)
            total += p-1
    return ps

def floorlog(p, x):
    r = 0
    while x >= p:
        x //= p
        r += 1
    return r

count = 0
for H, maxk in [(1, 9), (2, 6)]:
    for k in range(2, maxk+1):
        ps = cutoff(k)
        R = max(floorlog(p, (k*H)**(p-1)) for p in ps)
        for a in product(range(-H, H+1), repeat=k):
            if not any(a):
                continue
            r = next(j for j in range(k) if sum(x*(i+1)**j for i,x in enumerate(a)))
            nonzero = []
            for p in ps:
                sums = [sum(a[i] for i in range(v,k,p)) for v in range(p)]
                if len(set(sums)) > 1:
                    nonzero.append(p)
                    assert p**r <= (k*H)**(p-1)
            assert nonzero and r <= R
            count += 1
assert 7*30**5*24*2 < 5*2*10**9
# Explicit collision of moment signatures for an abstract fragmented graph.
# Two blocks of 8 isolated vertices on each side.
seen = {}
for mask in range(1<<8):
    sig = tuple(sum((mask>>i & 1)*(i+1)**j for i in range(8)) for j in range(2))
    if sig in seen:
        other = seen[sig]
        a = [((mask>>i)&1)-((other>>i)&1) for i in range(8)]
        assert any(a) and all(sum(x*(i+1)**j for i,x in enumerate(a))==0 for j in range(2))
        break
    seen[sig]=mask
else:
    raise AssertionError("no moment collision")
print(f"Part XXIV: {count} exact coefficient-vector checks; constant and moment collision passed.")
