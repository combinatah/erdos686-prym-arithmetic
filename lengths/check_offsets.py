"""Independent small cases via direct multiplication and polynomial subtraction."""
from fractions import Fraction as Q
from pathlib import Path


def coefficients(k, a):
    # Ascending order for product of linear factors.
    h = k//2
    f = [1]
    for j in range(1-k,k,2):
        if j == a:
            continue
        f = [x+j*y for x,y in zip([0]+f,f+[0])]
    f = [z*4**h for z in f]
    g = [0]*h+[2**h]
    for i in reversed(range(h)):
        v = f[h+i]-sum(g[j]*g[h+i-j] for j in range(i+1,h))
        g[i],rem = divmod(v,2*g[h])
        assert rem == 0
    r = [-x for x in f]
    for i,x in enumerate(g):
        for j,y in enumerate(g):
            r[i+j] += x*y
    while r and r[-1] == 0:
        r.pop()
    assert r and len(r) <= h
    if (k,a)==(7,0):
        assert g == [0,-224,0,8] and r == [147456]
    return len(r),r[-1]


if not __debug__:
    raise RuntimeError("Assertions required")
table = Path(__file__).with_name("offsets.txt").read_text().splitlines()
assert len(table)==511
for k,line in zip(range(3,1024,2),table):
    n,*counts=map(int,line.split())
    assert k==n and len(counts)==3 and sum(counts)==k//2+1
    if k>51:
        continue
    vals = [coefficients(k,a) for a in range(1-k,k,2)]
    assert counts == [sum(e==k//2-t for e,c in vals[k//2:]) for t in range(3)]
    for e,c in vals:
        for d,b in vals:
            if e!=d:
                continue
            # Test the relative separation by raising rational endpoints to k.
            ratio=Q(4*abs(b),abs(c))
            gap=Q(1,2**48)
            assert (ratio+gap)**k < 4**e or (ratio-gap)**k > 4**e
print("Tables consistent. Direct polynomial and separation checks passed through k=51.")
