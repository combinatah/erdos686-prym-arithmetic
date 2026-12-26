"""Exact local models only. None solves the global product equation."""
from math import prod, gcd

def prime_stream(k):
    p = k
    while True:
        p += 1
        if all(p % d for d in range(2, int(p**0.5)+1)):
            yield p

def model(k, t, edges, precision):
    def F(x):
        return prod(x+h for h in range(k))
    def A(i):
        return prod(h-i for h in range(k) if h != i)
    def merge(x, M, y, Q):
        return x + M*((y-x)*pow(M, -1, Q) % Q)
    m = n = 0
    M = 1
    records = []
    for (i,j),p in zip(edges, prime_stream(k)):
        y = p**t-j
        x, q = -i, p
        inv = pow(A(i), -1, p)
        for _ in range(1, precision):
            diff = 4*F(y)-F(x)
            assert diff % q == 0
            x += q*((diff//q)*inv % p)
            q *= p
        m = merge(m,M,x,q)
        n = merge(n,M,y,q)
        M *= q
        records.append((i,j,p))
    n += M
    m += 3*M
    assert m >= n+k and n >= 1
    diff = F(m)-4*F(n)
    assert diff != 0 and diff % M == 0
    for i,j,p in records:
        assert gcd(m+i,p**(t+1)) == gcd(n+j,p**(t+1)) == p**t
        assert [h for h in range(k) if (m+h)%p == 0] == [i]
        assert [h for h in range(k) if (n+h)%p == 0] == [j]
    return len(records)

cases = labels = 0
for k in (5,8,13,20):
    for t in range(2,5):
        for r in range(2,min(k,t+1)+1):
            edges = [(i,j) for i in range(r) for j in (i,(i+1)%r)]
            for precision in (t+1,2*t+3):
                labels += model(k,t,edges,precision)
                cases += 1
        labels += model(k,t,[(i,j) for i in range(k) for j in range(k)],t+3)
        cases += 1
print(cases, "models,", labels, "prescribed prime matches")
