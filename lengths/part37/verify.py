"""Exact finite constituents of the square-root rectangle argument.
No search for solutions to Erdos 686; no claim of formal verification.
"""
from fractions import Fraction as Q
from itertools import combinations, permutations
from math import comb, prod


def esym(values, r):
    return sum((prod(c) for c in combinations(values, r)), Q(0))


def test(m, s):
    k = len(m)
    a = [1 - sum(row) for row in m]
    b = [1 - sum(m[i][j] for i in range(k)) for j in range(k)]
    D = sum(a)
    assert D == sum(b) and min(a + b) >= 0
    d = [[a[i]*b[j]/D if D else Q(0) for j in range(k)] for i in range(k)]
    v = [[m[i][j]+d[i][j] for j in range(k)] for i in range(k)]
    assert all(sum(row)==1 for row in v)
    assert all(sum(v[i][j] for i in range(k))==1 for j in range(k))
    subsets = list(combinations(range(k), s))
    q = Q(s,k)
    # Rational convex stop-loss function, an independent constituent
    # of the Birkhoff convex-order argument.
    threshold = Q(s*s,2*k)
    tot = Q(0); correction = Q(0)
    for I in subsets:
        for J in subsets:
            x = sum(v[i][j] for i in I for j in J)
            tot += max(Q(0),threshold-x)
            correction += sum(d[i][j] for i in I for j in J)
    denom = len(subsets)**2
    assert correction/denom == q*q*D
    hyper = sum(Q(comb(s,h)*comb(k-s,s-h),comb(k,s))*max(Q(0),threshold-h)
                for h in range(max(0,2*s-k),s+1))
    assert tot/denom <= hyper
    # Hypergeometric Laplace transform at t=log 2, all rational.
    values=[Q(1,2)]*s+[Q(1)]*(k-s)
    mgf=esym(values,s)/comb(k,s)
    assert mgf <= (1-q/2)**s


def main():
    checks=0
    for k in range(2,9):
        for shift in range(k):
            for p in (Q(0),Q(1,3),Q(1)):
                a=[[Q(0) for _ in range(k)] for _ in range(k)]
                for i in range(k):
                    a[i][i] += p
                    a[i][(i+shift)%k] += 1-p
                for i in range(k):
                    for j in range(k):
                        a[i][j] *= Q(2+(i+2*j)%3,4)
                for s in range(1,k+1):
                    test(a,s); checks+=1
        for s in range(1,k+1):
            test([[Q(1,k)]*k for _ in range(k)],s); checks+=1
    print(f'{checks} exact matrix/subset checks passed')

if __name__=='__main__': main()
