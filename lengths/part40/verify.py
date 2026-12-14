"""Exact constituent checks, not a search for solutions of Erdős 686."""
from fractions import Fraction as Q
from math import gcd, lcm
from functools import reduce


def floor(x):
    return x.numerator // x.denominator


def ceil(x):
    return -floor(-x)


def budget_checks():
    high = low = energy = 0
    for c in (Q(1, 4), Q(1, 2)):
        for eta in (Q(1, j) for j in range(4, 101)):
            for k in (1000, 10000, 100000, 1000000):
                d = floor(c*k*(1-eta/8))
                M = (d+1)*(d+2)//2
                if 1 <= c*k*eta/32 and 1 <= M*eta/32:
                    q = floor((1-eta/8)*M)
                    Tupper = c*k*k*(1-7*eta/16)/2
                    Sscaled = (1-eta/32)*k
                    ratio = min(Q(1), q/Tupper)*Sscaled/d
                    assert ratio >= 1+eta/16
                    exponent = ceil(64*k/eta)
                    assert (M-q)*exponent-q*3*k >= 5*k*M
                    assert Q(5*k, exponent+2) >= eta/16
                    high += 1
                assert (1-eta/32)**2/(1-7*eta/16) >= 1+eta/3
                energy += 1
        for k in (1000, 10000, 100000, 1000000):
            d = floor(c*k/2)
            M = (d+1)*(d+2)//2
            q = floor(Q(9, 10)*M)
            if d >= Q(49,100)*c*k and q >= Q(89,100)*M:
                Tupper = c*k*k/14
                Sscaled = Q(49,100)*k
                assert min(Q(1),q/Tupper)*Sscaled/d >= Q(7,5)
                assert (M-q)*60*k-q*3*k >= Q(33,10)*k*M
                assert Q(33,10)*k/(60*k+2) >= Q(1,20)
                low += 1
    return high, low, energy


def grid_fixed_divisors():
    checks = 0
    for h in range(1, 65):
        a = h//2
        f = [1]+[0]*a
        for j in range(1,h+1):
            for i in range(a,0,-1):
                f[i] -= (2*j-1)**2*f[i-1]
        p = [Q(1)]
        for i in range(1,a+1):
            p.append((Q(f[i])-sum(p[j]*p[i-j] for j in range(1,i)))/2)
        D = lcm(*(v.denominator for v in p))
        G = [int(D*v) for v in p]
        def value(x):
            return sum(v*x**(h-2*i) for i,v in enumerate(G))
        g = reduce(gcd,(value(2*n+2*h+1) for n in range(h+1)),0)
        grid = list(range(1-2*h,2*h,2))
        assert len(grid)==2*h and g>0
        assert reduce(gcd,(value(t) for t in grid),0)==g
        assert reduce(gcd,(2*value(y)-value(x) for x in grid for y in grid),0)==g
        checks += 1
    return checks


if __name__ == '__main__':
    high,low,energy = budget_checks()
    local = grid_fixed_divisors()
    print(f'{high} high-height budgets; {low} low-height budgets; {energy} energy checks; {local} grid fixed divisors: passed')
