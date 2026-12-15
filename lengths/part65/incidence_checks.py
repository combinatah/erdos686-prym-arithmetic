"""Independent finite tests of the mixed divisibility and incidence arguments."""
from itertools import combinations, product
from math import gcd, prod
from random import Random

rng = Random(650686)


def slacks():
    tested = 0
    for s in range(1, 101):
        for M in range(1, 101):
            v = s*s+1
            u = (M+1)*v
            D = s*u+v-1
            assert D >= s**3
            for h in range(min(s-1, M)+1):
                singles = s*s - h
                other = M - h
                cost = singles*u*(u+1) + other*v*(v+1) + h*(u+v)*(u+v+1)
                assert (D+1)*(D+2) > cost
                tested += 1
    print("Mixed multiplicity dimension tests", tested)


def valuations():
    tested = 0
    for vals in product(range(4), repeat=4):
        for weights in product(range(1, 4), repeat=4):
            lhs = sum(a*b for a, b in zip(vals, weights))
            upper = max(a*b for a, b in zip(vals, weights))
            upper += sum(min(vals[i], vals[j])*max(weights[i], weights[j])
                         for i, j in combinations(range(4), 2))
            assert lhs <= upper
            tested += 1
    print("Four-cell valuation tests", tested)


def rectangles():
    tested = 0
    for _ in range(5000):
        k = rng.randint(2, 80)
        s = rng.randint(1, min(15, k))
        I = sorted(rng.sample(range(1, k+1), s))
        J = rng.sample(range(1, k+1), s)
        x, y = rng.randrange(0, 10**8), rng.randrange(0, 10**8)
        U = prod(x+i for i in I)
        V = prod(y+j for j in J)
        c = prod((x+i)//gcd(x+i, V) for i in I)
        b = c*prod(h-i for i, h in combinations(I, 2))
        assert (b*V) % U == 0
        tested += 1
    print("Complete rectangle divisibility tests", tested)


def constants():
    # Square the exact factor to remove the half-integral exponent.
    assert 7**2 * 30**10 * 2**9 < (5*800000000)**2
    assert 800000000*4*2*2*3 <= 4*10**10
    for k in range(5, 5000):
        assert 2 + 9*k**4 + 36*k*k*(k+1)**2 <= (2*k)**6
        assert 2*(6*k+3) <= (2*k)**4
    print("Explicit real bound prefactor and polynomial controls passed")


if __name__ == '__main__':
    slacks()
    valuations()
    rectangles()
    constants()
