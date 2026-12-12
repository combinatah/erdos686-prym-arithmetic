"""Exact bounded search for P(x)=4P(y), P(t)=t(t^2-1)(t^2-4).
Usage: python3 verify.py [decimal_exponent=1000]
The argument and completeness proof are in Exact-Lift.tex.
"""
from math import gcd, isqrt
import sys


def floor_root5(n):
    x = 1 << ((n.bit_length() + 4) // 5)
    while True:
        z = (4*x + n//x**4)//5
        if z >= x:
            assert x**5 <= n < (x+1)**5
            return x
        x = z


def candidates(H):
    Q = 1 << (2*H.bit_length()+4)
    A = floor_root5(4*Q**5)+1
    assert (A-1)**5 < 4*Q**5 < A**5
    # Euclidean convergents of beta=A/Q, including predecessor 1/0.
    N,D = A,Q
    u,v,p,q = 0,1,1,0
    digit,N,D = N//D,D,N%D
    u,v,p,q = p,q,digit*p+u,digit*q+v
    while q <= 2*H:
        assert D > 0, 'rational convergents ended too soon'
        digit,N,D = N//D,D,N%D
        pn,qn = digit*p+u,digit*q+v
        assert abs(p*v-u*q) == 1
        ep,eu = A*q-Q*p,A*v-Q*u
        # s=0 implies i=1 since the desired fraction is reduced.
        for s in range(-4,5):
            for i in (range(-8,9) if s else (1,)):
                b = i*q+s*v
                if not (1 <= b <= H and q <= 2*b < qn):
                    continue
                err = i*ep+s*eu
                if not (0 < err*b < 2*Q):
                    continue
                a = i*p+s*u
                if a > b and gcd(i,s) == 1:
                    yield a,b
        u,v,p,q = p,q,pn,qn


def polynomial(t):
    return t*(t*t-1)*(t*t-4)


def lifts(a,b,H):
    A = a**5-4*b**5
    B = -5*(a**3-4*b**3)
    C = 4*(a-4*b)
    assert A != 0
    # Modular nonsquare tests are exact, optional acceleration.
    for p in (7,11,13,17,19,23,29,31):
        d = (B*B-4*A*C)%p
        if pow(d,(p-1)//2,p) == p-1:
            return
    delta = B*B-4*A*C
    if delta < 0:
        return
    s = isqrt(delta)
    if s*s != delta:
        return
    for numerator in set((-B+s,-B-s)):
        z,rem = divmod(numerator,2*A)
        if rem or z <= 0:
            continue
        g = isqrt(z)
        if g*g != z:
            continue
        x,y = g*a,g*b
        if 3 <= y <= H and x >= y+5:
            assert polynomial(x) == 4*polynomial(y)
            yield x,y


def verify(H):
    count = 0
    solutions = []
    for a,b in candidates(H):
        count += 1
        solutions.extend(lifts(a,b,H))
    return count,solutions


if __name__ == '__main__':
    exponent = int(sys.argv[1]) if len(sys.argv)>1 else 1000
    assert exponent >= 1
    count,solutions = verify(10**exponent+3)
    print(f'y <= 10^{exponent}+3: {count} reduced fractions; {len(solutions)} solutions')
    assert not solutions, solutions
