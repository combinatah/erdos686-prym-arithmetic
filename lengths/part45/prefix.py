"""Small heights for the ratio-four septic. Run with Python 3.9+.
No table of LCM collisions is used. The imported lattice search from
Part XLIII only proposes vectors. All checks are integer inequalities.
"""
from math import gcd
from pathlib import Path
import sys

if not __debug__:
    raise SystemExit("enable assertions")
sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "part43"))
from verify_five import shorten


def root(n):
    """Floor of 2^n * 4^(1/7) by integer Newton, checked afterwards."""
    M = 1 << (7*n+2)
    if n <= 12:
        x = 2 << n
    else:
        l = n//2
        x = (root(l)+1) << (n-l)
    while True:
        y = (6*x + M//x**6)//7
        if y >= x:
            assert x**7 <= M < (x+1)**7
            return x
        x = y


def F(x):
    return x*(x*x-1)*(x*x-4)*(x*x-9)


def small():
    # For a disjoint pair y>49/2. Include all y>=16.
    D = 1 << 256
    L = root(256)
    count = 0
    for j in range(4, 65):
        B = 1 << j
        n,d = L,D
        h,k,p,q = 0,1,1,0
        while d:
            a,r = divmod(n,d)
            if a*q+k > B:
                break
            h,k,p,q = p,q,a*p+h,a*q+k
            n,d = d,r
        assert 0 < q <= B and gcd(p,q) == 1
        assert (abs(q*L-D*p)+q)*B <= 2*D
        # |qx-py| < 2q/y + 2y/B <= 6 over B <= y < 2B.
        for k in range(-6,7):
            first = B + ((-k*pow(p,-1,q)-B) % q)
            for y in range(first,2*B,q):
                x, rest = divmod(p*y+k,q)
                assert rest == 0
                assert x < y+7 or F(x) != 4*F(y)
                count += 1
    print("PASS 16 <= y < 2^65, exact pairs", count)


def band(lo,hi):
    # lo,hi refer to doubled earlier centre Y=2y.
    p = hi+9
    n = 3*p+128
    D = 1 << n
    L = root(n)
    W = D*D//L
    K = L*L >> n
    assert (W-2)*(L+1) <= D*D <= (W+2)*L
    for a,b,j in shorten([(D,0,K-D),(0,D,L-D),(0,0,D)],p):
        c = j-a-b
        H = max(abs(a),abs(b))
        E = abs(a*K+b*L+c*D)+5*H
        V = 8*(2*a*(K-D)+b*(L-W))
        delta = abs((V+D//2) % D-D//2)-88*H
        bound = (E << (2*hi)) + (50*7**3*H << (n-2*lo))
        if delta > bound:
            print(lo,hi,delta*4096//D,bound*4096//D+1)
            return
    raise ArithmeticError("no suitable polynomial")


if __name__ == "__main__":
    small()
    print("lower upper distanceLower/4096 errorUpper/4096")
    lo = 66
    while lo < 32770:
        hi = min(2*lo-38,32770)
        band(lo,hi)
        lo = hi
    assert (1 << (2*(lo-1)))-4 >= 1 << 65536
    print("PASS through y=2^32769")

