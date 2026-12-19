"""Second replay of the large range in Continued-Fraction-Gap.tex.

Uses a different atanh identity, normalizes q_i <= Q < q_{i+1},
and bounds the approximation error by opposite corners of a rectangle.
Only Python integer operations. This replay is for k >= 16384.
"""
from math import gcd, isqrt
from collections import Counter


def ln2_box(N):
    # ln 2 = 2*(atanh(1/5)+atanh(1/7)).
    l, err = 0, 0
    for r in [5, 7]:
        s = (2*N)//r
        j = 1
        while s > 0:
            l += s//j
            s //= r*r
            j += 2
            err += 1
        err += 2
    return l, l+err


def replay():
    scale = 10**20
    top = 2**65536
    N = top*top*10**50
    L, R = ln2_box(N)
    assert 69314718055994530941*N < L*scale < R*scale < 69314718055994530942*N
    # Work at the UPPER endpoint. Consecutive convergents have
    # alternating signed errors throughout the entire enclosure.
    last, cur = N, R
    h, p, r, q = 1, 0, 0, 1
    C = Counter()
    while q <= 48*top:
        digit, new = divmod(last, cur)
        qq = r+q*digit
        assert new > qq*(R-L) and cur > q*(R-L) and last > r*(R-L)
        # Bound x=q_prev/q and y=|q*alpha-p|/|q_prev*alpha-p_prev|.
        x = r*scale//q
        yl = (cur-q*(R-L))*scale//(last+r*(R-L))
        yh = 1+(cur+q*(R-L))*scale//(last-r*(R-L))
        # W=(a+b*x)(a*y-b)/(1+x*y), increasing in y, decreasing in x.
        dl = (x+1)*yl+scale**2
        dh = x*yh+scale**2
        even = C['indices'] % 2 == 0
        # Use a looser interval than the first program, rounded out.
        H = min(10**9, max(16384, q//48))
        ell = 23104906018664843647-(3*scale+H-1)//H
        upp = 23104906018664843648+(3*scale+H-1)//H
        assert 0 < ell < upp < scale//4
        for j in range(257):
            b = -j if even else j+1
            e, f = sorted((b*x, b*(x+1)))
            # 1 <= t=a+b*r/q < digit+1, and j*t < 256 for j>0.
            max_t = min(digit+1, 256//j+1) if j else digit+1
            for a in range(1-f//scale, max_t-e//scale+1):
                # Corners, before applying the sign (-1)^i
                left = (a*scale+b*(x+1))*(a*yl-b*scale)
                right = (a*scale+b*x)*(a*yh-b*scale)
                if even:
                    lo, hi = left*scale//dl, 1+right*scale//dh
                else:
                    lo, hi = -right*scale//dh, 1+(-left)*scale//dl
                assert lo <= hi
                C['pairs'] += 1
                if hi < ell:
                    continue
                lower = isqrt(max(0,lo-1)//upp)+1
                upper = min(32, isqrt(hi//ell))
                for c in range(lower, upper+1):
                    C['overlaps'] += 1
                    A, Q = a*p+b*h, a*q+b*r
                    k, rem = divmod(A, c)
                    if (rem or k < 16384 or k > top or Q < q or Q >= qq
                            or Q <= A or 2*Q >= 3*A or (Q+c) % 2
                            or gcd((Q-c)//2, c) != 1):
                        continue
                    C['refinements'] += 1
                    M = min(10**9, k)
                    assert (3*M*hi < (69314718055994530941*M-9*scale)*c*c
                            or 3*M*lo > (69314718055994530942*M+9*scale)*c*c)
        h, p, r, q = p, h+p*digit, q, qq
        last, cur = cur, new
        C['indices'] += 1
        if C['indices'] % 10000 == 0:
            print(C['indices'], q.bit_length(), flush=True)
    print(dict(C), "survivors 0")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Assertions must be enabled")
    replay()
