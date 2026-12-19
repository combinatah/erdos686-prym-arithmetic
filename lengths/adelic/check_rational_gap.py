"""Rational effective lengths in Explicit-Prime-Separation.tex.

Covers every positive integer denominator <= 48 * 2**65536.
No coprimality assumptions. Adapted from replay_continued_fraction_gap.py.
"""
from math import isqrt
from fractions import Fraction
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


def refine(A, Q, c):
    """Exact bounds on (A/c) atanh(c/Q) and ln 2."""
    z = Fraction(c, Q)
    K = Fraction(A, c)
    low = K*sum(z**j/j for j in range(1, 49, 2))
    high = low+K*z**49/(49*(1-z*z))
    a0 = Fraction(693147180559945309417232, 10**24)
    a1 = a0+Fraction(1, 10**24)
    tol = Fraction(1, 10**20)/K**2
    return high+tol < a0 or low-tol > a1


def replay():
    scale = 10**24
    top = 2**65536
    N = top*top*10**50
    L, R = ln2_box(N)
    assert 693147180559945309417232*N < L*scale < R*scale < 693147180559945309417233*N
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
        # No restriction on divisibility or parity. Round outwards.
        H = max(3, min(10**12, q//48))
        radius = (scale+12*H*H-1)//(12*H*H)+scale//10**18
        ell = 231049060186648436472410-radius
        upp = 231049060186648436472411+radius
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
                    if q <= Q < qq and Q <= 48*top:
                        if A < 3*c or A > top*c or Q <= A or 2*Q >= 3*A:
                            continue
                        C['refinements'] += 1
                        assert A < 10**7
                        C['max_A'] = max(C['max_A'], A)
                        if not refine(A, Q, c):
                            C['hits'] += 1
                            print(C['indices'], Q.bit_length(), c, A, Q, flush=True)
        h, p, r, q = p, h+p*digit, q, qq
        last, cur = cur, new
        C['indices'] += 1
        if C['indices'] % 10000 == 0:
            print(C['indices'], q.bit_length(), flush=True)
    print(dict(C))
    assert C["hits"] == 0


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Assertions must be enabled")
    replay()

