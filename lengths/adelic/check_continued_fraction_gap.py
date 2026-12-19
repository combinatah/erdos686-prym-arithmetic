"""A continued-fraction exclusion for large matched divisors in Erdos 686.

Python 3, pure integer arithmetic. All errors are enclosed outwards.
The large run is the default. No assumption about the height of odd
length points is used beyond the one in the statement being checked.
"""
from collections import Counter
from math import gcd, isqrt

W = 1 << 60


def log2_bounds(precision):
    # Return an interval for 2**precision * log(2). Each positive term
    # is rounded down once. After the last term the tail is < 9/8.
    s = (2 << precision)//3
    z, j = 0, 0
    while s:
        z += s//(2*j+1)
        s //= 9
        j += 1
    return z, z+j+2


def ceiling(x, y):
    return -(-x//y)


def apart(k, Q, c, n0):
    # Is |c/Q - tanh(log(2)/k)| > k/n0? Compare kth powers.
    M = n0*Q
    lo, hi = n0*c-k*Q, n0*c+k*Q
    assert 0 < lo < hi < M
    return (pow(M+hi, k) < 4*pow(M-hi, k) or
            pow(M+lo, k) > 4*pow(M-lo, k))


def initial_lengths():
    # For k>=3 we have 2/3 < k*tanh(log(2)/k) < .694.
    # For Q>kc and |c/Q-theta|<=k/2^100, 2Q < 3kc follows.
    # As Q increases the ratio decreases. Check the straddling pair.
    checks = 0
    for k in range(3, 256):
        for c in range(1, 47):
            u, v = k*c, (3*k*c+1)//2
            assert pow(u+c, k) > 4*pow(u-c, k)
            assert pow(v+c, k) < 4*pow(v-c, k)
            while v-u > 1:
                w = (v+u)//2
                if pow(w+c, k) > 4*pow(w-c, k):
                    u = w
                else:
                    v = w
            assert apart(k, u, c, 1 << 100) and apart(k, v, c, 1 << 100)
            checks += 1
    return checks


def scan(bits=65536, dmax=32, first=256, cap=10**9, trace=False):
    """Enclose every possible Q^2*(log(2)-kc/Q), where c<=dmax."""
    assert first >= 256 and cap >= 256
    # Q < 3*c*k/2, so the last selected convergent has q_i < 3*dmax*2^bits.
    limit = (3*dmax) << bits
    precision = 2*bits+160
    factor = 1 << precision
    zl, zh = log2_bounds(precision)
    alpha_lo = (zl*W)//factor
    alpha_hi = ceiling(zh*W, factor)
    assert 690*W < 1000*alpha_lo < 1000*alpha_hi < 694*W
    assert 4*(alpha_hi*min(first, cap)+9*W) < 3*min(first, cap)*W
    # Euclidean algorithm for zl/factor. qn is always the NEXT denominator.
    prev, q, old, r = 0, 1, factor, zl
    p0, p1, index = 1, 0, 0
    counts = Counter()
    misses = []
    while q <= limit:
        digit, rem = divmod(old, r)
        qn = digit*q+prev
        # The signed errors at BOTH endpoints alternate in sign through qn.
        assert digit >= 1 and r > q*(zh-zl) and rem > qn*(zh-zl)
        assert 2*limit.bit_length()+1+(zh-zl).bit_length()+60 <= precision
        # rho=q_{i-1}/q_i and beta=q_i |q_i alpha-p_i|. Truncate the
        # positive numerator at precision chosen relative to q_i.
        x = (prev*W)//q
        shift = max(0, precision-q.bit_length()-65)
        y = (q*(r >> shift)) >> (precision-shift-60)
        yl, yh = max(0, y-1), y+2
        assert q.bit_length()+shift+65 <= precision
        # True t=Q/q_i obeys 1/2 <= t < qn/(2*q). Also k>q/(3*dmax).
        minheight = min(cap, max(first, q//(3*dmax)))
        low = (alpha_lo*minheight-9*W)*W**2//(3*minheight)
        high = ceiling((alpha_hi*minheight+9*W)*W**2, 3*minheight)
        assert high*4 < W**3
        targets = [(c*c*low, c*c*high, c) for c in range(1, dmax+1)]
        mat = W*W
        # t=a+b*rho. The scaled error is (-1)^i t (t*beta-b).
        # b<=0 for even i and b>=1 for odd i. If b is nonzero,
        # t < dmax**2/(4*|b|-2) since 0<t*beta<1/2.
        for j in range(index % 2, (dmax**2+1)//2+1):
            b = j if index % 2 else -j
            u, v = sorted((b*x, b*(x+1)))
            left = ceiling(W//2-v, W)
            right = ((digit+1)*W//2-u)//W
            if j:
                right = min(right, ((dmax*dmax*W)//(4*j-2)-u)//W)
            else:
                # For b=0 we have a^2*beta < dmax**2/4.
                assert yl > 0
                right = min(right, isqrt(dmax*dmax*W//(4*yl)))
            for a in range(left, right+1):
                tl, th = a*W+u, a*W+v
                if index % 2:
                    lo, hi = tl*(j*mat-th*yh), th*(j*mat-tl*yl)
                else:
                    lo, hi = tl*(tl*yl+j*mat), th*(th*yh+j*mat)
                assert 0 < tl <= th and lo <= hi
                counts['coefficient_pairs'] += 1
                c0 = isqrt(max(lo-1, 0)//high)+1
                for c in range(c0, min(dmax, isqrt(hi//low))+1):
                    lower, upper, _ = targets[c-1]
                    if hi >= lower and lo <= upper:
                        counts["interval_overlaps"] += 1
                        Q = a*q+b*prev
                        A = a*p1+b*p0
                        k, rest = divmod(A, c)
                        if (rest == 0 and first <= k <= 1 << bits
                                and Q > c*k and 2*Q < qn and not (Q-c)%2
                                and 2*Q >= q and 2*Q < 3*c*k
                                and gcd((Q+c)//2, (Q-c)//2) == 1):
                            counts['admissible'] += 1
                            H = min(k, cap)
                            if (hi*3*H < (alpha_lo*H-9*W)*W**2*c*c
                                    or lo*3*H > (alpha_hi*H+9*W)*W**2*c*c):
                                counts['refined'] += 1
                                continue
                            if k < 16384:
                                assert apart(k, Q, c, 1 << 100)
                                counts['power_check'] += 1
                                continue
                            misses.append((index, a, b, c, minheight, q.bit_length()))
                        else:
                            counts["outside_range"] += 1
        counts['convergents'] += 1
        p0, p1 = p1, p0+digit*p1
        index += 1
        old, r, prev, q = r, rem, q, qn
        if trace and index % 5000 == 0:
            print(index, q.bit_length(), len(misses), flush=True)
    counts['remaining'] = len(misses)
    return dict(counts), misses


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError('Run with assertions enabled.')
    print("small (k,c) cases:", initial_lengths(), flush=True)
    data, remaining = scan(trace=True)
    print(data, remaining)
    assert not remaining

