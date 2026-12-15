"""Verify a lower.py --save file using exact rational arithmetic.
Usage: python3 replay_lower.py FIRST LAST STEP < rows.txt
"""
import sys
from fractions import Fraction as Q


def need(condition):
    if not condition:
        raise ValueError("invalid lower certificate")


def bracket(k, L):
    # Scan binary exponent left to right, rounded against the desired inequality.
    S, W = 1 << 448, 1 << 512
    need(S < L-1 < L+1 < 2*S)
    for sign in [-1, 1]:
        x = (L+sign) << 64
        val = W
        bias = W-1 if sign < 0 else 0
        for bit in bin(k)[2:]:
            val = (val*val + bias)//W
            if bit == '1':
                val = (val*x + bias)//W
        need(sign*(val-4*W) > 0)
    return Q(L, S), Q(1, S)


def verify(k, stream):
    line = list(map(int, stream.readline().split()))
    n, L, count = line[:3]
    need(k == n and count > 0 and len(line) == 3+4*count)
    l, delta = bracket(k, L)
    C = (k*k-1)*(l-1/l)/6
    D = ((k*k-1)*(3*k*k-7)*(l-l**(-3))/60
         - C*C/(2*l) - (k*k-1)*C/(3*l*l))
    N = int(2*k/(l+delta-1))
    first = N
    need(5*N >= 6*k*k)
    for pos in range(3, len(line), 4):
        U, a, b, c = line[pos:pos+4]
        need(N < U)
        # Expand in the ordinary monomial basis before evaluation.
        B, E = b-2*a, c+a-b
        value = (a*l+B)*l+E
        slope = 2*a*l+B
        phase = C*slope
        R = a*C*C-D*slope
        M = 4
        if k%2 == 0:
            need(a%2 == 0 and b%4 == 0)
            phase += c
            M = 8
        dist = min(phase % M, (-phase) % M)
        err = (1+abs(a)+abs(b)+abs(c))*delta
        need(dist-4*k**2*err > U**2*(abs(value)+2*err) + (abs(R)+50*k**4*err)/N**2
             + k**4*(abs(a)+k*(abs(slope)+2*err))/N**4)
        N = U
    end = 3*(k-1).bit_length()+32
    need(N >= 2**end)
    print("CHECK", k, first, end, count, flush=True)


if __name__ == "__main__":
    first, last, step = map(int, sys.argv[1:])
    need(5 <= first <= last and step >= 1)
    for k in range(first, last+1, step):
        verify(k, sys.stdin)
    need(not sys.stdin.read().strip())
