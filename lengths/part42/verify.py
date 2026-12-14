"""Exact constituent checks and a sufficient exclusion test for the upper range.
Python >= 3.9, standard library only. Do not use python -O.
Usage: python3 verify.py 4098 4100
"""
import sys
from fractions import Fraction as F
from math import isqrt

if not __debug__:
    raise SystemExit("Run without -O so that all checks are active.")


def bounds():
    # Four-point minor and the Cauchy bounds used in the manuscript.
    lo = F(16,49)*F(48,49)**2*(8-F(17,9))/42525
    hi = F(12+F(1524,49)+F(781,49*9), 3*42525)
    e2, e3 = F(24,10**6), F(62,10**6)
    for j, e in [(2,e2),(3,e3)]:
        assert 2**j * ((1-F(2,1024**2))**(-j-1)-1) < e
    loss = (F(1,8)+F(1,7))*e2 + F(1,4)*e3 + 2*e2*e3
    assert loss < F(24,10**6) < F(4,10**5) < lo
    assert hi + loss < F(1,2400)
    assert 64*300 > 128**2
    # Two-point cap. Lower bounds for h1,h2 and the curvature.
    a = 1-F(3,1024)
    s = F(3,1000)
    assert s*s > F(6,1021*1022)
    assert a**5-s > F(98,100) and 1/(a-s) < F(102,100)
    d = F(2,1024)
    assert (1+6*d)*F(102,100) < F(104,100)
    assert F(98,100) - 4*d*F(102,100)/3 - 2*d/10 - d*d/3 > F(97,100)
    assert (F(97,100)**2 - F(1004,1000)*F(104,100))/3 + F(8,100)*F(97,100) > F(4,100)
    for j in (1,2):
        assert 6*4**j*((1-F(4,1024**2))**(-j-1)-1) < F(2,1000)
    assert F(2,256)+F(1024,256**2) < F(1,16)


def scaled_tail(k):
    # sqrt(prod_j (1 - 4*(2j-1)^2*x)), via triangular convolution.
    h = k//2
    nu = 1 if h % 2 else 2
    j = (h+nu)//2
    f = [1]+[0]*(j+1)
    for i in range(1,h+1):
        v = 4*(2*i-1)**2
        for n in range(min(i,j+1),0,-1):
            f[n] -= v*f[n-1]
    s = [1]
    for n in range(1,j+2):
        v = f[n] - 2*sum(s[i]*s[n-i] for i in range(1,(n+1)//2))
        if not n%2:
            v -= s[n//2]**2
        assert v%2 == 0
        s.append(v//2)
    assert s[j] < 0 and s[j+1] < 0
    C = F(-s[j] * 2**h, 4**j)
    return nu, C, F(s[j+1],4*k*k*s[j])


def power_bounds(v,h,scale):
    """Enclose scale*(v/scale)**h by integer endpoints."""
    low = high = scale
    for bit in bin(h)[2:]:
        low = low*low//scale
        high = (high*high + scale-1)//scale
        if bit == "1":
            low = low*v//scale
            high = (high*v+scale-1)//scale
    return low,high


def lam_interval(h,bits):
    # Fixed-point Newton iteration proposes a bracket. Only integer
    # comparisons with directed rounding certify the returned interval.
    n, v = 0, 1
    while n < bits:
        nxt = min(bits, max(48, 2*n))
        v <<= nxt-n
        n = nxt
        scale = 1<<n
        for _ in range(16):
            low,high = power_bounds(v,h,scale)
            v = (v*(h-1) + 4*v*scale//(low+high))//h
            if abs(low-2*scale) <= 256*h:
                break
    rad = 4
    while rad < scale//2:
        if (power_bounds(v-rad,h,scale)[1] < 2*scale and
                power_bounds(v+rad,h,scale)[0] > 2*scale):
            return F(v-rad,scale),F(v+rad,scale)
        rad *= 2
    raise ArithmeticError("root bracket failed")


def ceil_cuberoot(x):
    v = 1 << ((x.numerator.bit_length()+2)//3)
    n = x.numerator//x.denominator
    while True:
        y = (2*v+n//(v*v))//3
        if y>=v:
            break
        v=y
    if v**3 < x:
        v += 1
    assert (v-1)**3 < x <= v**3
    return v


def convergent(x,T):
    # Last regular convergent with denominator at most T.
    a,b = x.numerator,x.denominator
    pp,p,qq,q = 0,1,1,0
    while b:
        t,r=divmod(a,b)
        if t*q+qq>T:
            break
        pp,p,qq,q = p,t*p+pp,q,t*q+qq
        a,b=b,r
    return p,q


def cert(k,return_T=False):
    """Prove exclusion for Y >= 16*k*ceil(C**(1/3)) if the line misses.
    An inconclusive result is never counted as exclusion.
    """
    assert k>=1024 and k%2==0
    nu,C,h1=scaled_tail(k)
    assert F(98,100) <= h1 <= F(102,100)
    T=ceil_cuberoot(C)
    a=F(k*k-1,3*k*k)
    lo,hi=lam_interval(k//2, 4*T.bit_length()+40)
    assert 1<lo<hi<1+F(2,k)
    # Monotone enclosure of B0, ell and B1.
    B0m,B0p = 2-lo**(-nu),2-hi**(-nu)
    em,ep=(lo-1/lo)/2,(hi-1/hi)/2
    B1m=(2-lo**(-nu-2))*h1 - nu*lo**(-nu)*a*(1-hi**(-2))/2
    B1p=(2-hi**(-nu-2))*h1 - nu*hi**(-nu)*a*(1-lo**(-2))/2
    assert F(97,100)<=B1m<=B1p<=F(104,100)
    sm=lo-ep*a*B0p/B1m
    sp=hi-em*a*B0m/B1p
    p,q=convergent(sm,T)
    assert 1<=q<=T and abs(p)<=3*q
    assert -F(1,T)<=q*sm-p<=q*sp-p<=F(1,T)
    assert q*lo>p
    # All possible integers qV-pU must be within 1/16 of the interval.
    x=C*B0m*(q*lo-p)
    y=C*B0p*(q*hi-p)
    assert x<=y<x+F(1,10**6)
    lower=min(x-(x//1), (x//1)+1-y)
    status="excluded" if lower>F(1,16) else "inconclusive"
    print("k=%d  T_bits=%d  q_bits=%d  distance>= %d/1000000  %s" %
          (k, T.bit_length(), q.bit_length(), (10**6*lower)//1, status),flush=True)
    return (status,T) if return_T else status


def self_test():
    bounds()
    # Independent coefficient check via the logarithmic derivative.
    for k in range(10,150,2):
        nu,C,h1=scaled_tail(k)
        h=k//2
        j=(h+nu)//2
        m=[sum(a**(2*i) for a in range(1,k,2)) for i in range(j+2)]
        s=[F(1)]
        for i in range(1,j+2):
            s.append(-sum(m[l]*s[i-l] for l in range(1,i+1))/(2*i))
        assert C==-s[j]*2**h and h1==s[j+1]/(k*k*s[j])
        ll,hh=lam_interval(h,100)
        assert ll**h < 2 < hh**h
    # Deliberate near-integers must survive the distance test.
    for x,y in [(F(63,64),F(65,64)),(F(129,64),F(130,64))]:
        assert min(x-x//1,x//1+1-y) <= F(1,16)
    print("Coefficient, bracket and rational bound checks passed.",flush=True)


if __name__=="__main__":
    self_test()
    for arg in sys.argv[1:]:
        cert(int(arg))

