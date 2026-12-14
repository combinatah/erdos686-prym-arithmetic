"""Exact synthetic checks for the local branch and the simultaneous test."""
from math import gcd, lcm, prod
from fractions import Fraction as Q

if not __debug__:
    raise SystemExit("enable assertions")


def block(k, z):
    return prod(z+i for i in range(1,k+1))


def derivatives(k, i):
    # First and second Taylor coefficients at -i.
    diffs = [h-i for h in range(1,k+1) if h != i]
    v = prod(diffs)
    return v, sum(v//d for d in diffs)


def rough(z, k):
    for f in range(2,k+1):
        while z % f == 0:
            z //= f
    return z


def jets():
    counts = [0,0,0,0]
    for k in range(2,10):
        for n in range(2,38):
            for m in range(n+k,n+k+17):
                # Control with a known exact point. Ratios vary.
                M,N = block(k,m),block(k,n)
                A,B = N//gcd(M,N), M//gcd(M,N)
                R,C,cap = 1,1,1
                for i in range(1,k+1):
                    for j in range(1,k+1):
                        x,y = m+i,n+j
                        r = rough(gcd(x,y),k)
                        if r == 1 or gcd(r,A*B)!=1:
                            continue
                        assert gcd(R,r)==gcd(r,x//r)==gcd(r,y//r)==1
                        R *= r
                        f,h = derivatives(k,i)
                        g,l = derivatives(k,j)
                        v = Q(A*f,B*g)
                        w = (A*h-B*l*v*v)/(B*g)
                        assert (y-v*x-w*x*x).numerator % r**3 == 0
                        # H = (y*(X+i) - x*(Y+j))/gcd(x,y), K = Y-n.
                        # On the local graph the jets start at orders 1 and 0.
                        a,b,c,d = (y-x*v)/gcd(x,y),-x*w/gcd(x,y),Q(-y),v
                        assert a and gcd(a.denominator*b.denominator*d.denominator,r)==1
                        assert (a+b*x).numerator % r**2 == 0
                        assert (c+d*x).numerator % r**2 == 0
                        D = abs((a*d-b*c).numerator)
                        assert D % r**2 == 0
                        e1 = lcm(a.denominator,b.denominator)
                        e2 = lcm(c.denominator,d.denominator)
                        aa,bb,cc,dd = map(int,(e1*a,e1*b,e2*c,e2*d))
                        local = rough(gcd(aa*aa,cc*cc,aa*dd-bb*cc),k)
                        assert local % r**2 == 0
                        cap = lcm(cap,local)
                        if D:
                            C = lcm(C,D)
                        else:
                            C = 0
                        for t in (1,2,5):
                            # H^t has leading terms a^t and t*a^(t-1)*b.
                            assert (x**t*(a**t+x*t*a**(t-1)*b)).numerator % r**(t+2)==0
                        counts[0] += 1
                        counts[1] += int(any(r%(p*p)==0 for p in range(k+1,r+1)))
                        counts[2] += int(D != 0 and D % r**3 != 0)
                assert C % (R*R) == cap % (R*R) == 0
                counts[3] += int(R>1 and C>0)
    assert all(counts)
    print("cells, nonsquarefree labels, cube failures, nonzero global checks:", counts)


def strict():
    # Pairs with separate simple roots of valuation one but no shared lift.
    for p in (5,7,11,13,17,19):
        for a in range(1,p):
            for c in range(1,p):
                D = p*a-p*c
                assert (D % (p*p) == 0) == (a == c)
    print("strict two-jet examples PASS")


if __name__ == "__main__":
    jets()
    strict()
