"""Exact constituent checks, Python 3.9+. No global search."""
from fractions import Fraction as Q
from math import factorial as fac, lcm, comb, gcd
from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parents[1]/"part46"))
from check_contact import branch, mul, shifted

if not __debug__:
    raise SystemExit("Enable assertions.")


def newton(x,d):
    v=[Q(1)]+[Q(0)]*(len(x)-1)
    for a in range(d):
        v=[t/(a+1) for t in mul(v,[x[0]-a]+x[1:])]
    return v


def layers():
    count=carry=0
    for k in range(2,81):
        M=lcm(*range(1,k+1))
        assert M<=2**(4*k)
        for r in range(k):
            for b in range(3*k):
                h=r+b
                D=fac(k)**(h//k)*fac(h%k)
                d=fac(k)**(b//k)*fac(b%k)*fac(r)
                for num,den in ((M*d,D),(M*D,d)):
                    assert num%den==0 and 0<num//den<=M*2**k
                count+=1
                carry+=r+b%k>=k
    print("layers and carries",count,carry)


def local():
    total=den=nonint=0
    for k in range(2,13):
        f=shifted(k,0)
        M=lcm(*range(1,k+1))
        for j in range(1,k+1):
            for i in range(1,k+1):
                root=branch(k,i,j,5)
                x=[c*M**(2*r) for r,c in enumerate(root)]
                assert all(c.denominator==1 and c%M==0 for c in x[1:])
                y=[-j,M*M,0,0,0]
                for u in [x,y]:
                    for d in range(k+1):
                        assert all(c.denominator==1 for c in newton(u,d))
                        total+=1
                if k%3:
                    continue
                # Planted overlapping ratio-four pairs.
                m,n=k//3,k//3-1
                v=[Q(0)]*5
                # K(m,t) = sum_a f[a] sum_{b<a} m^(a-1-b) xi^b.
                power=[Q(1),0,0,0,0]
                for b in range(k):
                    c=sum(f[a]*m**(a-1-b) for a in range(b+1,k+1))
                    v=[s+c*t for s,t in zip(v,power)]
                    power=mul(power,root)
                for l in range(1,6):
                    value=sum(v[b]*Q(M**(2*l),(n+j)**(l-b)) for b in range(l))
                    assert (value*gcd(m+i,n+j)**l).denominator==1
                    den+=1
                    nonint+=value.denominator!=1
    print("Newton jets, pole values, nonintegral",total,den,nonint)


def moments():
    # At order t=0 use finite differences of point masses
    # on a rectangle. Their first nonzero moment is in degree a+b.
    count=0
    for k in range(3,13):
        f=shifted(k,0)
        for a in range(k):
            for b in range(k):
                def moment(h,d):
                    return sum((-1)**i*comb(d,i)*(-1-i)**h for i in range(d+1))
                # Laurent layer k-2-h in K(X,0)/(Y+j) for X=T Y
                for h in range(a+b+1):
                    for r in range(k):
                        s=h-(k-1-r)
                        if s<0: continue
                        got=sum(f[r+1+t]*moment(t,a) for t in range(k-r))*moment(s,b)
                        want=fac(a)*fac(b) if h==a+b and r==k-1-a else 0
                        assert got==want
                        count+=1
    print("Laurent coefficients",count)


def rounding():
    tested=0
    for k in (64,65,100,257,511,1024,2001,4096):
        for den in range(1,9):
            for tail in (0,1,2,7):
                z=[Q(1,den)]*(den*(k-tail))+[Q(tail,23)]*23
                e=sum(t*t for t in z)
                if e<64: continue
                d=-(-16*k//e)
                y=[2*d*t/e for t in z]
                b=[int(v) for v in y]
                order=sorted((i for i,v in enumerate(y) if b[i]<v),
                             key=lambda i:-z[i])
                for i in order[:int(sum(y))-sum(b)]:
                    b[i]+=1
                assert 16<=d<=17*k/e and 2*d<k
                assert 8*sum(b)<=d*d
                assert sum(a*t for a,t in zip(b,z))>=2*d-1
                assert sum(a*(a-1) for a in b)*e<=8*d*d
                tested+=1
    print("contact rounding",tested)


rounding()
layers()
local()
moments()
print("PASS")
