"""Exact checks of Runge denominators, fixed divisors, and Newton interpolation bounds.
These are constituent tests, not a solution search."""
from fractions import Fraction as Q
from math import comb, factorial, gcd, lcm
from functools import reduce

def vp(x,p):
    assert x
    a=0
    while x%p==0:x//=p;a+=1
    return a

def vf(n,p):
    v=0
    while n:n//=p;v+=n
    return v

def primes(n):
    return [p for p in range(2,n+1) if all(p%j for j in range(2,int(p**.5)+1))]

def poly(h):
    s=h//2
    f=[1]+[0]*s
    for j in range(1,h+1):
        for a in range(s,0,-1):f[a]-=(2*j-1)**2*f[a-1]
    c=[Q(1)]
    for a in range(1,s+1):c.append((Q(f[a])-sum(c[b]*c[a-b] for b in range(1,a)))/2)
    D=lcm(*(a.denominator for a in c))
    coeff=[int(a*D) for a in c]
    def evaluate(n):
        T=2*n+2*h+1
        return sum(a*T**(h-2*j) for j,a in enumerate(coeff))
    return D,coeff,evaluate

def main():
    total=0; stats=[]
    for h in range(1,129):
        D,c,evaluate=poly(h)
        a=h//2
        expected=1 if h%2==0 else 2**(2*a-a.bit_count())
        assert D==expected
        vals=[evaluate(n) for n in range(h+1)]
        g=reduce(gcd,vals,0);assert g>0
        row=vals[:];ds=[]
        while row:
            ds.append(row[0]);row=[y-x for x,y in zip(row,row[1:])]
        assert reduce(gcd,ds,0)==g
        assert all(evaluate(n)%g==0 for n in (-2*h-3,-h,-1,h+1,h+11,3*h+7))
        if h%2:assert g%2==1
        else:
            assert vp(g,2)>=a+a.bit_count()
            if h%8==0:assert vp(g,2)>=3*h//2
        assert g%2**vp(g,2) == 0
        oddg=g//2**vp(g,2)
        nu=1 if h%2 else 2
        N=(h-nu)//2
        rem=oddg
        for p in primes(h):
            if p==2:continue
            v=vf(h,p) if h%p==0 else vf(N,p)
            if rem%p==0:
                e=vp(rem,p);assert e<=v;rem//=p**e
            if h%p==0:assert g%p**min(2*vp(h,p),vf(h,p))==0
        assert rem==1
        if h in (3,5,8,16,32,64,127,128):stats.append((2*h,D,g))
        total+=1
    # Check finite-difference derivative criterion using integer monomials.
    for p in (3,5,7,11):
        for r in range(0,12):
            for j in range(r,18):
                s=sum((-1)**(r-i)*comb(r,i)*i**j for i in range(r+1))
                assert s%factorial(r)==0
                if r==j:assert s==factorial(r)
    # Check Newton basis coefficient bound in one variable product; independent of interpolation.
    checks=0
    for k in range(2,20):
        coeffs=[[1]]
        for a in range(1,k+1):
            old=coeffs[-1];c=[0]*(a+1)
            for j,v in enumerate(old):c[j]+=(k-a+1)*v;c[j+1]+=v
            coeffs.append(c)
        for d in range(1,k+1):
            for a in range(d+1):
                for b in range(d-a+1):
                    scale=factorial(d)//(factorial(a)*factorial(b))
                    for i,x in enumerate(coeffs[a]):
                        for j,y in enumerate(coeffs[b]):
                            assert abs(scale*x*y)<=4**d*k**(d-i-j);checks+=1
    print(f'{total} Runge denominator/fixed-divisor tests, {checks} Newton coefficient tests passed')
    for k,D,g in stats:print(f'k={k}, D={D}, gcd={g}')
if __name__=='__main__':main()
