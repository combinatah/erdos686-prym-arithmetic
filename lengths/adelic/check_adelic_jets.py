from math import comb, prod
from fractions import Fraction
from random import Random
from decimal import Decimal, localcontext

rng = Random(686)
counts = dict(tensor=0, jet=0, partial_certificate=0, fixed_signature=0)

def F(k,t):
    return prod(t+i for i in range(k))

def coefficients(k,i):
    a=[1]
    for r in range(k):
        b=[0]*(len(a)+1)
        for l,c in enumerate(a):
            b[l]+=(r-i)*c
            b[l+1]+=c
        a=b
    return a

for t in range(0,151):
    exps=[b+2*c for a in range(t+1) for b in range(t-a+1) for c in [t-a-b]]
    assert len(exps)==comb(t+2,2)
    assert sum(exps)==t*comb(t+2,2)
    assert min(exps)==0
    counts['tensor']+=1

for _ in range(5000):
    k=rng.randrange(2,81); i=rng.randrange(k); h=rng.randrange(1,k+4)
    q=rng.randrange(2,101); z=q*rng.randrange(-1000,1001)
    coeff=coefficients(k,i)
    trunc=sum(a*z**l for l,a in enumerate(coeff[:h]))
    assert (F(k,z-i)-trunc)%q**h==0
    counts['jet']+=1

# All archimedean membership and residual bounds use integer comparisons.
# Test n >= k^2, 0 < (alpha-1)Y-d < 3k/(8n).
for k in range(3,34):
    for n in range(k*k,k*k+1200):
        Y2=2*n+k-1
        lo,hi=0,2*n
        while hi-lo>1:
            mid=(lo+hi)//2
            if (Y2+2*mid)**k < 4*Y2**k: lo=mid
            else: hi=mid
        d=lo
        # Upper endpoint of the proposed error interval exceeds alpha iff:
        if (4*n*(Y2+2*d)+3*k)**k <= 4*(4*n*Y2)**k: continue
        if d<k: continue
        assert abs(F(k,n+d)-4*F(k,n))<4*k*k*n**(k-2)
        counts['partial_certificate']+=1

# Construct approximate pairs using rational approximations to the rotation.
# Exact rational-power inequalities certify the output against the true alpha.
def convergents(x):
    p0,p1,q0,q1=0,1,1,0
    while x.denominator!=0:
        a=x.numerator//x.denominator
        p0,p1=p1,a*p1+p0; q0,q1=q1,a*q1+q0
        yield p1,q1
        rem=x-a
        if not rem: break
        x=1/rem

def error_gt(k,n,d,C):
    # (alpha-1)Y-d > C/n, C integer
    Y2=2*n+k-1
    return (n*(Y2+2*d)+2*C)**k < 4*(n*Y2)**k

def error_lt(k,n,d,C):
    Y2=2*n+k-1
    return (n*(Y2+2*d)+2*C)**k > 4*(n*Y2)**k

with localcontext() as ctx:
    ctx.prec=100
    for _ in range(150):
        k=rng.randrange(3,31); Q=rng.randrange(k+1,10*k+1)
        R=rng.randrange(Q); n0=rng.randrange(Q); d0=rng.randrange(Q*Q)
        beta=Fraction(Decimal(4)**(Decimal(1)/Decimal(k))-1)
        theta=(beta-R)/Q
        gamma=(beta*(n0+Fraction(k-1,2))-d0)/(Q*Q)
        for a,b in convergents(theta):
            if not 100*Q<=b<=10**10: continue
            target=Fraction(3,b)-gamma-b*theta
            # nearest integer to b*target; choose j via inverse of a mod b
            w=(b*target+Fraction(1,2)).__floor__()
            j=(w*pow(a,-1,b))%b
            u=b+j
            v=(theta*u+gamma-Fraction(3,b)+Fraction(1,2)).__floor__()
            n=n0+Q*u; d=d0+Q*R*u+Q*Q*v
            assert (n-n0)%Q==0 and (d-d0-R*(n-n0))%(Q*Q)==0
            assert n>=k*k and d>=k
            assert error_gt(k,n,d,Q**3)
            assert error_lt(k,n,d,10*Q**3)
            assert F(k,n+d)<4*F(k,n)
            counts['fixed_signature']+=1
            break
for key,value in counts.items(): print(f'{key}: {value:,}')
print(f'total: {sum(counts.values()):,}')
