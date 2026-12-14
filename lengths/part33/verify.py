"""Exact constituent checks, not a search for Diophantine solutions."""
from math import comb, gcd, lcm, prod
from fractions import Fraction
from sympy import symbols, Poly, ZZ, resultant, discriminant
from itertools import product
X,Y,T=symbols('X Y T')
critical=0
for b in range(5,15):
    G=Poly(prod(X+2*j-b-1 for j in range(1,b+1)), X, domain=ZZ)
    if b%2==0:
        assert all(G.nth(j)==0 for j in range(1,b+1,2))
        H=Poly(sum(G.nth(2*j)*X**j for j in range(b//2+1)),X,domain=ZZ)
    else:H=G
    R=Poly(resultant(H.diff().as_expr(),T-H.as_expr(),X),T,domain=ZZ)
    assert R.degree()==H.degree()-1 and discriminant(R.as_expr(),T)!=0 and R.nth(0)!=0
    coeff=R.all_coeffs(); assert coeff[1]**2-2*coeff[0]*coeff[2]>0
    if b%2==0:assert resultant(R.as_expr(),R.as_expr().subs(T,-T),T)!=0
    else:assert R.as_expr().subs(T,-T)==R.as_expr()
    critical+=1
assert critical==10
print('critical polynomial checks',critical)
num=0
for k in range(2,41):
    H=[sum((Fraction(1,l-i) for l in range(1,k+1) if l!=i),Fraction()) for i in range(1,k+1)]
    for i in range(1,k):
        for j in range(i+1,k+1):
            d=j-i; D=lcm(*range(1,d+1))
            x=Fraction(comb(k-i,d),comb(j-1,d))
            assert x==Fraction(comb(k-1,j-1),comb(k-1,i-1))
            a,b=x.numerator,x.denominator
            assert max(a,b)<=comb(k,d)
            z=H[i-1]-H[j-1]
            assert z==sum((Fraction(1,l)+Fraction(1,k-l) for l in range(i,j)),Fraction())>0
            assert (comb(j-1,d)*comb(k-i,d)*D**2)%z.denominator==0
            assert z.numerator<=2*d*comb(k,d)**2*D**2
            num+=1
assert num==10660
print('binomial and harmonic denominator checks',num)
def mul(a,b,N,q):return [sum(a[j]*b[i-j] for j in range(i+1))%q for i in range(N)]
def comp(f,u,N,q):
    z=[1]+[0]*(N-1);out=[0]*N
    for c in f:
        if c:out=[(a+c*b)%q for a,b in zip(out,z)]
        z=mul(z,u,N,q)
    return out
def G(k,i,p,N):
    q=p*p;out=[1]+[0]*(N-1)
    for l in range(1,k+1):
        if l==i:continue
        d=l-i
        c=pow(d//p,-1,q) if d%p==0 else p*pow(d,-1,q)%q
        out=mul(out,[1,c]+[0]*(N-2),N,q)
    return [0]+out[:-1]
def invbranch(f,g,N,q):
    u=[0]*N
    for i in range(1,N):u[i]=(g[i]-comp(f,u,N,q)[i])%q
    assert comp(f,u,N,q)==g
    return u
count=0
for k,p in [(26,7),(38,11),(55,13),(73,17),(98,19)]:
    q=p*p;N=8
    for i,j in product(range(1,k+1),repeat=2):
        if i>=j:continue
        I=list(range((i-1)%p+1,k+1,p));J=list(range((j-1)%p+1,k+1,p))
        if len(I)!=len(J) or I.index(i)!=J.index(j):continue
        h=sum((Fraction(1,l)+Fraction(1,k-l) for l in range(i,j)),Fraction())
        assert h.denominator%p!=0
        alpha=-h.numerator*pow(h.denominator,-1,p)%p
        f,g=G(k,i,p,N),G(k,j,p,N)
        u=invbranch(f,g,N,q)
        v=[0,1]+[0]*(N-2)
        assert all((a-b)%p==0 for a,b in zip(u,v))
        w=[((a-b)%q)//p for a,b in zip(u,v)]
        S=[x%p for x in f];Sp=[(a+1)*S[a+1]%p for a in range(N-1)]+[0]
        assert mul(Sp,w,N,p)==[0]+[alpha*x%p for x in S[:-1]]
        count+=1
assert count==1255
print('transverse formal congruence checks',count)
for b in range(3,20):
    for a in range(1,b+1):
        S=Poly(prod(X+j-a for j in range(1,b+1)),X, modulus=101)
        assert S.diff().gcd(Poly(X,X,modulus=101)*S).degree()==0
print('transverse denominator coprimality checks',sum(range(3,20)))
for t in range(2,100):
    D=16*t; a=D*D//4
    assert a>=4*t*D and 2*a<=(D+1)*(D+2)//2
    J=40*D*D*(D.bit_length()+1)+1
    D1=8*(J+4*t); a1=D1*D1//4
    assert a1-D1*J>=4*t*D1 and 2*a1<=(D1+1)*(D1+2)//2
print('interpolation degree budgets',98)
print('All Part XXXIII finite constituent checks passed.')
