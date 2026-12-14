"""Exact finite-field obstruction to high-ramification quotient pencils.

All line-bundle classes of the genus-two curve over F_11 are represented
by reduced Mumford pairs. Compute the kernel of the cusp-jet Wronskian
map on the exterior square of the space of sections and check Pluecker
relations on every projective vector in that kernel.
No bounded search for integral solutions.
"""
from itertools import product, combinations
from math import comb
from functools import lru_cache
from collections import Counter
from sympy import Poly, symbols, discriminant
from sympy.polys.matrices import DomainMatrix
from sympy import GF
p=11
zero=(0,)*5; one=(1,0,0,0,0); lam=(0,1,0,0,0)
def c(a):return (a%p,0,0,0,0)
def add(a,b):return tuple((x+y)%p for x,y in zip(a,b))
def neg(a):return tuple(-x%p for x in a)
def sub(a,b):return add(a,neg(b))
def scale(a,n):return tuple(n*x%p for x in a)
def mul(a,b):
    v=[0]*5
    for i,x in enumerate(a):
        if x:
            for j,y in enumerate(b):
                k=i+j;v[k%5]+=x*y*(4 if k>=5 else 1)
    return tuple(x%p for x in v)
def power(a,n):
    b=one
    while n:
        if n&1:b=mul(a,b)
        a=mul(a,a);n//=2
    return b
@lru_cache(None)
def inv(a):
    assert a!=zero
    b=power(a,p**5-2);assert mul(a,b)==one;return b

x=symbols('x')
G=[144,64,0,-200,0,64,9]
g=sum(a*x**i for i,a in enumerate(G))
assert Poly(x**5-4,x,modulus=p).is_irreducible
for prime,ds in [(7,[6]),(11,[1,5]),(37,[1,1,1,1,2])]:
    assert discriminant(g,x)%prime!=0
    assert sorted(f.degree() for f,e in Poly(g,x,modulus=prime).factor_list()[1])==ds
def ev(cs,x):return sum(a*x**i for i,a in enumerate(cs))%p
roots=[i for i in range(p) if ev(G,i)==0];assert roots==[6];r=roots[0]
# T=1/(t-r), Z=z/(t-r)^3.
f=[sum(G[i]*comb(i,6-j)*r**(i-(6-j)) for i in range(6-j,7))%p for j in range(6)]
assert f==[9,3,4,10,5,1] and ev(G,r)==0
fp=Poly(sum(a*x**i for i,a in enumerate(f)),x,modulus=p)
assert fp.gcd(fp.diff()).degree()==0
print('odd model',r,f)
T=inv(sub(lam,c(r)));Z=mul(scale(sub(power(lam,3),c(4)),5),power(T,3))
def eval_ext(coefs,z):
    acc=zero
    for a in reversed(coefs):acc=add(mul(acc,z),c(a))
    return acc
assert mul(Z,Z)==eval_ext(f,T)
N=4
def series(cs):
    return [eval_ext([a*comb(i,k) for i,a in enumerate(cs) if i>=k],T) for k in range(N)]
Fser=series(f);Zser=[Z]
for n in range(1,N):
    temp=Fser[n]
    for j in range(1,n):temp=sub(temp,mul(Zser[j],Zser[n-j]))
    Zser.append(mul(temp,inv(scale(Z,2))))
def sadd(a,b):return [add(x,y) for x,y in zip(a,b)]
def smul(a,b):
    out=[zero]*N
    for i,x in enumerate(a):
        for j in range(N-i):out[i+j]=add(out[i+j],mul(x,b[j]))
    return out
def sinv(a):
    q=[inv(a[0])]
    for i in range(1,N):
        v=zero
        for j in range(1,i+1):v=add(v,mul(a[j],q[i-j]))
        q.append(neg(mul(v,q[0])))
    assert smul(a,q)==[one,zero,zero,zero]
    return q
assert smul(Zser,Zser)==Fser
Ts=[T,one,zero,zero];powers=[[one,zero,zero,zero]]
for i in range(5):powers.append(smul(powers[-1],Ts))

def rem(a,u):
    d=len(u)-1
    v=list(a)+[0]*max(0,d-len(a))
    for k in range(len(v)-1,d-1,-1):
        z=v[k]%p
        for j in range(d+1):v[k-d+j]=(v[k-d+j]-z*u[j])%p
    return v[:d]
def pmul(a,b):
    v=[0]*(len(a)+len(b)-1)
    for i,x in enumerate(a):
        for j,y in enumerate(b):v[i+j]=(v[i+j]+x*y)%p
    return v
divs=[((1,),())]
for d in (1,2):
    for cs in product(range(p),repeat=d):
        u=cs+(1,)
        fr=rem(f,u)
        for v in product(range(p),repeat=d):
            if rem(pmul(v,v),u)==fr:divs.append((u,v))
print('reduced divisor count',len(divs))
assert len(divs)==197

def kernel(cols):
    m=len(cols[0]);n=len(cols)
    a=[list(row) for row in zip(*cols)]
    piv=[];r=0
    for j in range(n):
        i=next((i for i in range(r,m) if a[i][j]),None)
        if i is None:continue
        a[i],a[r]=a[r],a[i];c=pow(a[r][j],-1,p);a[r]=[c*x%p for x in a[r]]
        for i in range(m):
            if i!=r and a[i][j]:
                c=a[i][j];a[i]=[(x-c*y)%p for x,y in zip(a[i],a[r])]
        piv.append(j);r+=1
        if r==m:break
    basis=[]
    for j in range(n):
        if j in piv:continue
        v=[0]*n;v[j]=1
        for i,k in enumerate(piv):v[k]=-a[i][j]%p
        basis.append(v)
    for v in basis:
        assert all(sum(x*y for x,y in zip(row,v))%p==0 for row in zip(*cols))
    # Separate library rank check on the exact F_11 matrix.
    dm=DomainMatrix.from_list([list(row) for row in zip(*cols)],GF(p))
    assert dm.rank()==len(piv)
    return basis
def wronskian(a,b,m):
    out=[]
    for k in range(m-1):
        d=zero
        for i in range(k+1):
            j=k+1-i
            d=add(d,scale(sub(mul(a[i],b[j]),mul(b[i],a[j])),j))
        out.extend(d)
    return out
def decomp(v,dim):
    k=dict(zip(combinations(range(dim),2),v))
    return all((k[i,j]*k[l,m]-k[i,l]*k[j,m]+k[i,m]*k[j,l])%p==0
               for i,j,l,m in combinations(range(dim),4))
def verify(d,m,expected,expected_count):
    hist=Counter();tested=0
    for u,v in divs:
        r=len(u)-1
        us=series(u);vs=series(v);h=smul(sadd(vs,Zser),sinv(us))
        fs=powers[:(d-r)//2+1]+[smul(h,powers[i]) for i in range((d+r-5)//2+1)]
        assert len(fs)==d-1
        cols=[wronskian(fs[i],fs[j],m) for i,j in combinations(range(len(fs)),2)]
        ker=kernel(cols);k=len(ker);hist[k]+=1
        assert k<=2
        # Unique representatives of all F_11 projective vectors in the kernel.
        for j in range(k):
            for tail in product(range(p),repeat=k-j-1):
                v1=[sum(a*b for a,b in zip([0]*j+[1]+list(tail),row))%p for row in zip(*ker)]
                assert any(v1)
                assert not decomp(v1,len(fs))
                tested+=1
    assert hist==expected and tested==expected_count
    print('degree, order',d,m,'kernel histogram',dict(hist),'projective vectors',tested)

if __name__=='__main__':
    if not __debug__:raise RuntimeError('Run without -O')
    for args in [(3,2,{0:197},0),(4,3,{0:197},0),(5,3,{0:197},0),(7,4,{1:196,2:1},208)]:
        verify(*args)
    print('All quotient pencil obstruction certificates passed.')
