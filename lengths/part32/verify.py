"""Exact Part XXXII constituents; not a search for ratio-four solutions."""
from math import prod
from itertools import product

def mul(a,b,J,p):
    return [sum(a[t]*b[i-t] for t in range(i+1))%p for i in range(J)]
def root_coeffs(h,a,J,p):
    f=[1]+[0]*(J-1)
    for l in range(1,h+1):f=mul(f,[(l-a)%p,1]+[0]*(J-2),J,p)
    return f
def compose(f,u,J,p):
    out=[0]*J; z=[1]+[0]*(J-1)
    for c in f:
        if c:out=[(x+c*y)%p for x,y in zip(out,z)]
        z=mul(z,u,J,p)
    return out
def jet(f,g,c,J,p):
    u=[0]*J; inv=pow(f[1],-1,p)
    for i in range(1,J):u[i]=((c*g[i]-compose(f,u,J,p)[i])*inv)%p
    assert compose(f,u,J,p)==[c*x%p for x in g]
    return u
def rank(cols,p):
    rows=[list(r) for r in zip(*cols)]; r=0
    for j in range(len(cols)):
        t=next((i for i in range(r,len(rows)) if rows[i][j]),None)
        if t is None:continue
        rows[t],rows[r]=rows[r],rows[t]; z=pow(rows[r][j],-1,p)
        rows[r]=[x*z%p for x in rows[r]]
        for i in range(r+1,len(rows)):
            z=rows[i][j];rows[i]=[(x-z*y)%p for x,y in zip(rows[i],rows[r])]
        r+=1
    return r
def jet_rank(u,D,J,p):
    w=[1]+[0]*(J-1); cols=[]
    for i in range(D+1):
        for j in range(D+1-i):cols.append([0]*j+w[:J-j])
        w=mul(w,u,J,p)
    return rank(cols,p)
p=1000003; count=0
for h in range(3,10):
    D=min(2,(h-1)//2); J=h*D+1
    fs=[root_coeffs(h,a,J,p) for a in range(1,h+1)]
    for f,g,c in product(fs,fs,(4,-4)):
        assert jet_rank(jet(f,g,c,J,p),D,J,p)==(D+1)*(D+2)//2
        count+=1
assert count==560
print('short-block rank checks',count)
count2=0
for k,p in [(22,5),(35,7),(42,11),(55,13),(70,17),(95,19),(143,23)]:
    assert p*p>k
    for i in range(1,k+1):
        q=[1]+[0]*k; h=0; A=1
        for l in range(1,k+1):
            d=l-i
            if d%p==0:
                h+=1;q=mul(q,[(d//p)%p,1]+[0]*(k-1),k+1,p)
            else:A=A*(d%p)%p
        I=list(range((i-1)%p+1,k+1,p)); a=I.index(i)+1
        assert h==len(I)
        f=root_coeffs(h,a,k+1,p)
        assert q==f
        r=k%p; residue=(i-1)%p+1
        unit=(-1)**(k//p)*prod(l-residue for l in range(1,r+1) if l!=residue)
        assert A==unit%p
        count2+=1
assert count2==462
print('scaled local residue product checks',count2)
count3=0
for k,p in [(22,5),(35,7),(42,11),(55,13)]:
    roots=[]
    for i in range(1,k+1):
        I=list(range((i-1)%p+1,k+1,p));a=I.index(i)+1;h=len(I)
        unit=prod(l-i for l in range(1,k+1) if (l-i)%p)%p
        roots.append((h,a,unit))
    for i,j in product(range(k),repeat=2):
        hi,ai,ci=roots[i]; hj,aj,cj=roots[j]
        if (i-j)%p==0:
            assert hi==hj and ci==cj
            count3+=1
        if hi<hj:
            J=hj+1; f=root_coeffs(hi,ai,J,p);g=root_coeffs(hj,aj,J,p)
            w=[4*cj*x*pow(ci*f[1]%p,-1,p)%p for x in g]
            assert w[0]==0 and w[hj]!=0
            count3+=1
assert count3==1606
print('residue-class matching checks',count3)
count4=0
for p in (5,7,11,13,17,23,31,43,61,101):
    B=1
    while B**3<p:B+=1
    for r in range(1,p):
        v={a:prod(l-a for l in range(1,r+1) if l!=a)%p for a in range(1,p+1)}
        for lo,hi in ((1,r),(r+1,p)):
            fibers={}
            for a in range(lo,hi+1):fibers.setdefault(v[a],[]).append(a)
            for vals in fibers.values():
                assert len(vals)<=1+p//B+B*(B-1)//2
                for a,b in zip(vals,vals[1:]):
                    d=b-a
                    assert (prod(a+t for t in range(d))-prod(a-r+t for t in range(d)))%p==0
                count4+=1
            for d in range(1,hi-lo+1):
                assert sum(v[a]==v[a+d] for a in range(lo,hi-d+1))<=d-1
assert count4==11016
print('partial factorial fibers checked',count4)
from sympy import symbols, Poly, ZZ
X,Y=symbols('X Y')
count5=0
for k in range(2,7):
    F=lambda x:prod(x+l for l in range(1,k+1))
    f=Poly(F(X)-4*F(Y),X,Y,domain=ZZ)
    for r in (1,2,3):
        Q=Poly(2*X**(k-1)*Y+3*Y**2+1,X,Y,domain=ZZ)
        P=Poly(F(Y)**r,X,Y,domain=ZZ)*Q+f*Poly(X**2+Y+7,X,Y,domain=ZZ)
        _,R=P.div(f)
        assert R==Poly(F(Y)**r,X,Y,domain=ZZ)*Q
        for j in range(1,k+1):
            for _ in range(r):
                R,rem=R.div(Poly(Y+j,X,Y,domain=ZZ));assert rem.is_zero
        assert R==Q
        count5+=1
assert count5==15
print('exact uniform quotient checks',count5)
print('All Part XXXII finite constituent checks passed.')
