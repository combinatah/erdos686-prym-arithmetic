from fractions import Fraction as Q
from math import factorial, lcm
import random
import sympy as sp

X,Y,U,W=sp.symbols('X Y U W')
R=random.Random(68617)
def vp(x,p):
    x=Q(x)
    if not x:return float('inf')
    def v(a):
        a=abs(a); b=0
        while a%p==0:a//=p;b+=1
        return b
    return v(x.numerator)-v(x.denominator)
def mul(a,b,N):
    return [sum(a[i]*b[t-i] for i in range(t+1)) for t in range(N)]
def const(a,N):return [a]+[0]*(N-1)
def powr(a,k,N):
    b=const(1,N)
    for _ in range(k):b=mul(a,b,N)
    return b
def evalpoly(P,z,N):
    res=const(0,N)
    for c in P.all_coeffs():
        res=mul(res,z,N);res[0]+=int(c)
    return res
def branches(k,N):
    M=lcm(*range(1,k+1));K=factorial(k)*M; ans=[]
    for c in (4,1):
        arr=[]
        for j in range(k):
            z=const(-j,N);d=1
            for i in range(k):
                if i!=j:d*=i-j
            for t in range(1,N):
                f=const(1,N)
                for i in range(k):
                    u=z.copy();u[0]+=i;f=mul(f,u,N)
                z[t]=Q((c*K if t==1 else 0)-f[t],d)
            assert all(Q(a).denominator==1 for a in z)
            arr.append([int(a) for a in z])
        ans.append(arr)
    return ans,K

def poly2(P,x,y,N):
    z=const(0,N)
    for (a,b),c in sp.Poly(P,X,Y).terms():
        t=mul(powr(x,a,N),powr(y,b,N),N)
        z=[u+int(c)*v for u,v in zip(z,t)]
    return z

# Exact characteristic coefficients and actual branch jet tests.
checks=0;positive=0; degree_checks=0
for k in (3,4,5):
    F=lambda x:sp.prod(x+i for i in range(k))
    L=2;N=L*k+1;(xs,ys),K=branches(k,N)
    for H in (X+Y, X*(X+1), X*Y+X, (X+1)*(Y+1), (X+1)*(X+2)*(Y+1), X+2*Y+4):
        H=sp.rem(H,F(X)-4*F(Y),X)
        e=sp.Poly(H,X,Y).total_degree()
        ch=sp.Poly(sp.resultant(F(X)-4*F(Y),U-H,X),U)
        data=[[poly2(H,x,y,N) for x in xs] for y in ys]
        for q in range(1,k+1):
            P=sp.Poly((-1)**q*ch.nth(k-q),Y)
            assert P.degree()<=e*q;degree_checks+=1
            for j in range(k):
                ev=evalpoly(P,ys[j],N)
                for p in (2,3,5):
                    for b in (1,2,3):
                        sj=sum(not all(vp(z,p)>=b for z in f[:L]) for f in data[j])
                        for a in range(1,q+1):
                            t=L*max(0,q-sj-a+1)
                            if t:
                                assert all(vp(z,p)>=a*b for z in ev[:t]);positive+=1
                            checks+=1
print('degree checks:',degree_checks,'row precision checks:',checks,'positive-depth:',positive,flush=True)

# Unequal multiplicity Hermite inverse, exact rational polynomials.
def taylor(P,j,t):
    x=sp.Poly(P.as_expr().subs(Y,Y-j),Y)
    return [Q(x.nth(i)) for i in range(t)]
hermite_checks=0
for trial in range(50):
    k=R.randint(3,8); p=R.choice([2,3,5]);ts=[R.randint(0,3) for j in range(k)]
    if sum(ts)==0:ts[0]=1
    D=sum(ts);P=sp.Poly(sum(R.randint(-30,30)*Y**i for i in range(D)),Y)
    J=[j for j,t in enumerate(ts) if t]
    b=min(vp(c,p) for j in J for c in taylor(P,j,ts[j]))
    c=vp(lcm(*range(1,k+1)),p)
    C=max(sum(ts[l]*vp(l-j,p) for l in J if l!=j)+(ts[j]-1)*c for j in J)
    assert all(vp(a,p)>=b-C for a in P.all_coeffs())
    # Explicit reconstruction of the Hermite formula.
    rec=sp.Poly(0,Y)
    for j in J:
        t=ts[j];B=sp.Poly(sp.prod((Y+l)**ts[l] for l in J if l!=j),Y)
        bj=taylor(B,j,t);pj=taylor(P,j,t)
        rr=[]
        for h in range(t):rr.append((pj[h]-sum(bj[i]*rr[h-i] for i in range(1,h+1)))/bj[0])
        Rj=sp.Poly(sum(sp.Rational(v.numerator,v.denominator)*(Y+j)**h for h,v in enumerate(rr)),Y)
        rec+=B*Rj
    assert (rec-P).is_zero;hermite_checks+=1
print('unequal-multiplicity Hermite reconstruction checks:',hermite_checks,flush=True)

# Modular Smith elimination and scaled grid jet matrix.
def smith(A,p,P):
    m=len(A);n=len(A[0]);mod=p**P; a=[[int(x)%mod for x in row] for row in A]
    def v(x):
        if not x:return P
        t=0
        while x%p==0:t+=1;x//=p
        return t
    out=[]
    for l in range(n):
        b,i,j=min((v(a[i][j]),i,j) for i in range(l,m) for j in range(l,n))
        if b==P:return out+[P]*(n-l)
        a[l],a[i]=a[i],a[l]
        for row in a:row[l],row[j]=row[j],row[l]
        d=p**b;inv=pow(a[l][l]//d,-1,p**(P-b))
        for i in range(l+1,m):
            if a[i][l]:
                q=(a[i][l]//d)*inv%(p**(P-b))
                for j in range(l,n):a[i][j]=(a[i][j]-q*a[l][j])%mod
        out.append(b)
    return out

def binpoly(z,i,L):
    a=const(1,L)
    for j in range(i):
        t=[-x for x in z];t[0]-=j;a=mul(a,t,L)
    a=[Q(v,factorial(i)) for v in a]
    assert all(v.denominator==1 for v in a)
    return [int(v) for v in a]
def grid_matrix(k,e,L):
    (xs,ys),K=branches(k,L)
    B=[(i,j,v) for i in range(k) for j in range(k) for v in range(L) if i+j+k*v<=e]
    xb=[[binpoly(x,i,L) for i in range(k)] for x in xs];yb=[[binpoly(y,i,L) for i in range(k)] for y in ys]
    mat={}
    for i in range(k):
        for j in range(k):
            pp=[mul(xb[i][a],yb[j][b],L) for a,b,v in B]
            mat[i,j]=[[z[t-v] if t>=v else 0 for z,(_,_,v) in zip(pp,B)] for t in range(L)]
    return mat

def bound(k,e,L,missing,a,p=2):
    r=k//2; c=vp(lcm(*range(1,k+1)),p); B=2*vp(k,2)+Q(4*(k-1),k); bounds=[]
    for q in (r,k):
        t=[L*max(0,q-s-a+1) for s in missing]
        assert sum(t)>e*q
        # Trim the largest multiplicities until there are exactly eq+1 conditions.
        while sum(t)>e*q+1:
            j=max(range(k),key=lambda j:t[j]);t[j]-=1
        C=max(sum(t[l]*vp(l-j,p) for l in range(k) if l!=j and t[l])+(t[j]-1)*(vp(factorial(k)*lcm(*range(1,k+1)),p)-vp(factorial(j)*factorial(k-1-j),p)) for j in range(k) if t[j])
        bounds.append((q*B+e*q+C)/a)
    return max(bounds)

cases=0;old_fail=0
for k,g,a in ((6,3,1),(8,3,1),(10,4,1),(12,5,2)):
    e=k;L=4; matrix=grid_matrix(k,e,L)
    for z in range(2):
        good=set(R.sample(range(k),g));missing=[1 if j in good else k-1 for j in range(k)]
        O={(i,j) for j in range(k) for i in R.sample(range(k),k-missing[j])}
        assert all(0<s<k for s in missing)
        old=1-Q(2*sum(missing),k*k)-Q(e,k*L)
        new=Q(sum(max(0,k//2-s-a+1) for s in missing),k*(k//2))-Q(e,k*L)
        assert old<=0 and new>0
        old_fail+=1
        C=bound(k,e,L,missing,a)
        A=[row for z in sorted(O) for row in matrix[z]]
        s=smith(A,2,40);assert max(s)<40 and s==smith(A,2,41)
        assert max(s)<=C
        print('Smith control:',k,'old margin',old,'new threshold margin',new,'exponent',max(s),'upper bound',int(C),flush=True)
        cases+=1
print('Smith cases:',cases,'outside old margin:',old_fail,flush=True)
