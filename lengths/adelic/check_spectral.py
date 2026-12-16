"""Exact tests for spectral multiplier classification and the local norm bound.
Requires SymPy. No global ratio-four solutions assumed.
"""
from math import prod, factorial, comb, lcm
from random import Random
from collections import Counter
from fractions import Fraction
import sympy as S
from sympy.matrices.normalforms import smith_normal_form
rng=Random(686)
x,y,w,z=S.symbols('x y w z')
counts=Counter()

def vp(v,p=2):
    if not v:return float('inf')
    v=Fraction(v)
    def vi(a):
        a=abs(a);n=0
        while a%p==0:a//=p;n+=1
        return n
    return vi(v.numerator)-vi(v.denominator)

def sqpart(f):
    f=S.Poly(f,x,domain=S.QQ);k=f.degree()
    if k%2:return None
    r=k//2;A=x**r
    for j in range(1,r+1):
        diff=S.Poly(f.as_expr()-A**2,x)
        A+=diff.nth(k-j)*x**(r-j)/2
    d=S.Poly(f.as_expr()-A**2,x)
    if d.degree()>0:return None
    return S.expand(A),-d.nth(0)

def criterion(f,g):
    a=sqpart(f);b=sqpart(g)
    return a is not None and b is not None and a[1]==4*b[1] and b[1]>0

def norm_sq(roots,j):
    def det(h):
        if not h:return S.Integer(1)
        return S.Matrix(h,h,lambda a,b:sum(t**(a+b) for t in roots)).det()
    return S.simplify(det(j+1)/det(j))

def splitcheck(A,B,expect=None):
    f=prod(x-a for a in A);g=prod(x-b for b in B)
    fac=S.factor_list(f-4*g.subs(x,y),x,y)[1]
    reducible=len(fac)>1 or any(e>1 for _,e in fac)
    assert reducible==criterion(f,g),(A,B,fac)
    if expect is not None:assert reducible==expect
    counts['split_factorizations']+=1
    if not reducible:return
    counts['split_reducible_controls']+=1
    k=len(A)
    for H,e in fac:
        r=S.Poly(H,x,y).total_degree();T=S.Matrix([[int(H.subs({x:a,y:b})==0) for a in A] for b in B])
        assert all(sum(T.row(i))==r and sum(T.col(i))==r for i in range(k))
        # For this exact split-rational ratio-four case all factors have degree k/2.
        assert r==k//2
        U=T*T.T/r**2;assert U*U==U
        assert norm_sq(A,r)==4*norm_sq(B,r)
        counts['block_incidence']+=1

for k in range(2,9):
    for _ in range(22):
        A=sorted(rng.sample(range(-20,21),k));B=sorted(rng.sample(range(-20,21),k))
        splitcheck(A,B)
# Positive controls, including degree six with ideal equal-power-sum pairs.
for A,B in [([-2,2],[-1,1]),([-9,-7,7,9],[-5,-3,3,5]),([-4,-3,-1,1,3,4],[-3,-2,-1,1,2,3])]:
    for u,v in [(0,0),(3,-5),(-7,4)]:
        splitcheck([a+u for a in A],[b+v for b in B],True)
# Non-rational real root sets: all roots lie in Q(sqrt(2),sqrt(3)), so
# every geometric factor is over that field by split-fiber interpolation.
for k in range(2,7):
    for _ in range(4):
        def poly():
            r=k//2;centers=rng.sample(range(-9,10),r+(k%2));ans=1
            for a in centers[:r]:ans*=((x-10*a)**2-rng.choice([2,3]))
            if k%2:ans*=x-10*centers[-1]
            return S.expand(ans)
        f,g=poly(),poly()
        fac=S.factor_list(f-4*g.subs(x,y),x,y,extension=[S.sqrt(2),S.sqrt(3)])[1]
        red=len(fac)>1 or any(e>1 for _,e in fac)
        assert red==criterion(f,g),(f,g,fac)
        counts['nonsplit_factorizations']+=1
# Quartic orbit controls: rational coefficients, irrational individual roots.
for B in (x,x*x-10,x**3-7*x):
    # levels are chosen small enough for the indicated B to have all real simple fibers.
    P=lambda T:(T*T-1)*(T*T-4)
    f=S.expand(4*P(B/S.sqrt(2)));g=S.expand(P(B))
    assert S.Poly(f,x).count_roots(-S.oo,S.oo)==S.degree(f,x)
    assert S.Poly(g,x).count_roots(-S.oo,S.oo)==S.degree(g,x)
    assert criterion(f,g)
    A,u=sqpart(f);C,v=sqpart(g)
    assert S.expand((A-2*C.subs(x,y))*(A+2*C.subs(x,y))-(f-4*g.subs(x,y)))==0
    H=B-S.sqrt(2)*B.subs(x,y)
    assert S.rem(f-4*g.subs(x,y),H,x,y,extension=S.sqrt(2))==0
    counts['quartic_orbit_controls']+=1

print("factorization phase:",dict(counts),flush=True)
# Scaled formal series for exact local norm tests.
def mul(a,b,L):
    c=[0]*L
    for i,u in enumerate(a[:L]):
        if u:
            for j,v in enumerate(b[:L-i]):c[i+j]+=u*v
    return c

def shift(a,c):
    b=a.copy();b[0]+=c;return b

def scale(a,c):return [u*c for u in a]

def branch(k,i,M,c,L):
    U=[0]*L;lam=c*factorial(k)//prod(j-i for j in range(k) if j!=i)
    for h in range(1,L):
        f=U.copy()
        for j in range(k):
            if j!=i:f=mul(f,shift(scale(U,M//(j-i)),1),L)
        U[h]=(lam if h==1 else 0)-f[h]
    return shift(scale(U,M),-i)

def powers(a,L,maxd):
    v=[[1]+[0]*(L-1)]
    for _ in range(maxd):v.append(mul(v[-1],a,L))
    return v

def bs(k,i,j,L,M,c):
    return branch(k,i,M,c,L),branch(k,j,M,1,L)

def jets(H,k,i,j,L,M,c):
    P=S.Poly(H,x,y);X,Y=bs(k,i,j,L,M,c)
    Xs=powers(X,L,P.degree(x));Ys=powers(Y,L,P.degree(y));out=[0]*L
    for (r,s),v in P.terms():
        q=mul(Xs[r],Ys[s],L)
        out=[a+v*b for a,b in zip(out,q)]
    return out

def gauss_norm_check(k,c,H,p):
    M=lcm(*range(1,k+1));K=factorial(k)*M
    F=lambda T:prod(T+i for i in range(k));e=S.Poly(H,x,y).total_degree()
    N=S.Poly(S.resultant(F(y)-K*w,S.resultant(F(x)-c*K*w,H,x),y),w)
    assert not N.is_zero and N.degree()<=k*e
    assert all(S.denom(v)==1 for v in N.all_coeffs())
    B=vp(c,p)//k+1;D=vp(K,p)+B*k
    expected=k*k*min(vp(v,p)-B*(r+s)+Fraction(vp(c,p)*r,k) for (r,s),v in S.Poly(H,x,y).terms())
    assert min(vp(v,p)-D*j[0] for j,v in N.terms())==expected
    assert expected<=0
    # Select every cell with jet valuation >= b; verify norm coefficient divisibility.
    for L in (1,2,3):
        V=[min(vp(v,p) for v in jets(H,k,i,j,L,M,c)) for i in range(k) for j in range(k)]
        for b in (1,2,3):
            O=sum(v>=b for v in V)
            for j,v in N.terms():
                assert vp(v,p)>=b*max(0,O-j[0]//L)
            h=O-k*e//L
            if h>0:
                assert b*h<=D*k*e
                counts['nonvacuous_norm_bounds']+=1
    counts['exact_norms']+=1

for k,c,p in [(3,4,2),(5,4,2),(4,2,2),(3,3,3)]:
    for _ in range(3):
        e=rng.randrange(1,3);H=1
        H+=sum(rng.randrange(-3,4)*x**i*y**j for i in range(min(e,k-1)+1) for j in range(e-i+1) if i+j)
        gauss_norm_check(k,c,H,p)

print("norm phase:",dict(counts),flush=True)
# Build full complementary projections using the scaled basis. Compute
# actual integer Smith forms for modest degrees and compare the theorem.
for k in (3,5):
    M=lcm(*range(1,k+1));cells=[(i,j) for i in range(k) for j in range(k)]
    for L in (1,2,3):
        X=[branch(k,i,M,4,L) for i in range(k)];Y=[branch(k,i,M,1,L) for i in range(k)]
        def binoms(seq):
            ans=[];a=[1]+[0]*(L-1)
            for r in range(k):
                if r:a=mul(a,shift(scale(seq,-1),1-r),L)
                assert all(v%factorial(r)==0 for v in a)
                ans.append([v//factorial(r) for v in a])
            return ans
        XX=list(map(binoms,X));YY=list(map(binoms,Y))
        for _ in range(3):
            e=rng.randint(1,min(k,L*k-1));
            minimum=k*e//L+1
            O=rng.sample(cells,rng.randint(minimum,k*k));h=len(O)-k*e//L
            mons=[(r,s,v) for r in range(k) for s in range(k) for v in range(L) if r+s+v*k<=e]
            rows=[]
            for i,j in O:
                cc=[([0]*v+mul(XX[i][r],YY[j][s],L))[:L] for r,s,v in mons]
                rows.extend(zip(*cc))
            A=S.Matrix(rows);D=smith_normal_form(A,domain=S.ZZ)
            assert all(D[i,i] for i in range(A.cols))
            b=vp(D[A.cols-1,A.cols-1]);limit=(vp(factorial(k)*M)+k)*k*e
            assert b*h<=limit
            counts['complement_smith_cases']+=1
            if b:counts['nontrivial_2adic_smith']+=1
for key,value in sorted(counts.items()):print(key,value,flush=True)
