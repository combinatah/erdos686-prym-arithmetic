import sympy as s
import random, math
X,Y,T,Z,W=s.symbols('X Y T Z W')
def val(a,p):
    a=s.Rational(a)
    if not a:return math.inf
    def v(n):
        n=abs(int(n)); r=0
        while n%p==0:n//=p;r+=1
        return r
    return v(a.p)-v(a.q)
def vp_poly(P,p,vars):return min((val(c,p) for c in s.Poly(P,*vars).coeffs()),default=math.inf)
def jets(k,L):
    M=math.lcm(*range(1,k+1)); K=math.factorial(k)*M
    ans=[]
    for c in (4,1):
        arr=[]
        for i in range(k):
            u=0
            for t in range(1,L):
                expr=s.Poly(s.prod(u+a-i for a in range(k))-c*K*W,W)
                coeff=expr.nth(t)
                deriv=math.prod(a-i for a in range(k) if a!=i)
                u=s.expand(u-coeff*s.Rational(1,deriv)*W**t)
            arr.append(u-i)
        ans.append(arr)
    return ans,K
rng=random.Random(686); degchecks=divchecks=discchecks=0
for k in (2,3,4):
    F=lambda x:s.prod(x+i for i in range(k))
    L=4; (xs,ys),K=jets(k,L)
    G=s.prod(T+i*Z for i in range(k))-4*s.prod(1+i*Z for i in range(k))
    delta=s.Poly(s.discriminant(G,T),Z)
    assert abs(delta.nth(0))==k**k*4**(k-1);discchecks+=1
    for H in (X+Y, X*Y, X**2+Y if k>2 else X*Y+Y, X+2*Y+4):
        e=s.Poly(H,X,Y).total_degree()
        char=s.Poly(s.resultant(F(Y)-K*W,s.resultant(F(X)-4*K*W,T-H,X),Y),T)
        assert char.degree()==k*k
        data=[s.Poly(s.expand(H.subs({X:xx,Y:yy})),W) for xx in xs for yy in ys]
        for j in range(1,k*k+1):
            E=char.nth(k*k-j)*(-1)**j
            d=e*j//k
            assert s.Poly(E,W).degree()<=d;degchecks+=1
            for p in (2,3,5):
                for b in (1,2,3,4):
                    O=sum(all(val(f.nth(t),p)>=b for t in range(L)) for f in data)
                    loss=max(0,j-(k*k-O)-d//L)
                    assert vp_poly(E,p,(W,))>=b*loss;divchecks+=1
convchecks=0
for _ in range(250):
    n=rng.randint(2,9); l=rng.randint(1,4); d=rng.randint(0,8); j=rng.randint(1,n); b=rng.randint(1,4); p=rng.choice([2,3,5]); O=set(rng.sample(range(n),rng.randint(0,n)))
    pol=[]
    for i in range(n):
        pol.append(sum(rng.randint(-9,9)*(p**b if i in O and t<l else 1)*W**t for t in range(d+1)))
    E=[s.Poly(1,W)]+[s.Poly(0,W) for i in range(j)]
    for f in pol:
        for r in range(j,0,-1):
            E[r]=s.Poly(sum((E[r]+E[r-1]*s.Poly(f,W)).nth(t)*W**t for t in range(d+1)),W)
    required=b*max(0,j-(n-len(O))-d//l)
    assert vp_poly(E[j].as_expr(),p,(W,))>=required;convchecks+=1
print(f'{degchecks} characteristic-polynomial degree checks; {divchecks} grid-jet divisibility checks; {discchecks} discriminant constant checks; {convchecks} random convolution checks')
def smith_exps(A,p,P):
    mod=p**P; a=[[int(x)%mod for x in row] for row in A]; m=len(a); n=len(a[0]); out=[]
    def v(x):
        if not x:return P
        t=0
        while x%p==0:x//=p;t+=1
        return t
    for l in range(n):
        best=min((v(a[i][j]),i,j) for i in range(l,m) for j in range(l,n))
        b,i,j=best
        if b==P: return out+[P]*(n-l)
        a[l],a[i]=a[i],a[l]
        for row in a:row[l],row[j]=row[j],row[l]
        d=p**b; inv=pow(a[l][l]//d,-1,p**(P-b))
        for i in range(l+1,m):
            if a[i][l]:
                q=(a[i][l]//d)*inv%(p**(P-b))
                for j in range(l,n):a[i][j]=(a[i][j]-q*a[l][j])%mod
        out.append(b)
    return out
def mul(a,b,L):return [sum(a[i]*b[t-i] for i in range(t+1)) for t in range(L)]
def bn(x,i,L):
    a=[1]+[0]*(L-1)
    for j in range(i):
        z=[-v for v in x]; z[0]-=j;a=mul(a,z,L)
    return [s.Rational(v,math.factorial(i)) for v in a]
smithchecks=0; observed=[]
for k in (4,6,8):
    L=4; e=k; (xx,yy),K=jets(k,L)
    xs=[[bn([s.Poly(x,W).nth(t) for t in range(L)],i,L) for i in range(k)] for x in xx]
    ys=[[bn([s.Poly(y,W).nth(t) for t in range(L)],i,L) for y in yy]
    basis=[(i,j,v) for i in range(k) for j in range(k) for v in range(L) if i+j+k*v<=e]
    allmat=[]
    for a in range(k):
        for c in range(k):
            vv=[mul(xs[a][i],ys[c][j],L) for i,j,v in basis]
            allmat.append([[q[t-v] if t>=v else 0 for q,(i,j,v) in zip(vv,basis)] for t in range(L)])
    assert all(s.denom(x)==1 for mat in allmat for row in mat for x in row)
    for pattern in range(4):
        omitted=set(range(k*k))-set(rng.sample(range(k*k),k*k//4))
        matrix=[row for i in sorted(omitted) for row in allmat[i]]
        margin=s.Rational(1)-s.Rational(2*(k*k-len(omitted)),k*k)-s.Rational(e,k*L)
        bound=(2*val(k,2)+4+s.Rational(val(K,2)+k,k)*e)/margin
        exps=smith_exps(matrix,2,int(bound)+1)
        assert max(exps)<=bound
        observed.append((k,max(exps),int(bound)));smithchecks+=1
print(f'{smithchecks} dyadic Smith-spectrum checks: (k, exponent, upper-bound floor) = {observed}')
