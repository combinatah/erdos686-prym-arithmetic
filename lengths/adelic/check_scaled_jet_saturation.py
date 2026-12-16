from math import comb, factorial, lcm, prod
from random import Random
from sympy import Matrix, ZZ
from sympy.matrices.normalforms import smith_normal_form

rng=Random(686)
def vp(x,p):
    if x==0: return float('inf')
    x=abs(int(x)); a=0
    while x%p==0: x//=p; a+=1
    return a

def mul(a,b,L):
    c=[0]*L
    for i,x in enumerate(a[:L]):
        for j,y in enumerate(b[:L-i]): c[i+j]+=x*y
    return c

def add(a,b): return [x+y for x,y in zip(a,b)]
def scale(a,c): return [c*x for x in a]
def binom(n,r):
    if r==0: return 1
    return prod(n-i for i in range(r))//factorial(r)

def binom_series(z, M, U, r, L):
    # binom(z - M U,r) = sum binom(z,r-j)binom(-M U,j).
    out=[0]*L
    for j in range(r+1):
        if j==0: term=[1]+[0]*(L-1)
        else:
            term=scale(U,-M//j)
            for h in range(1,j):
                f=scale(U,-M//h); f[0]-=1
                term=mul(term,f,L)
        out=add(out,scale(term,binom(z,r-j)))
    return out

def branch(k,i,M,mult,L):
    # U prod(1+M U/(l-i)) = mult*k!/F'(-i) w.
    c=prod(l-i for l in range(k) if l!=i)
    C=mult*factorial(k)//c
    U=[0]*L
    for s in range(1,L):
        f=U.copy()
        for l in range(k):
            if l!=i:
                g=scale(U,M//(l-i)); g[0]+=1
                f=mul(f,g,L)
        U[s]=(C if s==1 else 0)-f[s]
    f=U.copy()
    for l in range(k):
        if l!=i:
            g=scale(U,M//(l-i)); g[0]+=1
            f=mul(f,g,L)
    assert f==([0,C]+[0]*(L-2) if L>=2 else [0])
    return U

def ev(series,w): return sum(c*w**i for i,c in enumerate(series))

def sm_exp(A,p):
    S=smith_normal_form(A,domain=ZZ)
    return sorted(vp(S[i,i],p) for i in range(min(S.shape)))

counts=dict(grid_maps=0,grid_columns=0,matched_blocks=0,other_blocks=0,nonmatching_blocks=0)
for k in range(2,8):
    M=lcm(*range(1,k+1)); cells=[(i,j) for i in range(k) for j in range(k)]; n=k*k
    for L in range(2,6):
        # E_s maps binomial tensor coordinates to coefficient w^s at all cells.
        X=[ [binom_series(i,M,branch(k,i,M,4,L),a,L) for a in range(k)] for i in range(k)]
        Y=[ [binom_series(j,M,branch(k,j,M,1,L),b,L) for b in range(k)] for j in range(k)]
        E=[[[0]*n for _ in range(n)] for _ in range(L)]
        for z,(i,j) in enumerate(cells):
            for col,(a,b) in enumerate(cells):
                seq=mul(X[i][a],Y[j][b],L)
                for s,v in enumerate(seq): E[s][z][col]=v
        E=list(map(Matrix,E))
        Einv=E[0].inv()
        assert all(v.q==1 for v in Einv)
        # Block inverse of triangular Toeplitz evaluation matrix.
        B=[Einv]
        for s in range(1,L): B.append(-Einv*sum((E[h]*B[s-h] for h in range(1,s+1)),Matrix.zeros(n,n)))
        for s in range(L):
            ident=sum((E[h]*B[s-h] for h in range(s+1)),Matrix.zeros(n,n))
            assert ident==(Matrix.eye(n) if s==0 else Matrix.zeros(n,n))
            assert all(v.q==1 for v in B[s])
            counts['grid_columns']+=n
        counts['grid_maps']+=1
        # Target block from interpolation basis H_{z,a+h} has exactly w^(a+h).
        # For a matched point use B(Y)-B(n)=M(w-w0); for other cells
        # use a separating binomial function minus its value at the local point.
        a=rng.randrange(1,L); t=L-a
        for p in [2,3,5,7,11]:
            c=vp(M,p); b=rng.randint(1,3); w0=p**b*rng.choice([u for u in range(1,6) if u%p]); target=rng.choice(cells)
            i,j=target
            scal=M**(L-1)
            G=[-M*w0,M]+[0]*(t-2) if t>=2 else [-M*w0]
            A=Matrix(t,t,lambda row,col:scal*G[row-col] if row>=col else 0)
            assert sm_exp(A,p)==[L*c]*(t-1)+[L*c+t*b]
            assert sm_exp(A.applyfunc(lambda x: x//p**(L*c)),p)==[0]*(t-1)+[t*b]
            counts['matched_blocks']+=1
            # Check actual formal selectors evaluated at a finite-precision local point.
            for zz in rng.sample([z for z in cells if z!=target],min(4,n-1)):
                r,s=zz
                if r!=i:
                    f,pt=next((X[r][h],X[i][h]) for h in range(k) if (X[r][h][0]-X[i][h][0])%p)
                else:
                    f,pt=next((Y[s][h],Y[j][h]) for h in range(k) if (Y[s][h][0]-Y[j][h][0])%p)
                g=f[:t]; g[0]-=ev(pt,w0)
                assert g[0]%p
                A=Matrix(t,t,lambda row,col:scal*g[row-col] if row>=col else 0)
                assert sm_exp(A,p)==[(L-1)*c]*t
                assert sm_exp(A.applyfunc(lambda x: x//p**((L-1)*c)),p)==[0]*t
                counts['other_blocks']+=1
            e=rng.randrange(c+1); Bn=p**e*rng.choice([u for u in range(1,6) if u%p]); g=[-Bn,M]+[0]*(t-2) if t>=2 else [-Bn]
            A=Matrix(t,t,lambda row,col:scal*g[row-col] if row>=col else 0)
            assert sm_exp(A,p)==[(L-1)*c+e]*t
            assert sm_exp(A.applyfunc(lambda x: x//p**((L-1)*c+e)),p)==[0]*t
            counts['nonmatching_blocks']+=1
for k,v in counts.items(): print(k,v)
