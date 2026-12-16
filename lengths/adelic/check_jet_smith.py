from math import gcd, lcm, factorial, prod
from random import Random
from sympy import Matrix, ZZ
from sympy.matrices.normalforms import smith_normal_form

rng=Random(686)
counts={"full_rank":0,"rank_deficient":0,"local_series":0,"small_prime_local":0,"full_prime_mass":0}

def largest_smith(A):
    S=smith_normal_form(A,domain=ZZ)
    vals=[abs(int(S[i,i])) for i in range(min(S.rows,S.cols)) if S[i,i]]
    return (len(vals), vals[-1] if vals else 1)

# Independent blocks; one primitive relation per block modulo q^t.
for _ in range(450):
    s=rng.randint(1,4)
    qs=[2**rng.randint(1,3),3**rng.randint(1,3),5**rng.randint(1,3),7**rng.randint(1,3)][:s]
    ts=[rng.randint(1,3) for _ in range(s)]
    N=sum(ts); rows=N+rng.randrange(3)
    columns=[]; blocks=[]
    for q,t in zip(qs,ts):
        start=len(columns); w=rng.randint(1,5)*q
        others=[[rng.randint(-12,12) for _ in range(rows)] for _ in range(t-1)]
        first=[q**t*rng.randint(-7,7)-sum(others[j][i]*w**(j+1) for j in range(t-1)) for i in range(rows)]
        columns.extend([first]+others); blocks.append(tuple(range(start,start+t)))
    A=Matrix(rows,N,lambda i,j:columns[j][i])
    rank,last=largest_smith(A)
    if rank==N:
        assert last%prod(q**t for q,t in zip(qs,ts))==0
        counts['full_rank']+=1
    # Deliberately introduce rank loss without breaking any block congruence.
    if N>1:
        A=A.copy(); A[N-1,:]=A[0,:]
        for i in range(N,rows): A[i,:]=A[0,:]
        _,piv=A.rref(); I=set(piv); C=A[:,list(piv)]
        r,last=largest_smith(C)
        assert r==len(piv)
        complete=[z for z,B in enumerate(blocks) if set(B)<=I]
        assert len(complete)>=s-(N-r)
        assert last%prod(qs[z]**ts[z] for z in complete)==0
        counts['rank_deficient']+=1

# Truncated integer formal series for U prod(1+b_i U)=Cw.
def mul(a,b,h):
    c=[0]*h
    for i,x in enumerate(a[:h]):
        for j,y in enumerate(b[:h-i]): c[i+j]+=x*y
    return c

def power(a,j,h):
    z=[1]+[0]*(h-1)
    for _ in range(j): z=mul(z,a,h)
    return z

def poly_eval(coeff,a,h):
    z=[0]*h
    for c in reversed(coeff):
        z=mul(z,a,h);z[0]+=c
    return z

def branch(k,i,M,mult,h):
    coeff=[0,1]
    for r in range(k):
        if r!=i:
            d=M//(r-i); new=[0]*(len(coeff)+1)
            for z,c in enumerate(coeff):new[z]+=c;new[z+1]+=d*c
            coeff=new
    ci=(-1)**i*factorial(i)*factorial(k-1-i)
    U=[0]*h
    for j in range(1,h):
        U[j]=(mult*factorial(k)//ci if j==1 else 0)-poly_eval(coeff,U,h)[j]
    rhs=[0]*h;rhs[1]=mult*factorial(k)//ci
    assert poly_eval(coeff,U,h)==rhs
    return U

for _ in range(160):
    k=rng.randint(2,9); i=rng.randrange(k); j=rng.randrange(k)
    p=rng.choice([2,3,5,7,11,13]); b=rng.randint(1,3); w=p**b
    a=rng.randint(0,2); t=rng.randint(1,4); h=a+t+3
    M=lcm(*range(1,k+1))
    U=branch(k,i,M,4,h); V=branch(k,j,M,1,h)
    modulus=p**(b*h)
    ev=lambda u: sum(c*w**l for l,c in enumerate(u))%modulus
    X0=-i+M*ev(U);Y0=-j+M*ev(V)
    F=lambda z:prod(z+r for r in range(k))
    assert (F(X0)-4*F(Y0))%modulus==0
    # Polynomials (X-X0)(Y+j)^(a+ell), vanishing at the planted local point.
    X=[M*u for u in U];X[0]-=i+X0
    Y=[M*v for v in V]
    A=Matrix([mul(X,power(Y,a+ell,h),h)[a:a+t] for ell in range(t)])
    assert all(sum(int(A[r,l])*w**l for l in range(t))%(p**(b*t))==0 for r in range(t))
    rank,last=largest_smith(A)
    if rank==t: assert last%(p**(b*t))==0
    counts['local_series']+=1
    if p<=k:counts['small_prime_local']+=1

# Maximal valuation is at least the excess valuation over k!.
from sympy import factorint
for _ in range(500):
    k=rng.randint(2,18); n=rng.randint(1,3000)
    fs=[factorint(n+i) for i in range(k)]; ex=factorint(prod(n+i for i in range(k))//factorial(k)); M=lcm(*range(1,k+1)); mf=factorint(M)
    for p,e in ex.items():
        assert max(v.get(p,0) for v in fs)>=e
        if e>mf.get(p,0): assert sum(v.get(p,0)>=e for v in fs)==1
    R=prod(p**max(0,e-mf.get(p,0)) for p,e in ex.items())
    assert R*M*k**k>=(n+k-1)**k
    counts['full_prime_mass']+=1
for k,v in counts.items():print(k,v)
print('total (small-prime tests are a subset of local-series tests):',sum(counts.values())-counts['small_prime_local'])

# Fixed support-specific example. The row lattice is not claimed saturated.
k=7; D=6; M=lcm(*range(1,k+1))
S=[(0,1),(0,3),(1,1),(1,2),(2,0),(2,3),(3,0),(3,5),(4,4),(4,6),(5,2),(5,5),(6,4),(6,6)]
ex=[(a,b) for a in range(k) for b in range(D-a+1)]
A=Matrix([[(-i)**a*(-j)**b for a,b in ex] for i,j in S]); W=[]
for c in A.nullspace():
    den=lcm(*[int(z.q) for z in c]); v=[int(z*den) for z in c]; g=gcd(*v)
    W.append([z//g for z in v])
W=Matrix(W).lll(); assert A*W.T==Matrix.zeros(len(S),W.rows)
J=[]
for c in W.tolist():
    row=[]
    for i,j in S:
        ci=(-1)**i*factorial(i)*factorial(k-1-i); cj=(-1)**j*factorial(j)*factorial(k-1-j)
        dx=4*M*factorial(k)//ci; dy=M*factorial(k)//cj
        row.append(sum(z*((a*(-i)**(a-1)*(-j)**b*dx if a else 0)+(b*(-i)**a*(-j)**(b-1)*dy if b else 0)) for z,(a,b) in zip(c,ex)))
    J.append(row)
rank,last=largest_smith(Matrix(J)); H=max(sum(map(abs,c)) for c in W.tolist()); cutoff=H*2**D*k**k*M
assert rank==len(S)==14
assert H==284642 and last==1131449493717419460880917530246400000
assert cutoff==6301073227169280 and cutoff**k>k**k*M*last
print('fixed support: rank',rank,'coefficient norm',H,'cutoff',cutoff,'largest Smith factor',last)
