from math import gcd, prod
from random import Random
from sympy import Matrix, ZZ, eye, nextprime
from sympy.matrices.normalforms import smith_normal_decomp, smith_normal_form

rng=Random(686)
counts={'rank_free':0,'rank_deficient':0,'leading_zero':0,'local_sharp':0,'barrier':0}

def vp(n,p):
    assert n
    n=abs(n); v=0
    while n%p==0: n//=p; v+=1
    return v

def check(A,blocks):
    D,S,T=smith_normal_decomp(A,domain=ZZ)
    assert D==S*A*T
    r=sum(D[i,i]!=0 for i in range(min(D.shape)))
    last=abs(int(D[r-1,r-1])) if r else 1
    C=T.inv()[:r,:]
    assert all(x.q==1 for x in C)
    assert D[:,:r]*C==S*A
    target=1; refined=1; zero=0; G=1; R=1; total_t=0
    for start,t,p,b,w in blocks:
        q=p**b; R*=q**t; total_t+=t
        assert vp(w,p)==b
        assert all(sum(int(A[i,start+j])*w**j for j in range(t))%q**t==0 for i in range(A.rows))
        h=next((j for j in range(t) if any(C[i,start+j] for i in range(r))),t)
        assert all(A[i,start+j]==0 for j in range(h) for i in range(A.rows))
        zero+=h
        if h==t: continue
        g=gcd(*(abs(int(C[i,start+h])) for i in range(r)))
        assert g>0
        z=gcd(q,g); G*=z**(t-h)
        target*=(q//z)**(t-h)
        c=vp(g,p)
        if c<b:
            refined*=p**(b*(t-h)-c)
            counts['local_sharp']+=1
    assert zero<=A.cols-r
    assert last%target==0 and last%refined==0
    # Stronger product bound without replacing the omitted weights by N.
    lost=1
    for start,t,p,b,w in blocks:
        h=next((j for j in range(t) if any(C[i,start+j] for i in range(r))),t)
        lost*=p**(b*h)
    assert (last*G*lost)%R==0
    counts['rank_free']+=1
    if r<A.cols: counts['rank_deficient']+=1
    if zero: counts['leading_zero']+=1

for _ in range(700):
    s=rng.randint(1,4); ts=[rng.randint(1,4) for _ in range(s)]; n=sum(ts)
    rows=rng.randint(1,n+1); cols=[]; blocks=[]
    for p,t in zip((2,3,5,7),ts):
        b=rng.randint(1,3); q=p**b
        w=q*rng.choice([v for v in range(1,8) if v%p]); h=rng.randrange(t+1) if rng.randrange(3)==0 else 0
        start=len(cols)
        cols.extend([[0]*rows for _ in range(h)])
        if h<t:
            tail=[[rng.randint(-5,5) for _ in range(rows)] for _ in range(t-h-1)]
            first=[q**(t-h)*rng.randint(-5,5)-sum(tail[j][i]*w**(j+1) for j in range(t-h-1)) for i in range(rows)]
            cols.extend([first]+tail)
        blocks.append((start,t,p,b,w))
    A=Matrix(rows,n,lambda i,j:cols[j][i])
    check(A,blocks)

# Saturated codimension-one short-generator countermodel with exact local jet kernels.
for s in range(1,10):
    for t in range(1,5):
        n=s*t; A=Matrix.zeros(n,n); extra=Matrix.zeros(n,1); P=[]
        p=1
        for z in range(s):
            p=int(nextprime(p)); P.append(p)
            for j in range(t):
                i=z*t+j; A[i,i]=p
                if j<t-1: A[i,i+1]=-1
            extra[z*t+t-1,0]=1
            v=Matrix([p**j for j in range(t)])
            assert A[z*t:(z+1)*t,z*t:(z+1)*t]*v==Matrix([0]*(t-1)+[p**t])
        W=A.row_join(extra)
        SW=smith_normal_form(W,domain=ZZ); SA=smith_normal_form(A,domain=ZZ)
        assert all(abs(SW[i,i])==1 for i in range(n))
        assert abs(SA[n-1,n-1])==prod(p**t for p in P)
        counts['barrier']+=1
for k,v in counts.items(): print(k,v)
print('total independent matrix cases:',counts['rank_free']+counts['barrier'])

# Check the basis-independent minor formula on small rectangular matrices.
from itertools import combinations
for _ in range(100):
    d=rng.randint(1,4); v=rng.randint(1,5)
    A=Matrix(d,v,lambda i,j:rng.randint(-3,3))
    D,S,T=smith_normal_decomp(A,domain=ZZ)
    r=sum(D[i,i]!=0 for i in range(min(D.shape)))
    if not r: continue
    C=T.inv()[:r,:]
    delta=prod(abs(int(D[i,i])) for i in range(r))
    for j in range(v):
        g=gcd(*(abs(int(C[i,j])) for i in range(r)))
        h=0
        for I in combinations(range(d),r):
            for J in combinations(range(v),r):
                if j in J:
                    h=gcd(h,abs(int(A.extract(I,J).det())))
        assert h==delta*g
print('minor-formula trials: 100')
