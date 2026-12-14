"""Run python3 -B lengths/part48/check.py. Synthetic supports only."""
from math import comb, gcd, lcm, prod, factorial
from fractions import Fraction as Q
from random import Random
if not __debug__:
    raise RuntimeError("Enable assertions")


def interpolate(S,d):
    basis=[(a,s-a) for s in range(d) for a in range(s+1)]
    M=[[Q(comb(i,a)*comb(j,b)) for a,b in basis]+[Q(comb(i,d))] for i,j in S]
    piv=[]
    for c in range(len(basis)):
        r=len(piv)
        j=next((j for j in range(r,len(M)) if M[j][c]),None)
        if j is None:
            continue
        M[r],M[j]=M[j],M[r]
        scale=M[r][c]
        M[r]=[x/scale for x in M[r]]
        for j,row in enumerate(M):
            if j!=r and row[c]:
                M[j]=[x-row[c]*y for x,y in zip(row,M[r])]
        piv.append(c)
    if any(row[-1] for row in M[len(piv):]):
        return None
    c={basis[j]:M[i][-1] for i,j in enumerate(piv)}
    t=lcm(*(a.denominator for a in c.values()))
    b={j:int(t*x) for j,x in c.items()}
    for i,j in S:
        assert sum(a*comb(i,r)*comb(j,s) for (r,s),a in b.items())==t*comb(i,d)
    return t,b


def at(z,i):
    return (-1)**i*comb(z+i-1,i)


def run():
    rng=Random(686)
    solved=failed=dom=div=0
    for k in range(6,14):
        grid=[(i,j) for i in range(1,k+1) for j in range(1,k+1)]
        for d in range(2,6):
            # A horizontal line of d+1 points cannot interpolate the X^d term.
            assert interpolate([(i,1) for i in range(1,d+2)],d) is None
            for _ in range(10):
                S=rng.sample(grid,d*(d+1)//2)
                res=interpolate(S,d)
                if res is None:
                    failed+=1
                    continue
                solved+=1
                t,b=res
                C=sum(map(abs,b.values()))
                for n in (k+1,2*d*2**d*(C+1)+k,10**30):
                    m=n+k+1
                    T=t*at(m,d)
                    rem=sum(v*at(m,a)*at(n,h) for (a,h),v in b.items())
                    assert abs(rem)*m<=C*d*2**d*abs(at(m,d))
                    if 2*d*2**d*C<m*t:
                        assert 0<abs(T-rem)<2*abs(T)
                        dom+=1
                    R=1
                    for i,j in S:
                        u=gcd(m+i,n+j)
                        while gcd(u,factorial(k))!=1:
                            u//=gcd(u,factorial(k))
                        assert gcd(R,u)==1
                        R*=u
                    assert (T-rem)%R==0
                    div+=R>1
    assert failed and dom and div
    print("solved, inconsistent, dominance, nontrivial divisibility",solved,failed,dom,div)
    S=[(1,1),(2,4),(3,2),(4,6),(5,3),(6,5)]
    print("example", S,interpolate(S,3))
    for k in (257,1000,8000,100000):
        for d in (k//8,k//4,(k-1)//2):
            for ep in (Q(1),Q(1,2),Q(1,8),Q(32,d)):
                if d*ep<32: continue
                H=-(-64*k//ep)
                M=(d+1)*(d+2)//2
                cost=(1-ep)*M*(H+4*k)+(d+1)*(H+10*k+k*d)
                assert M*H-cost>=ep*M*H/2
    print("entropy checks PASS")


run()
def det(A):
    B=[list(map(Q,row)) for row in A]
    t=1
    for j in range(len(B)):
        p=next((i for i in range(j,len(B)) if B[i][j]),None)
        if p is None: return 0
        if p!=j:
            B[p],B[j]=B[j],B[p]
            t=-t
        t*=B[j][j]
        for i in range(j+1,len(B)):
            r=B[i][j]/B[j][j]
            for c in range(j,len(B)):
                B[i][c]-=r*B[j][c]
    return int(t)


def index(cols,r):
    from itertools import combinations
    g=0
    for m in combinations(cols,r):
        g=gcd(g,det(m))
        if g==1: break
    return g


def chains():
    rng=Random(247)
    good=bad=active=0
    for r in [2,3,4]:
        for j in range(20):
            S=rng.sample([(a,b) for a in range(1,13) for b in range(1,13)],r)
            cols=[]
            total=1
            for d in range(6):
                layer=[[comb(i,a)*comb(b,d-a) for i,b in S] for a in range(d+1)]
                old=index(cols,r)
                if old and total==1:
                    start=old
                if old:
                    mid=index(cols+[layer[-1]],r)
                cols+=layer
                if not old:
                    bad+=1
                    continue
                new=index(cols,r)
                assert old%mid==mid%new==0
                t=old//mid
                total*=t
                assert start%total==0
                active+=t>1
                good+=1
    assert active
    print("index transitions, rank deficient, nontrivial orders",good,bad,active)


chains()
