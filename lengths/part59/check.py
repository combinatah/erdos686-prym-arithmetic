"""Exact localized-quadratic certificate prototype (Part LIX).
No floating point, external dependencies or unbounded length sweep.
"""
from fractions import Fraction as F
from math import isqrt, prod


def dot(a,b):
    return sum(x*y for x,y in zip(a,b))


def nearest(x):
    return (2*x.numerator+x.denominator)//(2*x.denominator)


def gs(B):
    stars, norms, mu = [], [], [[F(0)]*3 for _ in range(3)]
    for i in range(3):
        v = list(map(F,B[i]))
        for j in range(i):
            mu[i][j] = dot(B[i],stars[j])/norms[j]
            v = [x-mu[i][j]*y for x,y in zip(v,stars[j])]
        stars.append(v)
        norms.append(dot(v,v))
        assert norms[-1]>0
    return norms,mu


def lll(B):
    B=[list(map(F,b)) for b in B]
    C=[[int(i==j) for j in range(3)] for i in range(3)]
    i=1
    while i<3:
        for j in range(i-1,-1,-1):
            _,mu=gs(B)
            n=nearest(mu[i][j])
            B[i]=[x-n*y for x,y in zip(B[i],B[j])]
            C[i]=[x-n*y for x,y in zip(C[i],C[j])]
        norms,mu=gs(B)
        if norms[i]>=(F(3,4)-mu[i][i-1]**2)*norms[i-1]:
            i+=1
        else:
            B[i],B[i-1]=B[i-1],B[i]
            C[i],C[i-1]=C[i-1],C[i]
            i=max(i-1,1)
    norms,mu=gs(B)
    assert all(abs(mu[i][j])<=F(1,2) for i in range(3) for j in range(i))
    assert all(norms[i]>=(F(3,4)-mu[i][i-1]**2)*norms[i-1] for i in (1,2))
    return B,C


def solve(A,b):
    A=[list(map(F,row))+[F(v)] for row,v in zip(A,b)]
    for i in range(3):
        j=next(j for j in range(i,3) if A[j][i])
        A[i],A[j]=A[j],A[i]
        d=A[i][i]; A[i]=[x/d for x in A[i]]
        for j in range(3):
            if j!=i:
                d=A[j][i]; A[j]=[x-d*y for x,y in zip(A[j],A[i])]
    out=[row[-1] for row in A]
    assert all(x.denominator==1 for x in out)
    return tuple(int(x) for x in out)


def floor_root(D, predicate):
    lo,hi=D,2*D+1
    assert predicate(lo) and not predicate(hi)
    while hi-lo>1:
        mid=(lo+hi)//2
        if predicate(mid): lo=mid
        else: hi=mid
    return F(lo,D)


def certificate_or_point(p0,a,b,T,E):
    # L(c)=(T*(c0+a*c1+b*c2), 2E*c1, 2E*c2).
    B,C=lll([[T,0,0],[T*a,2*E,0],[T*b,0,2*E]])
    rounds=[]
    for c,vec in zip(C,B):
        assert vec==[T*(c[0]+a*c[1]+b*c[2]),2*E*c[1],2*E*c[2]]
        val=dot(c,p0); m=nearest(val)
        if abs(val-m)>sum(map(abs,vec)):
            return 'certificate',tuple(c)
        rounds.append(m)
    w,v,u=solve(C,rounds)
    t=w-p0[0]
    assert abs(t)<=16*T
    assert abs(v-p0[1]-a*t)<=32*E
    assert abs(u-p0[2]-b*t)<=32*E
    return 'point',(w,v,u)


def exact_solution(k,X,Y):
    if not (Y>=k+1 and X>=Y+2*k and X%2==Y%2==(k+1)%2):
        return False
    offsets=range(1-k,k,2)
    return prod(X+s for s in offsets)==4*prod(Y+s for s in offsets)


def window(k,N,U):
    assert k>=2 and N>=k*k and U>=N
    assert (U-N)*2**32*k**3<=N
    if U==N:
        lo,hi=N,2*N+1
        offsets=range(1-k,k,2)
        target=4*prod(N+s for s in offsets)
        while hi-lo>1:
            mid=(lo+hi)//2
            if prod(mid+s for s in offsets)<=target: lo=mid
            else: hi=mid
        return ('solution',(lo,N)) if exact_solution(k,lo,N) else ('empty-singleton',None)
    T=U*U-N*N
    E=F(192*k**3*T,N**4)
    D=1
    while D*E<16*N*N: D*=2
    lam=floor_root(D,lambda x:x**k<=4*D**k)
    offsets=range(1-k,k,2)
    target=4*D**k*prod(N+s for s in offsets)
    r=floor_root(D,lambda x:prod(x*N+s*D for s in offsets)<=target)
    p0=(F(N*N),N*N*r,N*N*r*r)
    typ,ans=certificate_or_point(p0,lam,lam*lam,F(T),E)
    if typ=='certificate': return typ,ans
    w,v,u=ans
    assert w>0 and v>0 and u>0 and w*u==v*v
    X,Y=isqrt(u),isqrt(w)
    if X*X==u and Y*Y==w and X*Y==v and N<=Y<=U and exact_solution(k,X,Y):
        return 'solution',(X,Y)
    return 'rejected-point',ans


def tests():
    count={}
    # Actual ratio-four windows, at explicit but non-exhaustive choices.
    for k in [2,3,4,5,7,16,31,64]:
        base=2**32*k**3
        for N in [base,3*base,base*2**20,base*2**40]:
            U=N+N//base
            typ,_=window(k,N,U)
            count[typ]=count.get(typ,0)+1
    for k in range(2,21):
        for N in range(k*k,k*k+12):
            typ,_=window(k,N,N)
            count[typ]=count.get(typ,0)+1
    # Planted rank-one centers exercise the fallback, not solutions of ratio four.
    for i in range(1,17):
        q=10**20+i; p=q+7
        P=(F(q*q),F(p*q),F(p*p))
        typ,ans=certificate_or_point(P,F(p,q),F(p*p,q*q),F(10**20),F(1,10**60))
        assert typ=='point' and ans==tuple(map(int,P))
        count['planted-point']=count.get('planted-point',0)+1
    assert count.get('solution',0)==0
    print(count)

if __name__=='__main__': tests()
