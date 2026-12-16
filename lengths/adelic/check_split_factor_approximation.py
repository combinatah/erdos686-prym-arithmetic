"""Exact arithmetic checks for rational infinity-factor approximation.
No global ratio-four solutions assumed. Python 3.10+, standard library.
"""
from fractions import Fraction
S=32

def vp(x):
    if not x:return float('inf')
    x=abs(x);return (x&-x).bit_length()-1

def conv(a,b,n):
    c=[0]*n
    for i,x in enumerate(a):
        if x:
            for j,y in enumerate(b[:n-i]):
                if y:c[i+j]+=x*y
    return c

def coeff(k):
    a=[1]
    for i in range(k):
        a.append(0)
        for j in range(len(a)-1,0,-1):a[j]+=i*a[j-1]
    return a

def lift(k,J):
    r=k//2;a=coeff(k)
    P=[[-2]+[0]*(r-1)+[1]];Q=[[2]+[0]*(r-1)+[1]]
    def target(n):
        E=[0]*(k+1)
        if n<=k:
            E[k-n]+=a[n]*S**n;E[0]-=4*a[n]*S**n
        return E
    for n in range(1,J+1):
        E=target(n)[:k]
        for i in range(1,n):E=[x-y for x,y in zip(E,conv(P[i],Q[n-i],k))]
        p=[];q=[]
        for i in range(r):
            x=2*E[r+i]+E[i];y=2*E[r+i]-E[i]
            assert x%4==0 and y%4==0
            p.append(x//4);q.append(y//4)
        assert min(map(vp,p+q))>=n+2
        P.append(p);Q.append(q)
    for n in range(J+1):
        actual=[0]*(k+1)
        for i in range(n+1):actual=[x+y for x,y in zip(actual,conv(P[i],Q[n-i],k+1))]
        assert actual==target(n)
    return P,Q

def best_monic(P,k,J):
    r=k//2;bad=[]
    for n in range(J+1):
        for i in range(r):
            a=P[n][i]
            if a and (n>r-i or vp(a)<5*n):bad.append((vp(a)+Fraction(i,r),i,n))
    assert bad
    z=min(bad);assert J+3>z[0]
    return z

def matrix(P,k,e,J,bits):
    r=k//2;mod=1<<bits
    arr=[[[1]+[0]*(r-1)]+[[0]*r for _ in range(J)]]
    for i in range(1,min(k,e+1)):
        prev=arr[-1];cur=[[0]+v[:-1] for v in prev]
        for n in range(J+1):
            for j in range(n+1):
                a=prev[j][-1]
                if a:
                    for h in range(r):cur[n][h]=(cur[n][h]-a*P[n-j][h])%mod
        arr.append(cur)
    mons=[(i,e-i-j) for i in range(min(k,e+1)) for j in range(e-i+1)]
    rows=[]
    for n in range(J+1):
        for h in range(r):
            rows.append([(S**d*arr[i][n-d][h])%mod if n>=d else 0 for i,d in mons])
    return rows,mons

def smith2(A,bits):
    A=[row[:] for row in A];m=len(A);n=len(A[0]);mod=1<<bits;out=[]
    for j in range(min(m,n)):
        best=bits;pivot=None
        for i in range(j,m):
            for c in range(j,n):
                x=A[i][c]
                if x:
                    v=vp(x)
                    if v<best:
                        best=v;pivot=(i,c)
                        if v==0:break
            if best==0:break
        if pivot is None:break
        i,c=pivot;A[i],A[j]=A[j],A[i]
        if c!=j:
            for row in A:row[j],row[c]=row[c],row[j]
        out.append(best);inv=pow(A[j][j]>>best,-1,1<<(bits-best));u=A[j]
        for i in range(j+1,m):
            v=A[i][j]
            if not v:continue
            assert v%(1<<best)==0
            a=((v>>best)*inv)%(1<<(bits-best));A[i][j]=0
            for c in range(j+1,n):A[i][c]=(A[i][c]-a*u[c])%mod
    return out

if __name__=='__main__':
    cases=0
    for k in (8,16,24,32):
        # Lift adaptively until the first obstruction is proven optimal.
        J=k+8;P,Q=lift(k,J)
        while True:
            try:vals=[best_monic(A,k,J) for A in (P,Q)];break
            except AssertionError:J*=2;P,Q=lift(k,J)
        print('monic-optimum',k,'order',J,vals,flush=True);cases+=2
    matrices=0
    for k,es in [(8,(2,4,6,8,12)),(16,(4,8))]:
        J=3*max(es)+8;P,Q=lift(k,J)
        for e in es:
            N=min(k*e,3*e+8,J);bits=5*e+160
            for name,A in [('minus',P),('plus',Q)]:
                rows,mons=matrix(A,k,e,N,bits);exp=smith2(rows,bits)
                assert len(exp)==len(mons),(k,e,name,len(exp),len(mons),N,bits)
                exp2=smith2([[v%(1<<(bits-1)) for v in row] for row in rows],bits-1)
                assert exp==exp2 and exp[-1]<bits-1
                print('smith',k,e,name,'rows',len(rows),'cols',len(mons),'max',exp[-1],'max-minus-5e',exp[-1]-5*e,flush=True)
                matrices+=1
    print('total monic cases',cases,'total matrices',matrices,flush=True)
