import math, numpy as np
from functools import lru_cache
P=1009
def mul(A,B):
    R=np.zeros((len(A),7),dtype=np.int64)
    for j in range(7):
        tmp=sum((np.convolve(A[:,i],B[:,(j-i)%7])[:len(A)]*(1 if i<=j else 4) for i in range(7)))
        R[:,j]=tmp%P
    return R
def alpha(A,i):
    a=np.roll(A,i%7,axis=1)
    a[:,0:i%7]*=4
    return a*pow(4,i//7,P)%P
def make_series(N):
    v=np.zeros((N,7),dtype=np.int64)
    v[0,1]=1
    for h in range(1,N):
        a=v[:h+1]
        a2=mul(a,a)
        a3=mul(a,a2)
        a5=mul(a3,a2)
        a7=mul(a5,a2)
        co=a7[h]-14*a5[h-1]
        if h>=2:co+=49*a3[h-2]
        if h>=3:co-=36*a[h-3]
        if h<=3:co[0]-=[4,-56,196,-144][h]
        v[h]=(-alpha(co[None,:],1)[0]*pow(28,-1,P))%P
    one=np.zeros_like(v);one[0,0]=1
    seq=[one]
    for i in range(7):seq.append(mul(seq[-1],v))
    t=seq[7].copy()
    for j,c in enumerate([-14,49,-36],1):
        t[j:]+=c*seq[7-2*j][:-j]
    t[:4,0]-=[4,-56,196,-144]
    assert (t%P==0).all()
    return seq
series=make_series(120)
def rk(M):
    A=M.copy();n,m=A.shape
    i=0
    for j in range(m):
        inds=np.flatnonzero(A[i:,j])
        if not len(inds):continue
        a=i+inds[0];A[[i,a]]=A[[a,i]]
        piv=A[i,j:]*pow(int(A[i,j]),-1,P)%P
        idx=i+inds[1:]
        if len(idx):
            A[idx,j:]=(A[idx,j:]-A[idx,j,None]*piv)%P
        i+=1
        if i==n:break
    return i
def matrix(d,e,U,pt=(1,2)):
    cols=[(a,b) for a in range(7) for b in range(d-a,-1,-2)]
    N=len(cols)
    start=max(U)
    T=np.zeros((start,7,N),dtype='int64')
    for j,(a,b) in enumerate(cols):
        off=(d-a-b)//2
        if off<start:T[off:,:,j]=series[a][:start-off]
    rows=[]
    for r,h in enumerate(U):
        if h==0:continue
        q=[np.zeros((7*h,N),dtype='int64')]*r
        for j in range(r,e+1):
            z=alpha(T[:h].transpose(0,2,1).reshape(-1,7),2*(j-r))
            q.append(z.reshape(h,N,7).transpose(0,2,1).reshape(7*h,N)*math.comb(j,r)%P)
        rows.append(np.concatenate(q,axis=1))
    E=np.kron(np.eye(e+1,dtype='int64'),np.array([pow(pt[0],a,P)*pow(pt[1],b,P)%P for a,b in cols]))
    return np.vstack([*rows,E])
def options(w):
    out=[]
    for e in range(1,9):
        for d in range(3,101):
            N=sum(min(7,i+1) for i in range(d,-1,-2))*(1+e)
            U=tuple(max(0,math.ceil((d+(1.44*e-4*j)*w+0.025)/2)) for j in range(e+1))
            if 7*sum(U)+e+1>N:continue
            low=max([0]+[(d+0.02-2*U[j])/(4*j-1.44*e) for j in range(e+1) if 4*j>1.44*e])
            high=min([(2*U[j]-d-0.02)/(1.44*e-4*j) for j in range(e+1) if 4*j<1.44*e])
            if low>=w or high<=w+0.002: continue
            out.append((N,d,e,U,low,high))
    return out
@lru_cache(None)
def works(d,e,U):
    A=matrix(d,e,U)
    return rk(A)==len(A)
if __name__=='__main__':
    w=1.77
    while w<43:
        opts=sorted(options(w),key=lambda z:z[0]**2/(z[-1]-w))
        for i,(n,d,e,U,l,h) in enumerate(opts):
            if works(d,e,U):
                print(n,d,e,U,round(l,6),round(h,6),i,flush=True)
                w=h-0.0001
                break
        else:
            print("NO TEST",w,len(opts));break
