"""Map obstruction at length nine in Part LXXIII.
Python 3.10+, NumPy. No floating-point operations. Run with assertions on.
"""
from pathlib import Path
from hashlib import sha256
import struct
import sys
import numpy as np

if not __debug__:
    raise SystemExit("enable assertions")
p=int(sys.argv[1])

assert p in (7,13)
assert pow(p,9,27)==1 and pow(p,3,27)!=1
cases = list(range(4,10)) if p==7 else [2,3]+list(range(10,30))

N = 31
one = np.eye(9,dtype=np.int64)
alpha = one[1]
C = (1,-30,273,-820,576)
def mul(a,b):
    """Multiply in F_p[alpha]/(alpha^9-4)."""
    c = np.convolve(a,b)
    c[:8] += 4*c[9:]
    return c[:9] % p


def branch():
    """Coefficients of H(z)^a in the variable z^2."""
    H = np.zeros((10,N,9),dtype=np.int64)
    H[0,0] = one[0]
    for a in range(1,10):
        H[a,0] = mul(H[a-1,0],alpha)

    def residual(i):
        val = sum(c*(H[9-2*j,i-j]-(4*one[0] if j==i else 0))
                  for j,c in enumerate(C) if j<=i)
        return val % p

    for i in range(1,N):
        for a in range(2,10):
            H[a,i] = sum(mul(H[a-1,i-j],H[1,j]) for j in range(i)) % p
        # H_i is initially zero. Inverse derivative at alpha is alpha/36.
        v = -mul(alpha,residual(i))*pow(36,-1,p) % p
        for a in range(1,10):
            H[a,i] = (H[a,i]+a*mul(v,H[a-1,0])) % p
    assert all(not residual(i).any() for i in range(N))
    return H



def echelon(B):
    """Reduced row echelon form and pivot columns over F_p."""
    A=B.copy()%p
    i=0
    piv=[]
    for j in range(A.shape[1]):
        pivot=np.flatnonzero(A[i:,j])
        if not len(pivot):continue
        k=i+pivot[0]
        A[[i,k]]=A[[k,i]]
        w=A[i]*pow(int(A[i,j]),-1,p)%p
        A=(A-A[:,j:j+1]*w)%p
        A[i]=w
        piv.append(j)
        i+=1
        if i==A.shape[0]:break
    return A,piv

def kernel(B):
    A,pivs=echelon(B)
    non=[i for i in range(A.shape[1]) if i not in pivs]
    K=np.eye(A.shape[1],dtype=np.int64)[:,non]
    K[pivs]=-A[:len(pivs),non]%p
    assert not (B@K%p).any()
    return K

def mats(H,e,T=0,offset=0,details=False):
    """Eight linear coefficients of the projected jet map."""
    l=4*e+T
    n=max(4,(l+19)//9)
    b=9*n-11-l
    basis=[(a,c) for a in range(9) for c in range(2*n-a,-1,-2)]
    A=np.zeros((e,9,len(basis)),dtype=np.int64)
    for j,(a,c) in enumerate(basis):
        h=n-(a+c)//2
        if h<e:A[h:,:,j]=H[a,:e-h]
    assert len(basis)==9*n-11 and b>=0
    uncut=A.copy()
    chosen=[]
    if b:
        grid=[(a,c) for a in range(5) for c in range(-4,5) if (a or c>0) and a<=p//2 and abs(c)<=p//2]
        import random
        random.Random(408+offset).shuffle(grid)
        G=np.array([[pow(x,a,p)*pow(y,c,p)%p for a,c in basis] for x,y in grid],dtype=np.int64)
        ids=echelon(G.T)[1][:b]
        assert len(ids)==b
        chosen=[grid[i] for i in ids]
        J=kernel(G[ids])
        A=A@J%p
    D=A.reshape(9*e,-1)
    K=kernel(D.T)
    assert K.shape==(9*e,9*e-l), (e,T,K.shape,l)
    mat=[]
    for j in range(1,9):
        mult=np.array([mul(one[j],v) for v in one]).T
        mat.append(K.T@(mult@A).reshape(9*e,-1)%p)
    if details: return np.array(mat),n,chosen,uncut,basis
    return np.array(mat)

def rank(A):
    A=A.copy()%p
    i=0
    for j in range(A.shape[1]):
        s=np.flatnonzero(A[i:,j]%p)
        if not len(s):continue
        h=i+s[0]
        A[[i,h]]=A[[h,i]]
        w=A[i,j:]*pow(int(A[i,j]),-1,p)%p
        A[i+1:,j:]-=(A[i+1:,j:j+1]%p)*w
        i+=1
        if i>=len(A): break
    return i

def raw_rank(uncut,basis,chosen,v):
    """Rank of the original pair equations, including the point evaluations."""
    e,_,s=uncut.shape
    w=np.array([0]+list(v),dtype=np.int64)
    a=uncut.reshape(9*e,-1)
    # Multiply each row of the transposed jet matrix by the residue target
    # using the rule alpha^9 = 4, without projecting away any coefficients.
    b=np.zeros_like(uncut)
    for j,c in enumerate(w):
        for i in range(9):
            carry,r=divmod(i+j,9)
            b[:,r,:]+=c*uncut[:,i,:]*(1+3*carry)
    T=np.hstack((a,-b.reshape(9*e,-1)))
    if chosen:
        G=np.array([[pow(x,i,p)*pow(y,j,p)%p for i,j in basis] for x,y in chosen],dtype=np.int64)
        T=np.vstack((T,np.kron(np.eye(2,dtype=np.int64),G)))
    return rank(T)-s-len(chosen)

def export(e):
    A,n,Z,B,basis=mats(H,e,e//2,0,True)
    f=Path(f"m{p}-{e}.bin")
    f.write_bytes(struct.pack("<4i",p,4*e,*A.shape[1:])+A.astype("uint8").tobytes())
    for j in [1,3,4]:
        v=[int(i==j) for i in range(1,9)]
        assert raw_rank(B,basis,Z,v)==rank(A[j-1])
    print(f.name,n,len(Z),sha256(f.read_bytes()).hexdigest())

def audit(e):
    f=Path(f"m{p}-{e}.bin")
    A,n,Z,B,basis=mats(H,e,e//2,0,True)
    assert f.read_bytes()==struct.pack("<4i",p,4*e,*A.shape[1:])+A.astype("uint8").tobytes()
    lines=Path(str(f)+".hits").read_text().splitlines()
    assert len(lines)=={2:188,3:1}.get(e,0),(p,e,len(lines))
    if lines:
        M,n2,Z2,B2,basis2=mats(H,e,0,1,True)
        for line in lines:
            r,*v=map(int,line.split())
            assert len(v)==8 and r<4*e and raw_rank(B,basis,Z,v)==r
            assert rank((np.array(v)[:,None,None]*M).sum(axis=0))==4*e
            assert raw_rank(B2,basis2,Z2,v)==4*e
    print("PASS",p,e,"rechecked",len(lines),"unresolved",0)

if __name__=="__main__":
    H=branch()
    assert len(sys.argv)==3 and sys.argv[2] in ("build","audit")
    for e in cases:
        (export if sys.argv[2]=="build" else audit)(e)
