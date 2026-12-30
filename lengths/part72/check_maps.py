"""Map obstruction at length nine in Part LXXII.
Python 3.10+, NumPy. No floating-point operations. Run with assertions on.
"""
from math import isqrt
import sys
import numpy as np

if not __debug__:
    raise SystemExit("enable assertions")
p = int(sys.argv[1]) if len(sys.argv)>1 else 1009
assert 11<=p<=5000 and all(p%a for a in range(2,isqrt(p)+1))
N = 31
one = np.eye(9,dtype=np.int64)
alpha = one[1]
C = (1,-30,273,-820,576)
GRID = [(3,-2),(3,0),(0,3),(2,-1),(4,-3),(4,-4),(3,-1),(2,2),
        (3,4),(1,3),(2,1),(3,2),(1,-2),(4,1),(1,-4),(1,1)]
assert len(set(GRID))==16 and all(0<=a<=4 and -4<=b<=4 and (a>0 or b>0) for a,b in GRID)


def mul(a,b):
    """In F_p[alpha]/(alpha^9-4), which need not be a field."""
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


def rank(matrix):
    """Integer arithmetic with delayed reduction, absolute values <= 400*p^2."""
    A = matrix.copy()
    assert max(A.shape)<400 and A.dtype==np.int64
    r = 0
    for i,row in enumerate(A):
        v = row % p
        nonzero = np.flatnonzero(v)
        if len(nonzero):
            j = int(nonzero[0])
            pivot = v[j:]*pow(int(v[j]),-1,p) % p
            A[i+1:,j:] -= (A[i+1:,j]%p)[:,None]*pivot
            r += 1
    return r


def system(H,e,j):
    # D = 9m/2 on the sign quotient. Cut D-(4e+12) grid orbits.
    m = 2*max(4,(4*e+20)//9)
    b = 9*m//2-4*e-12
    assert 0<=b<=len(GRID)
    basis = [(a,c) for a in range(9) for c in range(m-a,-1,-2)]
    assert len(basis)==9*m//2-11
    jets = np.zeros((e,9,len(basis)),dtype=np.int64)
    for t,(a,c) in enumerate(basis):
        off = (m-a-c)//2
        if off<e:
            jets[off:,:,t] = H[a,:e-off]
    mult = np.array([mul(one[j],v) for v in one]).T
    A = np.concatenate((jets,-mult@jets),axis=2).reshape(9*e,-1)
    if b:
        G = np.array([[pow(x,a,p)*pow(y,c,p)%p for a,c in basis]
                      for x,y in GRID[:b]],dtype=np.int64)
        A = np.vstack((A,np.kron(np.eye(2,dtype=np.int64),G)))
    return m,b,A%p


def smooth():
    # Check whether P(U)-4P(V) is invertible in F_p[U,V]/(P'(U),P'(V)).
    A = np.zeros((8,8),dtype=np.int64)
    A[1:,:7] = np.eye(7,dtype=np.int64)
    for j in range(1,5):
        A[8-2*j,7] = -(9-2*j)*C[j]*pow(9,-1,p) % p
    I = np.eye(8,dtype=np.int64)
    T = A@A%p
    R = I
    for c in C[1:]:
        R = (R@T+c*I)%p
    R = R@A%p
    assert rank((np.kron(R,I)-4*np.kron(I,R))%p)==64


if __name__=="__main__":
    smooth()
    H = branch()
    print("prime",p,"smoothness rank 64")
    print("e m b columns ranks for j=1,2,3,4")
    total = 0
    for e in range(2,32):
        values = []
        for j in range(1,5):
            if (e,j)==(2,2):
                values.append("geometric")
                continue
            m,b,A = system(H,e,j)
            r = rank(A)
            assert r==A.shape[1], (e,j,r,A.shape)
            total += 1
            values.append(str(r))
        print(e,m,b,A.shape[1],*values,flush=True)
    assert total==119
    print("PASS",total,"full column ranks")
