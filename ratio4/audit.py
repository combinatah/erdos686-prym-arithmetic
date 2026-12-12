"""Exact Gram certificate for the 128-bit reduction."""
from pathlib import Path
import json
if not __debug__: raise RuntimeError("Run without -O")
def det(A):
    # Bareiss elimination with row pivoting and exact division.
    A=[row[:] for row in A]
    n=len(A)
    sign=prev=1
    for i in range(n-1):
        if not A[i][i]:
            j=next(j for j in range(i+1,n) if A[j][i])
            A[i],A[j]=A[j],A[i]
            sign=-sign
        pivot=A[i][i]
        for j in range(i+1,n):
            for k in range(i+1,n):
                A[j][k],r=divmod(A[j][k]*pivot-A[j][i]*A[i][k],prev)
                assert not r
        prev=pivot
    return sign*A[-1][-1]
def mul(A,B):
    return [[sum(x*y for x,y in zip(r,c)) for c in zip(*B)] for r in A]
def check(M,T,bits):
    for A in (M,T):
        assert len(A)==8 and all(len(r)==8 and all(type(t)==int for t in r) for r in A)
    assert all(M[i][j]==int(i==j) for j in range(6) for i in range(8))
    assert abs(det(T))==1
    B=mul(T,M)
    G=mul(B,list(zip(*B)))
    prev=1
    values=[]
    for n in range(1,9):
        d=det([r[:n] for r in G[:n]])
        assert d >= prev << (2*bits)
        values.append(((d//prev).bit_length()-1)//2)
        prev=d
    print('Certified Gram-Schmidt exponents',values)
check(**json.loads(Path('certificate.json').read_text()),bits=95)
