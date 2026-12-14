"""Exact constituent checks for Part XXIII; no integral-point search."""
from math import factorial, prod
from itertools import product
def halves(k, mask, x):
    return tuple(prod(x+i+1 for i in range(k) if (i&mask).bit_count()%2==bit)
                 for bit in (0,1))
def check_masks():
    count=pairs=0
    for k in (4,8,12,16,24,32,64):
        h=k&-k
        y=k*k+1; x=y+k; rows=[]
        for mask in range(1,h):
            r=mask.bit_count()
            C=factorial(r-1)*(k//2**r)*2**sum(b for b in range(h.bit_length()) if mask>>b&1)
            for j in range(r):
                assert sum((-1)**((i&mask).bit_count()%2)*(i+1)**j for i in range(k))==0
            u,v=halves(k,mask,y); U,V=halves(k,mask,x)
            assert u<v and U<V and U*v>V*u
            assert (v-u)*(y+1)**r<=C*v
            assert (v-u)*(y+k)**r>=C*u
            assert (U*v-V*u)*(y+1)**(r+1)<=C*r*(x-y)*U*v
            rows.append((r,C,u,v,U,V))
            count+=1
        for r,C,u,v,U,V in rows:
            for s,E,a,b,c,d in rows:
                if r==s and (x+k)**r<2*(y+1)**r:
                    D=U*b-V*a
                    assert (D>0 if C<=E else D<0)
                    assert U*a<V*b
                    pairs+=1
    assert (count,pairs)==(129,1291)
    print("Exact mask checks:",count,"same-order comparisons:",pairs)
def check_local():
    count=0
    for a,b,x,y in product(range(1,6),range(1,6),(11,23,50),(1,4,9)):
        if a==b:continue
        U=lambda t:t*(t+a+b)
        V=lambda t:(t+a)*(t+b)
        assert U(x)*V(y)-V(x)*U(y)==a*b*(x-y)*(x+y+a+b)>0
        assert V(x)*V(y)-U(x)*U(y)==a*b*(V(x)+V(y)-a*b)>0
        count+=1
    print("Exact four-cube identities:",count)
def check_transport():
    # An abstract allocation with repeated primes and total ratio four;
    # verifies constituent divisibility, not consecutiveness.
    T=[[2,3,5],[6,2,3],[1,4,2]]
    A=[4*prod(T[0]),prod(T[1]),prod(T[2])]
    B=[prod(T[i][j] for i in range(3)) for j in range(3)]
    assert prod(A)==4*prod(B)
    for I,J in product(range(8),repeat=2):
        t=prod(T[i][j] for i in range(3) if I>>i&1 for j in range(3) if J>>j&1)
        assert prod(A[i] for i in range(3) if I>>i&1)%t==0
        assert prod(B[j] for j in range(3) if J>>j&1)%t==0
    print("All 64 submatrix divisibilities checked with repeated prime labels.")
if __name__=="__main__":
    if not __debug__:raise RuntimeError("Run without -O")
    check_masks();check_local();check_transport()
    print("All Part XXIII finite constituent checks passed.")
