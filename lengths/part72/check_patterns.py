"""Classify the positive moment surplus using exact rational elimination."""
from fractions import Fraction
from math import lcm, gcd

if not __debug__:
    raise SystemExit("enable assertions")


def partitions(n):
    """Restricted growth strings, one per partition of the ordered offsets."""
    if n==0:
        yield ()
    else:
        for t in partitions(n-1):
            for i in range(max(t,default=-1)+2):
                yield t+(i,)


def kernel(rows):
    n=len(rows[0])
    A=[[Fraction(x) for x in row] for row in rows]
    pivots=[]
    for c in range(n):
        i=len(pivots)
        src=next((j for j in range(i,len(A)) if A[j][c]),None)
        if src is None:
            continue
        pivots.append(c)
        A[i],A[src]=A[src],A[i]
        A[i]=[x/A[i][c] for x in A[i]]
        for j in range(len(A)):
            if j!=i and A[j][c]:
                A[j]=[x-A[j][c]*y for x,y in zip(A[j],A[i])]
    for c in range(n):
        if c not in pivots:
            v=[Fraction(j==c) for j in range(n)]
            for i,j in enumerate(pivots):
                v[j]=-A[i][c]
            yield v


def classify(k):
    count=0
    lines=[]
    for t in partitions(k):
        count+=1
        n=max(t)+1
        s=sum(a!=b for a in t for b in t)
        r=s//k+1
        if n==1 or r>=k:
            continue
        rows=[[sum((i-k//2)**d for i,v in enumerate(t) if v==j)
               for j in range(n)] for d in range(r)]
        B=list(kernel(rows))
        # If two label coordinates coincide on the entire kernel, this
        # exact partition is impossible. A finite union of proper rational
        # subspaces cannot cover a rational vector space.
        if len(set(zip(*B)))!=n:
            continue
        assert len(B)==1
        u=[B[0][i] for i in t]
        mul=lcm(*(x.denominator for x in u))
        z=[int(x*mul) for x in u]
        norm=gcd(*z)*(1 if next(x for x in z if x)>0 else -1)
        z=tuple(x//norm for x in z)
        d=next(a for a in range(1,k) if sum(x*(i-k//2)**a for i,x in enumerate(z)))
        assert d*k>s and sum(z)==0
        lines.append((d,s,z))
    assert (count,len(lines))=={7:(877,3),9:(21147,2)}[k]
    for d,s,z in sorted(lines):
        print(k,d,s,*z)
    print("PASS",k,count,"partitions",len(lines),"rays up to sign")


if __name__=="__main__":
    print("k order support primitive_weights")
    classify(7)
    classify(9)
