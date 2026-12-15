"""Complementary Taylor data in Part LXVIII. Exact, Python 3.9+.
Run without -O. Local tests use integer approximations on formal branches.
"""
from fractions import Fraction as Q
from itertools import product
from math import lcm, comb

from scheme import choose


def mul(a,b):
    return [sum(a[j]*b[i-j] for j in range(i+1)) for i in range(len(a))]


def sequence(u,k):
    # Direct polynomial evaluation of binom(u-1,i) over truncated Q-series.
    seq = [[1]+[0]*(len(u)-1)]
    for i in range(1,k+1):
        v = [u[0]-i]+u[1:]
        seq.append([Q(x,i) for x in mul(seq[-1],v)])
    return seq


def branch(k,r,c,a):
    # Solve G(u) = c z with u(0)=r, by direct rational substitution.
    u = [r]+[0]*(a-1)
    slope = sequence([r,1],k)[-1][1]
    for s in range(1,a):
        coeff = sequence(u,k)[-1][s]
        u[s] = ((c if s==1 else 0)-coeff)/slope
    seq = sequence(u,k)
    assert seq[-1] == [0,c]+[0]*(a-2)
    return u,seq[:-1]


def integer(q):
    assert Q(q).denominator==1
    return int(q)


def matmul(A,B):
    cols = list(zip(*B))
    return [[sum(x*y for x,y in zip(row,col)) for col in cols] for row in A]


def conv(E,L,s):
    n = len(E[0])
    result = [[0]*n for _ in range(n)]
    for j in range(s+1):
        term = matmul(E[j],L[s-j])
        result = [[u+v for u,v in zip(r,t)] for r,t in zip(result,term)]
    return result


def blocks(k,a):
    M = lcm(*range(1,k+1))
    I = list(product(range(k),repeat=2))
    X = [branch(k,r+1,4,a) for r in range(k)]
    Y = [branch(k,r+1,1,a) for r in range(k)]
    E = [[] for _ in range(a)]
    for r,t in I:
        out = [mul(X[r][1][i],Y[t][1][j]) for i,j in I]
        for s in range(a):
            E[s].append([integer(v[s]*M**s) for v in out])
    L = [[[(1 if (r+t-i-j)%2==0 else -1)*comb(r,i)*comb(t,j)
           for i,j in I] for r,t in I]]
    for s in range(1,a):
        H = conv(E[1:],L,s-1)
        L.append([[-u for u in row] for row in matmul(L[0],H)])
    for s in range(a):
        target = [[int(s==0 and i==j) for j in I] for i in I]
        assert conv(E,L,s)==target
        assert conv(L,E,s)==target
    return X,Y,E,L


def rank(A,p):
    B = [[v%p for v in row] for row in A]
    if not B or not B[0]:
        return 0
    i = 0
    for j in range(len(B[0])):
        t = next((s for s in range(i,len(B)) if B[s][j]),None)
        if t is None:
            continue
        B[t],B[i] = B[i],B[t]
        inv = pow(B[i][j],-1,p)
        for r in range(i+1,len(B)):
            scale = B[r][j]*inv%p
            if scale:
                B[r] = [(x-scale*y)%p for x,y in zip(B[r],B[i])]
        i += 1
    return i


def complementary(k,L):
    # Each prefix tests all lower orders without recomputing the series.
    p = 1000003
    count = 0
    n = k*k
    coords = list(product(range(k),repeat=2))
    for a in range(2,len(L)+1):
        d = (4*a-1)*k//4-k//40
        top = [(v,r) for v in range(a) for r,(i,j) in enumerate(coords)
               if i+j+v*k>d]
        assert len(top)<=2*n
        omit = (4*n+3*a-1)//(3*a)
        assert 3*a*omit>=4*n
        for holes in (list(range(omit)),list(range(n-omit,n)),
                      sorted(range(n),key=lambda r: (r%k-r//k)%k)[:omit]):
            # L_s in this script is M^s times the inverse block.
            # The diagonal scalings by M do not affect rank modulo p.
            A = [[L[v-w][r][c] if w<=v else 0
                  for w in range(a) for c in holes] for v,r in top]
            assert rank(A,p)==len(top)
            count += 1
    return count


def val(x,p):
    assert x
    v = 0
    while x%p==0:
        x //= p
        v += 1
    return v


def local(k,X,Y,E):
    M = lcm(*range(1,k+1))
    a = len(E)
    count = 0
    for p in (2,3,5,7):
        if p>k:
            continue
        for e in (1,3):
            w = p**e
            modulus = p**(a*e)
            def specialize(u):
                return sum(integer(x*M**s)*w**s for s,x in enumerate(u))
            for r,t in product(range(k),repeat=2):
                x,y = specialize(X[r][0]),specialize(Y[t][0])
                assert (x-r-1)%(M*w)==(y-t-1)%(M*w)==0
                assert (choose(x-1,k)-4*M*w)%modulus==0
                assert (choose(y-1,k)-M*w)%modulus==0
                assert val(choose(y-1,k),p)==val(M,p)+e
                for i,j in product(range(k),repeat=2):
                    expected = sum(E[s][r*k+t][i*k+j]*w**s for s in range(a))
                    exact = choose(x-1,i)*choose(y-1,j)
                    assert (exact-expected)%modulus==0
                count += 1
    return count


def assignments():
    count = 0
    for k in range(2,33):
        M = lcm(*range(1,k+1))
        for n in range(300):
            N = comb(n+k,k)
            for p in (2,3,5,7,11,13,17,19,23,29,31,37,41,43):
                e = val(N,p)
                assert e<=max(val(n+i,p) for i in range(1,k+1))
                if e>val(M,p):
                    assert sum((n+i)%(p**e)==0 for i in range(1,k+1))==1
                    count += 1
    return count


if __name__=='__main__':
    assert __debug__, 'Do not use Python -O'
    total = [0,0,0]
    for k in range(2,8):
        X,Y,E,L = blocks(k,8)
        checks = [2*len(L),complementary(k,L),local(k,X,Y,E)]
        print("k, inverse blocks, ranks, local specializations",k,*checks,flush=True)
        total = [x+y for x,y in zip(total,checks)]
    print("totals",*total)
    print("Unique prime-power positions",assignments())
