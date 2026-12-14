"""Exact local and elimination tests. Small runs test identities, not the asymptotic bound."""
from fractions import Fraction as Q
from itertools import product
from math import factorial, gcd, lcm, prod
from pathlib import Path
from random import Random
import sys
sys.path.insert(0,str(Path(__file__).resolve().parents[1]/"part46"))
from check_contact import branch, mul, shifted

if not __debug__:
    raise SystemExit("assertions required")

def block(k,x):
    return prod(x+i for i in range(1,k+1))

def basis(k):
    return [(a,b) for a in range(k) for b in range(4*k+1-a)]

def binpoly(z,d):
    v = [Q(1)]+[0]*(len(z)-1)
    for r in range(d):
        v = [x/(r+1) for x in mul(v,[z[0]-r]+z[1:])]
    return v

def jets(k,i,j,t):
    M = lcm(*range(1,k+1))
    x = [v*M**(2*r) for r,v in enumerate(branch(k,i,j,t))]
    y = [-j,M*M]+[0]*(t-2)
    left = [binpoly(x,a) for a in range(k)]
    right = [binpoly(y,b) for b in range(k+1)]
    for b in range(k+1,4*k+1):
        right.append(mul(right[k],right[b-k]))
    columns = [mul(left[a],right[b]) for a,b in basis(k)]
    for r,line in enumerate(zip(*columns)):
        assert all(v.denominator==1 and abs(v)<=2**(40*k+16*k*r) for v in line)
        yield list(map(int,line))

def value(k,m,n):
    def binom(z,a):
        return prod(z-r for r in range(a))//factorial(a)
    return [binom(m,a)*binom(n,b%k)*binom(n,k)**(b//k) for a,b in basis(k)]

def kernel(rows):
    N = len(rows[0])
    piv = {}
    for row in rows:
        for i in range(N):
            v = row[i]
            if not v:
                continue
            if i not in piv:
                piv[i] = row
                break
            row = [x*piv[i][i]-v*y for x,y in zip(row,piv[i])]
            den = gcd(*row) or 1
            row = [x//den for x in row]
    z = [Q(0)]*N
    for i in range(N-1,-1,-1):
        if i not in piv:
            z[i] = Q(1+i%5)
        else:
            z[i] = -sum(x*y for x,y in zip(piv[i],z))/piv[i][i]
    den = lcm(*(v.denominator for v in z))
    w = [int(v*den) for v in z]
    assert any(w) and all(sum(x*y for x,y in zip(row,w))==0 for row in rows)
    return w

def det(A):
    last,sign = 1,1
    for i in range(len(A)-1):
        pivot = next((r for r in range(i,len(A)) if A[r][i]),None)
        if pivot is None:
            return 0
        if pivot!=i:
            A[i],A[pivot] = A[pivot],A[i]
            sign *= -1
        for r in range(i+1,len(A)):
            for c in range(i+1,len(A)):
                n = A[r][c]*A[i][i]-A[i][c]*A[r][i]
                assert n%last==0
                A[r][c] = n//last
        last = A[i][i]
    return sign*A[-1][-1]

def res_at(k,z,y):
    # Multiply by (k!)^6 H in Z[X]/(F(X)-4F(y)) and take the determinant.
    f = shifted(k,0)
    f[0] -= 4*block(k,y)
    P = [0]*k
    for (a,b),v in zip(basis(k),z):
        j = b%k
        top = v*factorial(k)**6
        top *= prod(y-r for r in range(j))*prod(y-r for r in range(k))**(b//k)
        den = factorial(a)*factorial(j)*factorial(k)**(b//k)
        assert top%den==0
        row = [top//den]
        for r in range(a):
            row = [x-r*u for x,u in zip([0]+row,row+[0])]
        for idx,c in enumerate(row):
            P[idx] += c
    A = []
    for _ in range(k):
        A.append(P)
        P = [x-P[-1]*u for x,u in zip([0]+P[:-1],f)]
    return det(A)

def trim(v):
    while v and not v[-1]:
        v.pop()
    return v

def evalp(v,y):
    s = 0
    for a in reversed(v):
        s = s*y+a
    return s

def interpolate(values):
    v,base = [Q(0)]*len(values),[Q(1)]
    for d in range(len(v)):
        for r,x in enumerate(base):
            v[r] += x*values[0]
        values = [b-a for a,b in zip(values,values[1:])]
        base = [(a-d*b)/(d+1) for a,b in zip([0]+base,base+[0])]
    assert all(x.denominator==1 for x in v)
    return trim(list(map(int,v)))

def remove(v,a):
    mult = 0
    while v and not evalp(v,a):
        tail = v[-1]
        q = [tail]
        for x in v[-2:0:-1]:
            tail = a*tail+x
            q.append(tail)
        v = q[::-1]
        mult += 1
    return mult,v

def gcd_upper(f,g):
    # A degree-preserving reduction bounds the true gcd degree from above.
    p = 1000003
    assert all(p%d for d in range(2,1001))
    assert f[-1]%p and g[-1]%p
    f,g = [x%p for x in f],[x%p for x in g]
    while g:
        while f and len(f)>=len(g):
            r = len(f)-len(g)
            f = trim([(x*g[-1]-f[-1]*y)%p for x,y in zip(f,[0]*r+g)])
        f,g = g,f
    return len(f)-1

def project(k,i,j,t,plant=False):
    rows = list(jets(k,i,j,t))
    if plant:
        assert block(k,2)==4*block(k,1)
        rows.append(value(k,2,1))
    z = kernel(rows)
    v = interpolate([res_at(k,z,y) for y in range(4*k*k+1)])
    assert v
    for y in (-k-1,-j,1,4*k*k+7):
        assert evalp(v,y)==res_at(k,z,y)
    for a in range(1,k+1):
        h,v = remove(v,-a)
        if a==j:
            assert h>=t
    assert v and (not plant or evalp(v,1)==0)
    return v

def windows():
    rng = Random(68652)
    count = 0
    for k in (100,500,1500):
        for b in (1,k//10,k//10+1,k//3,k//2):
            for B in (1,2,5,11,21):
                for _ in range(20):
                    A = 24 if 10*b<=k else 6
                    s,w = [0]*B,[0]*B
                    for i in rng.sample(range(k),b):
                        s[i*B//k] += 1
                        w[i*B//k] += rng.randrange(1,100000)
                    W = sum(w)
                    L = 4*W if A==24 else Q(10*W,9)
                    good = False
                    for u,x in zip(s,w):
                        t = (8*B*A*k*b)//(8*B*u+b)
                        assert t*u<=A*k*b and t<=192*k*B
                        if 9*b*B*x >= W*(8*B*u+b):
                            good = True
                            assert u>0 and 4*t*x>=19*k*L
                    assert good
                    count += 1
    print("weighted window tests",count)

def controls():
    tests = 0
    for k in range(2,9):
        M = lcm(*range(1,k+1))
        for i,j in product(range(1,k+1),repeat=2):
            t = 6
            A = list(jets(k,i,j,t))
            x = [v*M**(2*r) for r,v in enumerate(branch(k,i,j,t))]
            for r in (2,5,11*13):
                m = int(evalp(x,r))
                n = -j+M*M*r
                assert (block(k,m)-4*block(k,n))%r**t==0
                p = value(k,m,n)
                for v,col in zip(p,zip(*A)):
                    assert (v-evalp(col,r))%r**t==0
                    tests += 1
    print("scaled high-order substitution checks",tests)

def uneven():
    # The indicated block may contain all or just part of a column's mass.
    # Fractions model exact normalized weights. L is chosen after E so this
    # checks the implication, without needing actual disjoint solutions.
    rng = Random(686520)
    count,threshold = 0,0
    for k in (2,3,7,19,83,1024,65537):
        for delta in map(Q,("1/4","1/7","1/13","1/41")):
            D = -((-8*k)//delta)
            N = k*(D+1)-k*(k-1)//2
            for _ in range(72):
                a = rng.randint(1,min(96,k))
                nums = [rng.randrange(10000)**rng.randint(1,4) for i in range(a)]
                nums[rng.randrange(a)] += 1
                z = [Q(r,sum(nums)+rng.randrange(17)) for r in nums]
                x = [max(Q(0),r-(1+delta)/k) for r in z]
                S,E = sum(x),sum(r*r for r in x)
                if not E:
                    continue
                q = [int(4*a*r/S) for r in x]
                assert 3*a<=sum(q)<=4*a and S*S<=a*E
                p = [Q(r,sum(q)) for r in q]
                assert 4*S*sum(u*v for u,v in zip(p,x))>=3*E
                assert 9*S**2*sum(r*r for r in p)<=16*E
                sigma = delta
                while 2*sigma<=delta+3*k*E/(4*S):
                    sigma *= 2
                assert 8*sigma*S>=3*k*E and sigma<=k
                assert k*sum(u*v for u,v in zip(p,z))>=1+sigma
                t = [int(D*k*u/(1+sigma/2)) for u in p]
                T,V = sum(t),sum(v*v for v in t)
                assert 4*(N-T)>=delta*k*D and V*E<=51*D**2
                J = 1+int((24*D+Q(32*V,D))/delta)
                assert (N-T)*J>6*D*T+8*k*V and J*delta*E<=2048*D
                gain = sum(u*v for u,v in zip(t,z))
                assert gain >= D*(1+delta/4)
                L = 1+int(16384/(delta*delta*E))
                assert D*L+2*D+J+delta*D*L/16 < gain*L
                if L>=D:
                    assert D*L+2*D+J+Q(k*D,2) < gain*L
                count += 1
                threshold += L>=D
    print('unequal-order budgets',count,'including LLL range',threshold)

def capped():
    count = 0
    # h and k are relaxed independently to exercise the cap with small data.
    C = 2**22
    for h in (C,C+1,5*C,91*C,10**14):
        for k in (200,10**8,10**15):
            for b in (1,k//10,k//10+1,51*k//100):
                A = 24 if 10*b<=k else 6
                B = max(1,min(h//C,b*h*h//(k*C)))
                W = max(b*h,(C*k+h-1)//h)
                assert C*B<=h and C*k*B<=W*h
                N = k*(7*k+3)//2
                J = k*b*h//4
                for s in (1,max(1,b//B),b):
                    t = 8*B*A*k*b//(8*B*s+b)
                    assert (N-s*t)*J>10*k*s*t*t
                    count += 1
    print('clamped block budgets',count)

def modular_complement():
    from math import comb
    tests = 0
    for p in range(5,100):
        if any(p%d==0 for d in range(2,p)):
            continue
        for k in range(2,p):
            e = p-k-1
            def residue(i):
                return (-1)**i * comb(e,i) * factorial(k) % p if i<=e else 0
            vals = [residue(i) for i in range(p)]
            assert vals==[block(k,i)%p for i in range(p)]
            if k+1==p:
                assert all(((x>e and y>e)==((vals[x]-4*vals[y])%p==0))
                           for x,y in product(range(p),repeat=2))
            tests += 1
    print('finite-field complement checks',tests)

if __name__=="__main__":
    modular_complement()
    capped()
    uneven()
    windows()
    controls()
    for k in (3,4,5,6):
        t = 5*k
        v = project(k,1,1,t)
        w = project(k,k,2,t)
        h = gcd_upper(v,w)
        assert h==0
        print("unplanted",k,"degrees",len(v)-1,len(w)-1,"gcd",h)
    v,w = project(6,1,1,30,True),project(6,6,2,30,True)
    g = gcd_upper(v,w)
    assert g==1 and evalp(v,1)==evalp(w,1)==0
    print("planted overlapping ratio-four pair recovered; gcd degree",g)
    print("PASS")
