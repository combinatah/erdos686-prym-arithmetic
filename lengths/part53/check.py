"""Exact controls for Part LIII. Run with Python 3.9 or later from the project.
The finite examples test identities and projections, not the asymptotic claim.
"""
from fractions import Fraction as Q
from math import gcd, isqrt, lcm, prod
from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parents[1]/"part46"))
from check_contact import branch

if not __debug__:
    raise SystemExit("Run without -O, assertions are required")

def block(k,x):
    return prod(x+i for i in range(1,k+1))

def quad(k,y):
    return 3*y*y+(9-2*k)*y+6-3*k-k*k

def primes_to(n):
    a = bytearray([1])*(n+1)
    for p in range(2,isqrt(n)+1):
        if a[p]:
            a[p*p::p] = bytes((n-p*p)//p+1)
    return [p for p in range(2,n+1) if a[p]]

def trial_remainder(v,pr):
    v = abs(v)
    assert v>0
    for p in pr:
        if p*p>v:
            break
        while v%p==0:
            v //= p
    return v  # 1 or a previously unremoved factor, enough for the > k test

def algebra():
    # Basis 1,r=3*alpha, with r^2=B*r-C. Q(X,Y)=X-xi(Y+j).
    # The local Q here need not satisfy the height cap used in the proof.
    pr = primes_to(200)
    tests,ram,nonzero,reflections = 0,0,0,0
    for k in range(3,35):
        B,C = 2*k-9,3*(6-3*k-k*k)
        delta = B*B-4*C
        assert (4*k)**2 < delta==16*k*k+9 < (4*k+1)**2
        def mul(u,v):
            a,b = u
            c,d = v
            return a*c-C*b*d,a*d+b*c+B*b*d
        def norm(v):
            a,b = v
            return a*a+B*a*b+C*b*b
        for j in range(3,k+1):
            val = quad(k,-j)
            assert val==4*(j-1)*(j-2)-(k-j+1)*(k-j+2)
            assert norm((3*j,1))==3*val
            primes = [p for p in pr if p>k and val%p==0]
            rest = abs(val)
            for p in pr:
                while rest%p==0:
                    rest //= p
            if rest>1:
                assert rest>k and all(rest%p for p in pr if p*p<=rest)
                primes.append(rest)
            if not primes:
                continue
            for t in (1,2,3,6,9):
                for refl in (False,True):
                    i0,j0,x0,dx = (j-2,j,2,Q(1,3))
                    if refl:
                        i0,j0,x0,dx = k+3-j,k+1-j,-k-3,Q(-1,3)
                    z = (3*j*dx,dx)
                    xi = branch(k,i0,j0,t)
                    v = (Q(0),Q(0))
                    for coeff in reversed(xi):
                        a,b = mul(v,z)
                        v = (a+coeff,b)
                    v = (x0-v[0],dx-v[1])
                    den = lcm(*[c.denominator for c in v])
                    w = tuple(int(c*den) for c in v)
                    assert norm(mul((3*j,1),w)) == 3*val*norm(w)
                    for p in primes:
                        assert den%p and norm(w)%p**t==0
                        tests += 1
                        ram += delta%p==0
                        nonzero += norm(w)!=0
                        reflections += refl
    assert tests>0 and ram and nonzero and 2*reflections==tests
    print("local quadratic divisibilities",tests,"nonzero norms",nonzero,"ramified",ram)

def frequency():
    # Small control intervals are quarters. 32*pi(k) can exceed k here.
    pr = primes_to(20000)
    for k in (600,1200,2400,4800,9600):
        q = {j for j in range(3,k+1) if trial_remainder(quad(k,-j),pr)>k}
        for j in range(3,k+1):
            rem = abs(quad(k,-j))
            for p in pr:
                if p>k:
                    break
                while rem%p==0:
                    rem //= p
            assert (rem>1)==(j in q)
        print("sample k",k,"hits",len(q),"first/last quarter",
              sum(j<=k//4 for j in q),sum(j>k-k//4 for j in q))
    total = 0
    for p in pr:
        if p<5 or p>251:
            continue
        sq = {i*i%p for i in range(p)}
        nroots = 0
        for k in range(p):
            delta = (16*k*k+9)%p
            count = sum(quad(k,-j)%p==0 for j in range(p))
            assert count==int(delta in sq)+int(delta in sq and delta!=0)
            nroots += count
            total += 1
        assert nroots==p-1 and (16*(p-1)**2+9)%p==25%p
    print("finite-field root counts",total)

# Univariate lists are in ascending degree. Empty list is zero.
def trim(v):
    while v and not v[-1]:
        v.pop()
    return v

def add(u,v):
    w = list(u)+[0]*max(0,len(v)-len(u))
    for i,a in enumerate(v):
        w[i] += a
    return trim(w)

def scale(u,a):
    return trim([x*a for x in u])

def mul(u,v):
    w = [0]*(len(u)+len(v))
    for i,x in enumerate(u):
        for j,y in enumerate(v):
            w[i+j] += x*y
    return trim(w)

def divmodpoly(u,v):
    assert v
    w = u[:]
    q = [0]*max(0,len(u)-len(v)+1)
    while w and len(w)>=len(v):
        d = len(w)-len(v)
        a = Q(w[-1],v[-1])
        q[d] = a
        for i,x in enumerate(v):
            w[i+d] -= a*x
        trim(w)
    return trim(q),w

def divexact(u,v):
    q,r = divmodpoly(u,v)
    assert not r
    return q

def monic(v):
    return scale(v,Q(1,v[-1])) if v else []

def pgcd(u,v):
    while v:
        u,v = v,divmodpoly(u,v)[1]
    return monic(u)

def squarefree(v):
    if not v:
        raise ValueError("zero projection")
    dv = [i*x for i,x in enumerate(v)][1:]
    return monic(divexact(v,pgcd(v,dv)))

def ev(v,z):
    a = 0
    for x in reversed(v):
        a = z*a+x
    return a

def interpolate(values):
    v,base = [],[Q(1)]
    for i in range(len(values)):
        v = add(v,scale(base,values[0]))
        base = scale(mul(base,[-i,1]),Q(1,i+1))
        values = [b-a for a,b in zip(values,values[1:])]
    assert all(x.denominator==1 for x in v)
    return [int(x) for x in v]

def det(A):
    sign,last = 1,1
    for i in range(len(A)-1):
        a = next((r for r in range(i,len(A)) if A[r][i]),None)
        if a is None:
            return 0
        if a!=i:
            A[i],A[a] = A[a],A[i]
            sign *= -1
        for r in range(i+1,len(A)):
            for c in range(i+1,len(A)):
                x = A[r][c]*A[i][i]-A[r][i]*A[i][c]
                assert x%last==0
                A[r][c] = x//last
        last = A[i][i]
    return sign*A[-1][-1]

def norm(f,h):
    # determinant of multiplication by h in Z[Y]/f, monic f
    assert f[-1]==1
    n = len(f)-1
    h = h[:]
    while len(h)>n:
        c = h[-1]
        d = len(h)-len(f)
        for i,x in enumerate(f):
            h[i+d] -= c*x
        assert h.pop()==0
    h += [0]*(n-len(h))
    A = []
    for _ in range(n):
        A.append(h)
        h = [a-h[-1]*b for a,b in zip([0]+h[:-1],f)]
    return det(A)


# A bivariate polynomial for the controls is a list of linear factors
# (a,b,c) standing for aX+bY+c. One polynomial for each required equation.
def prodpoly(factors):
    v = [1]
    for u in factors:
        v = mul(v,u)
    return v

def specialize(g,x,y):
    return prodpoly(add(add(scale(x,a),scale(y,b)),[c]) for a,b,c in g)

def projection(k,ratio,b,eqs):
    # b=None denotes the old Y projection; otherwise T=X+Y^2+bY.
    degY = k if b is None else 2*k
    bound = k*max(len(g) for g in eqs)
    content = []
    for z in range(degY*(len(eqs)-1)+1):
        def at(t):
            x,y = ([0,1],[t]) if b is None else ([t,-b,-1],[0,1])
            def F(v):
                return prodpoly(add(v,[i]) for i in range(1,k+1))
            f = add(F(x),scale(F(y),-ratio))
            assert len(f)==degY+1 and abs(f[-1])==1
            f = scale(f,f[-1])
            h = []
            for g in reversed(eqs):
                h = add(specialize(g,x,y),scale(h,z))
            return norm(f,h)
        v = interpolate([at(t) for t in range(bound+1)])
        assert ev(v,-3)==at(-3) and ev(v,bound+2)==at(bound+2)
        content = pgcd(content,v)
        if len(content)==1:
            break
    return squarefree(content)

def forbidden(k):
    return ([(0,1,i) for i in range(1,k+1)]
            +[(1,-1,-s) for s in range(1-k,k)]
            +[(1,1,k+1-s) for s in range(1-k,k)])

def primitive(v):
    d = lcm(*(x.denominator for x in v))
    z = [int(d*x) for x in v]
    return [x//gcd(*z) for x in z]

def cleaned(k,ratio,b,eqs):
    a = projection(k,ratio,b,eqs)
    bad = projection(k,ratio,b,eqs+[forbidden(k)])
    return primitive(divexact(a,bad))

def projection_tests():
    k = 4
    L,U,W = (1,-1,-2),(1,1,k+3),(1,0,-12)
    # The two X witnesses for Y satisfy X=Y+2 or X=-k-3-Y.
    g = [6-3*k-k*k,9-2*k,3]
    for eq in ([L],[U]):
        red = projection(k,4,None,[eq])
        assert not divmodpoly(red,g)[1]
    assert projection(k,4,None,[[L],[U]])==[1]
    print("quadratic survives separate Y projections; joint projection constant")
    assert cleaned(k,4,1,[[L]])==[1]
    # The common line X=12 gives four distinct points. The extra line
    # X=Y+2 gives two grid points and two quadratic points in the union.
    e = [[L,W]]
    d = [len(projection(k,4,b,e))-1 for b in range(9)]
    assert max(d)==8
    b = d.index(8)
    raw = cleaned(k,4,b,e)
    assert raw==cleaned(k,4,b,[[L,W],[U,W]]) and len(raw)==5
    assert len(projection(k,4,k+1,[[W]]))<len(projection(k,4,b,[[W]]))
    p = next(p for p in primes_to(500) if all(ev(raw,i)%p for i in range(p)))
    print("mixed control shear",b,"raw degree 8, cleaned degree 4, no roots modulo",p)
    # The changed multiplier plants an actual disjoint point and a reflection.
    R = block(4,8)//block(4,0)
    assert R==495
    e = [[(1,0,-8)]]
    b = 2
    assert len(projection(k,R,b,e))==5
    a = cleaned(k,R,b,e)
    assert len(a)==5 and ev(a,8)==ev(a,8+25-5*b)==0
    print("ratio-495 control keeps both integer images",8,8+25-5*b)

    e = [[(1,0,-8),(1,0,13)]]
    b = 1
    assert len(projection(k,R,b,e))==9
    orb = cleaned(k,R,b,e)
    imgs = [x+y*y+b*y for x in (8,-13) for y in (0,-5)]
    assert len(set(imgs))==4
    linear = prodpoly([[-x,1] for x in imgs])
    assert not divmodpoly(orb,linear)[1]
    assert all(block(4,x)==495*block(4,y) for x in (8,-13) for y in (0,-5))
    assert [x%2 for x in linear]==[0,0,1,0,1]
    for p in primes_to(101):
        assert modular_degree(orb,p)>=4
    print("full orbit images",imgs,"preserved modulo 26 primes with multiplicities")
    control = prodpoly([[-x,0,1] for x in (2,3,6)])
    assert modular_degree(control,5)==2
    assert all(modular_degree(control,p)>=1 for p in primes_to(101))
    print("three-quadratic control gcd degree modulo 5",modular_degree(control,5))

def modular_degree(poly,p):
    # For (T^p-T)^4 the gcd degree is the sum of root multiplicities capped at four.
    a = trim([v%p for v in poly])
    assert a
    total = 0
    for x in range(p):
        b = a
        for _ in range(4):
            if ev(b,x)%p:
                break
            total += 1
            q,r = divmodpoly(b,[-x,1])
            assert (not r or not r[0]%p) and q
            b = [int(t)%p for t in q]
    return total

if __name__=="__main__":
    if not __debug__:
        raise SystemExit("assertions required")
    algebra()
    frequency()
    projection_tests()
    print("PASS")
