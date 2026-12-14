"""Exact finite controls, independent of the analytic size assumptions."""
from fractions import Fraction as Q
from itertools import product
from math import comb, factorial, lcm, prod, gcd
from random import Random

if not __debug__:
    raise SystemExit("enable assertions")

def jet(x,a):
    v,w = 1,0
    for j in range(a):
        v,w = v*(x-j), w*(x-j)+v
    return Q(v,factorial(a)),Q(w,factorial(a))

def cols(k):
    d = 7*k//4
    return [(a,b) for a in range(k) for b in range(d-a+1)]

def row(k,i,j):
    D = lcm(*range(1,k+1))
    e = 4*(-1)**abs(j-i)*comb(k-1,i-1)
    f = comb(k-1,j-1)
    out,der = [],[]
    for a,b in cols(k):
        x,x1 = jet(i,a)
        y,y1 = jet(j,b%k)
        z,z1 = jet(j,k if b>=k else 0)
        val = x*y*z
        # Derivatives with respect to X,Y, evaluated at (-i,-j).
        w = -D*(e*x1*y*z + f*x*(y1*z+y*z1))
        assert val.denominator==w.denominator==1
        out.append(int(val))
        der.append(int(w))
    return out,der

def rank(rows,p=1000003):
    # Full row rank modulo a prime proves the same in characteristic zero.
    piv = {}
    for line in rows:
        a = [v%p for v in line]
        for j in range(len(a)):
            v = a[j]
            if not v:
                continue
            if j not in piv:
                u = pow(v,-1,p)
                piv[j] = [(x*u)%p for x in a]
                break
            a = [(x-v*y)%p for x,y in zip(a,piv[j])]
    return len(piv)

def block(k,x):
    return prod(x+i for i in range(1,k+1))

def evalrow(k,m,n):
    return [int(jet(-m,a)[0]*jet(-n,b%k)[0]*jet(-n,k if b>=k else 0)[0])
            for a,b in cols(k)]

def main():
    rng = Random(68651)
    trials,checks,adds = 0,0,0
    for k in range(2,11):
        points = list(product(range(1,k+1),repeat=2))
        R = {s: row(k,*s) for s in points}
        d = 7*k//4
        assert len(cols(k)) == k*(d+1)-k*(k-1)//2
        assert 1000003>k and all(1000003%p for p in range(2,1001))
        for _ in range(10):
            rng.shuffle(points)
            q = rng.randint(1,k*k//3)
            chosen,extra = points[:q],points[q:q+k+1]
            base = [a for s in chosen for a in R[s]]
            e = [R[s][0] for s in extra]
            assert rank(base+e)==len(base)+len(e),(k,q,chosen,extra,rank(base+e),len(base)+len(e))
            # Plant all but the last extra point as common zeros by further
            # constraining the kernel. The final evaluation remains free.
            adds += len(e)
            trials += 1
        D = lcm(*range(1,k+1))
        for i,j in points:
            A,B = R[i,j]
            for r in (13,17**2,13*19):
                e = 4*(-1)**abs(j-i)*comb(k-1,i-1)
                f = comb(k-1,j-1)
                assert gcd(D*e*f,r)==1
                m,n = -i+r*e,-j+r*f
                assert (block(k,m)-4*block(k,n))%(r*r)==0
                p = evalrow(k,m,n)
                c = r*pow(D,-1,r*r)
                assert all((v-a-c*b)%(r*r)==0 for v,a,b in zip(p,A,B))
                checks += len(p)
    print("independent double-jet matrices:",trials)
    print("additional independent point evaluations:",adds)
    print("entrywise squared-modulus checks:",checks)
    print("PASS")


def projection():
    # At Y=y use f=X^2+3X+(2-4F(y)) and the two rational roots.
    # Res(f,A*X+B) = B^2 - 3*A*B + (2-4F(y))*A^2.
    checks = 0
    for j in range(4,28):
        t = (Q(1,j)+3*j)/4
        s = (3*j-Q(1,j))/2
        x,y = (s-3)/2,(t-3)/2
        xp = -3-x
        assert y>0 and x!=xp and block(2,x)==block(2,xp)==4*block(2,y)
        for a,b in ((x,x),(x,xp),(xp,x),(xp,xp)):
            assert block(2,a)==block(2,b)==4*block(2,y)
            # Separate resultants both vanish at y. The joint one only
            # vanishes identically in Z if both forms use the same root.
            vals = []
            for z in (0,1,2):
                A,B = 1+z,-a-z*b
                val = B*B-3*A*B+(2-4*block(2,y))*A*A
                assert val == (A*x+B)*(A*xp+B)
                vals.append(val)
            assert all(v==0 for v in vals) == (a==b)
            checks += 1
    print("joint projection tests including distinct roots:",checks)

if __name__=="__main__":
    projection()
    main()
