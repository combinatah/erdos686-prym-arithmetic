"""Exact center-column contact certificate; no search for solutions."""
from fractions import Fraction
from functools import reduce
from math import gcd
from pathlib import Path
import sys
import sympy as sp

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "part10"))
from check_contact import mul, coeffs

D, a = 15, 69
mon = [(s,t) for s in range(5) for t in range(D+1-s)]
assert len(mon) == a+1

def certificate(i, j):
    c,b = coeffs(i),coeffs(j)
    A = c[1]
    U = [0]*a
    for n in range(1,a):
        power = U
        val = 0
        for s in range(2,6):
            power = mul(power,U,n+1)
            val += c[s]*A**(s-2)*power[n]
        U[n] = (4*b[n]*A**(2*n-2) if n<=5 else 0)-val
    residual = U[:]
    power = U[:]
    for s in range(2,6):
        power = mul(power,U,a)
        residual = [z+c[s]*A**(s-2)*w for z,w in zip(residual,power)]
    for s in range(1,6):
        residual[s] -= 4*b[s]*A**(2*s-2)
    assert not any(residual)
    up = [[1]+[0]*(a-1)]
    for s in range(1,5):
        up.append(mul(up[-1],[A*z for z in U],a))
    cols = [[0]*t+[x*A**(2*t) for x in up[s][:a-t]] for s,t in mon]
    M = sp.Matrix(a,len(mon),lambda r,c:cols[c][r])
    ns = M.nullspace()
    v = ns[0]
    v = [int(x*sp.ilcm(*[q.q for q in v])) for x in v]
    gg = reduce(gcd,v)
    v = [x//gg for x in v]
    assert M*sp.Matrix(v)==sp.zeros(a,1)
    H = sum(map(abs,v))
    assert H>0
    return A,H,list(zip(mon,v))

def check():
    Q = 10**100
    l = int(sp.integer_nthroot(4*Q**5,5)[0])
    assert l**5 < 4*Q**5 < (l+1)**5
    t = Fraction(l,Q)
    for i,expected_A,cmax in [(1,24,1211),(2,-6,1516)]:
        A,H,terms = certificate(i,3)
        assert A==expected_A
        e = max(s+t for (s,t),c in terms if c)
        W = sum(c*Fraction(l,Q)**s for (s,t),c in terms if s+t==e)
        Htop = sum(abs(c) for (s,t),c in terms if s+t==e)
        lo = abs(W)-Fraction(32*Htop,Q)
        assert lo>0 and 336*H<10**10*lo
        assert 16*abs(A)**(2*a)*H<10**cmax
        print(f"cell ({i},3): exact contact, separation, and bound passed",flush=True)
    assert 2**69*10**(5454+181*69)<10**18000
    print("center bound arithmetic passed")

if __name__=="__main__":
    check()
