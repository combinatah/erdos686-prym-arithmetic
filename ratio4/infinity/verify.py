"""Independent exact torsion certificate for the genus-two quotient over
the splitting field of T^5-4. Does not search for integral solutions."""
from collections import Counter
from math import gcd
from sympy import Poly, symbols, resultant
T = symbols('T')
coef = [9,64,0,-200,0,64,144]
expected = {
    7: (4,16,44,[1,8,29,56,49],5888025),
    11: (5,17,127,[1,5,15,55,121],25792976752),
    13: (4,22,182,[1,8,38,104,169],818380800)
}
for p, (f,C1,C2,L,N) in expected.items():
    F = Poly.from_list(coef,gens=T,modulus=p)
    assert F.degree() == 6 and F.gcd(F.diff()).degree() == 0
    ns = next(a for a in range(1,p) if pow(a,(p-1)//2,p)==p-1)
    counts = []
    for r in (1,2):
        A = [(a,b) for a in range(p) for b in (range(p) if r==2 else [0])]
        def mul(x,y):
            return ((x[0]*y[0]+ns*x[1]*y[1])%p,
                    (x[0]*y[1]+x[1]*y[0])%p)
        sq = Counter(mul(a,a) for a in A)
        def ev(a):
            v = (0,0)
            for c in coef:
                v = mul(v,a)
                v = ((v[0]+c)%p,v[1])
            return v
        counts.append(2+sum(sq[ev(a)] for a in A))
    assert counts == [C1,C2]
    t1,t2 = p+1-C1,p*p+1-C2
    assert L == [1,-t1,(t1*t1-t2)//2,-p*t1,p*p]
    if p%5 != 1:
        assert pow(p,4,5)==1 and pow(p,2,5)!=1 and gcd(p-1,5)==1
    else:
        assert pow(4,(p-1)//5,p)!=1
        assert (p**f-1)%5==0 and pow(4,(p**f-1)//5,p)==1
        assert all(pow(4,(p**e-1)//5,p)!=1 for e in range(1,f))
    Z = sum(c*T**(4-i) for i,c in enumerate(L))
    assert abs(int(resultant(Z,T**f-1,T))) == N
    print(p,f,counts,L,N)
assert gcd(expected[7][-1],expected[11][-1])==1
assert expected[11][-1]%7!=0 and expected[13][-1]%11!=0
print("All prime-to-characteristic torsion exclusions passed.")
