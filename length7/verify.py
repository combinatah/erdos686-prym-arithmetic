"""Exact length-seven geometry certificate and prime-field counts.
Run with Python 3 and SymPy. No numerical approximations.
"""
import sympy as s

T, U = s.symbols("T U")
F = (T-1)*(T-4)*(T-9)
R = s.resultant(F+2*T*s.diff(F,T), T*F**2-U, T)
assert R == 823543*U**3-8131898880*U**2+5276639821824*U-619173642240000
D = s.resultant(R, R.subs(U,16*U), U)
assert D == 2**72*3**33*5**7*7**24*2869913239
assert s.isprime(2869913239)
print("Critical-value resultant:", D)

expected = [
    (11,2,52,10,31,-21), (13,2,52,14,33,-19),
    (17,3,54,10,32,-22), (19,2,56,20,38,-18),
    (23,5,58,18,38,-20), (29,2,67,33,50,-17),
    (31,3,78,50,64,-14), (37,2,74,36,55,-19),
    (41,3,74,30,52,-22), (43,2,73,39,56,-17),
]

def count(p, d):
    vals = [a*(d*a*a-1)*(d*a*a-4)*(d*a*a-9)%p for a in range(p)]
    freq = [0]*p
    for v in vals:
        freq[v] += 1
    affine = sum(freq[v]*freq[4*v%p] for v in range(p))
    assert affine == sum(a == 4*b%p for a in vals for b in vals)
    return affine + sum(pow(a,7,p)==4 for a in range(p))

for row in expected:
    p,d,*_ = row
    assert s.isprime(p) and D%p != 0
    assert pow(d,(p-1)//2,p) == p-1
    X,tw = count(p,1),count(p,d)
    assert (X+tw)%2 == 0
    C = (X+tw)//2
    assert (p,d,X,tw,C,C-X) == row
    print(*row)
