"""Verify an integral inverse to the four duplication polynomials on the quartic.
Only arithmetic in Z is used. See the note for the geometric inputs.
"""
import json
from math import prod
from pathlib import Path

if not __debug__:
    raise RuntimeError("Run without -O")

data = json.loads(Path('quartics.json').read_text())
F, W = data['forms'], data['weights']
d = 148329543499776000000
u = (1, 2, 2, 256)
E = [(i,j,k,4-i-j-k) for i in range(5) for j in range(5-i)
     for k in range(5-i-j)]
assert len(E)==35 and len(F)==5 and len(W)==175
assert all(len(r)==35 for r in F) and all(len(r)==4 for r in W)
assert all(type(a) is int for r in F+W for a in r) and any(F[0])

def monomial(e):
    return prod(a**b for a,b in zip(u,e))

for i in range(4):
    coeff = {}
    bound = 0
    for r,form in enumerate(F):
        for j,e in enumerate(E):
            c = W[35*r+j][i]
            if r:
                bound += abs(c)*monomial(e)*u[r-1]
            for f,v in zip(E, form):
                key = tuple(a+b for a,b in zip(e,f))
                coeff[key] = coeff.get(key,0)+c*v
    target = tuple(8*int(k==i) for k in range(4))
    assert len(coeff)==165
    assert {e:c for e,c in coeff.items() if c}=={target:d}
    assert bound**2 < 2**103*u[i]**16
    print('Identity', i+1, 'weighted sum', bound, 'divisor', u[i]**8)
assert 103*2 + 9*3 < 39*6  # 103/6 + 9/4 < 39/2
assert 2**39 < 742000**2
m = [2*742000*v+1 for v in u]
assert 8*prod(m[1:]) < 2**75
print('Index bounded by', 8*prod(m[1:]), '< 2^75')
assert 3*6138+22 < 2**16
I,A = 2**75,2**88
L = 5*A+I
K = 2*L+96*I//32**2
assert K < 2**92 and L+2*K < 2**93
assert 2**92+12*I < 2**93 and 8*2**186 < 2**190
print('Coefficient, period and rounding bounds verified')
