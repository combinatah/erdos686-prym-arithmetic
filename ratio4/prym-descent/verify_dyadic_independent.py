"""Exact independent dyadic certificate, no number-field maximality black box."""
import sympy as s
from itertools import product
x=s.symbols("x")
f=s.Poly(x**6+64*x**5-16200*x**3+419904*x+8503056,x)
Q=s.Rational
B=s.Matrix([[1,0,0,Q(1,2),Q(1,2),Q(3,5)],
[0,1,Q(5,9),Q(4,9),Q(83,108),Q(20,81)],
[0,0,Q(1,18),Q(7,162),Q(4,81),Q(103,5832)],
[0,0,0,Q(1,648),Q(5,17496),Q(37,26244)],
[0,0,0,0,Q(1,34992),Q(5,472392)],
[0,0,0,0,0,Q(1,9447840)]])
assert s.Poly(f.as_expr(),x,modulus=7).is_irreducible
assert s.discriminant(f.as_expr(),x)*B.det()**2==38808800000
I=B.inv();one=s.eye(6)[:,0];alpha=s.eye(6)[:,1]/9
powers=[s.Matrix([s.Poly(s.rem(x**i,f.as_expr(),x),x).nth(j) for j in range(6)]) for i in range(11)]
def mul(a,b):
    return sum((a[i]*b[j]*powers[i+j] for i in range(6) for j in range(6) if a[i] and b[j]),s.zeros(6,1))
T=[]
for i in range(6):
    row=[]
    for j in range(6):
        c=I*mul(B[:,i],B[:,j]); assert all(v.q==1 for v in c)
        row.append(tuple(map(int,c)))
    T.append(row)
for z in product(range(2),repeat=6):
    if not any(z):continue
    mat=s.Matrix(6,6,lambda i,j:sum(z[l]*T[l][j][i] for l in range(6)))/2
    assert any(c.q%2==0 for c in mat.charpoly().all_coeffs())
base=4*one-alpha
inv=s.Matrix.hstack(*(mul(base,s.eye(6)[:,i]) for i in range(6))).inv()*one
def res(a):
    c=I*a;assert all(q.q%2 for q in c)
    return tuple(int(q.p*pow(int(q.q),-1,8)%8) for q in c)
u=res(mul(-2*one-alpha,inv));v=res(mul(-alpha,inv))
assert u==(1,1,7,0,0,4) and v==(1,6,2,0,0,0)
def mm(a,b):
    return tuple(sum(a[i]*b[j]*T[i][j][l] for i in range(6) for j in range(6))%8 for l in range(6))
w=mm(u,v);assert w==(1,5,1,0,0,4)
squares={mm(z,z) for z in product(range(4),repeat=6)}
assert len(squares)==1408
for z in (u,v,w):
    for a in (1,-1,2,-2,5,-5,10,-10):
        assert tuple(a*y%8 for y in z) not in squares
# Two additional exact norm-squareclass witnesses supported on 2 and 3.
def norm(z):
    return s.Matrix(6,6,lambda i,j:sum(z[l]*T[l][j][i] for l in range(6))).det()
assert norm((2,0,-11,21,3,-24))==-72
assert norm((-6,-1,18,-34,-5,39))==-27
print("Dyadic certificate passed: 36 basis products, 63 maximality checks, 4096 squares (1408 distinct), 24 scalar tests, two norms.")
