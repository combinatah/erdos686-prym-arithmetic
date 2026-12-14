"""Exact symbolic limiting jets and finite grid jets, not a solution search."""
from fractions import Fraction as Q
from math import factorial,prod
from itertools import permutations
import sympy as sp
A,C=sp.symbols('a c'); N=7
def mul(x,y,N=N):
    return [sum(x[j]*y[i-j] for j in range(i+1)) for i in range(N)]
def compose(g,u,N=N):
    p=[1]+[0]*(N-1);out=[0]*N
    for z in g:
        out=[x+z*y for x,y in zip(out,p)];p=mul(p,u,N)
    return out
def branch(g,c,symbolic=False):
    u=[0]*N
    for j in range(1,N):
        u[j]=c*g[j]-compose(g,u)[j]
        if symbolic:u[j]=sp.expand(u[j])
    assert all((sp.expand(x-c*y)==0 if symbolic else x==c*y) for x,y in zip(compose(g,u),g))
    return u
def det3(u,rows):
    cols=[u,mul(u,u),[0]+u[:-1]]
    a=[[cols[j][i] for j in range(3)] for i in rows]
    return sum((-1)**sum(p[i]>p[j] for i in range(3) for j in range(i+1,3))*prod(a[i][p[i]] for i in range(3)) for p in permutations(range(3)))
g=[0]+[sum(A**(j-1-2*l)*(-C)**l/sp.Integer(factorial(j-1-2*l)*factorial(2*l+1)) for l in range((j-1)//2+1)) for j in range(1,N)]
u=branch(g,4,True)
p=4*(3657150*A**10+1742067*A**8*C+941580*A**6*C**2+514902*A**4*C**3+1069470*A**2*C**4+89375*C**5)/5
assert sp.expand(det3(u,(4,5,6))-p)==0
u=branch(g,-4,True)
p1=125*A**6+57*A**2*C**2-10*C**3
p2=40750*A**8+3375*A**6*C+17959*A**4*C**2-2823*A**2*C**3-45*C**4
assert sp.expand(det3(u,(3,4,5))-4000*A*p1)==0
assert sp.expand(det3(u,(3,4,6))-2000*p2/9)==0
x=sp.symbols('x'); p1=p1.subs(C,1).subs(A**2,x);p2=p2.subs(C,1).subs(A**2,x)
assert sp.gcd(p1,p2)==1
assert sp.resultant(p1,p2,x)==5279586560000000
print('Quadratic limiting jet minors verified; resultant',sp.resultant(p1,p2,x))
count=0
for k in range(5,31):
    for i in range(1,k+1):
        g=[Q(1)]+[Q(0)]*(N-1)
        for j in range(1,k+1):
            if j==i:continue
            g=mul(g,[Q(1),Q(1,j-i)]+[Q(0)]*(N-2))
        g=[Q(0)]+g[:-1]
        for c in (4,-4):
            u=branch(g,c); count+=1
            assert any(det3(u,rows) for rows in ((3,4,5),(3,4,6),(3,5,6),(4,5,6)))
assert count==910
print('Exact finite grid jets with full quadratic rank:',count)
# Reflection and gcd-transfer identities, at ordinary integer inputs.
from math import gcd
count=0
for k in range(2,31):
    for n in (1,3,7,20,100):
        F=lambda z:prod(z+i for i in range(1,k+1))
        assert F(-n-k-1)==(-1)**k*F(n)
        m=n+k+11;s=m+n+k+1;d=m-n
        for j in range(1,k+1):
            assert gcd(m+j,n+j)==gcd(d,n+j)
            assert gcd(m+k+1-j,n+j)==gcd(s,n+j)
            count+=1
print('Reflection and gcd transfer checks:',count)
print('All Part XXVIII finite constituent checks passed.')
