"""Exact Part XXX constituents, not a solution search or analytic rank proof."""
from fractions import Fraction as Q
from math import comb, factorial, prod
import sympy as s
N=6
H,C,A,B,t=s.symbols('H C A B t')
def mul(x,y):
    return [s.expand(sum(x[j]*y[i-j] for j in range(i+1))) for i in range(N)]
def comp(g,u):
    p=[1]+[0]*(N-1);out=[0]*N
    for z in g:
        out=[s.expand(x+z*y) for x,y in zip(out,p)];p=mul(p,u)
    return out
def inv(a):
    assert a[0]==1
    w=[s.Integer(1)]+[s.Integer(0)]*(N-1)
    for n in range(1,N):w[n]=s.expand(-sum(a[j]*w[n-j] for j in range(1,n+1)))
    return w
g=[0]+[sum(H**(j-1-2*l)*(-C)**l/s.Integer(factorial(j-1-2*l)*factorial(2*l+1)) for l in range((j-1)//2+1)) for j in range(1,N)]
gp=[(i+1)*g[i+1] if i+1<N else 0 for i in range(N)]
w=mul(mul(g,[A,B]+[0]*(N-2)),inv(gp))
v=[0,1]+[0]*(N-2)
U=[x+t*y for x,y in zip(v,w)]
assert w[0]==0 and w[1]==A and w[2]==B-A*H
R=comp(g,U)
assert all(s.expand(R[i]).coeff(t,0)==g[i] and s.expand(R[i]).coeff(t,1)==mul(g,[A,B]+[0]*(N-2))[i] for i in range(N))
print('Symbolic first-order inverse verified')
count=0
for k in range(5,61):
    for i in range(1,k):
        for nu in range(1,7):
            P=lambda j:sum((Q(1,l-j)**nu for l in range(1,k+1) if l!=j),Q(0))
            assert P(i+1)-P(i)==Q(1,-i)**nu-Q(1,k-i)**nu
            count+=1
    for r in range((k-1)//2):
        H0=sum((Q(1,j) for j in range(r+1,k-r)),Q(0))
        H1=sum((Q(1,j) for j in range(r+2,k-r-1)),Q(0))
        assert H1==H0-Q(1,r+1)-Q(1,k-1-r)
        assert Q(comb(k-1,r+1),comb(k-1,r))*(1+H1)/(1+H0)==Q(k-1-r,r+1)*(1-(Q(1,r+1)+Q(1,k-1-r))/(1+H0))
        count+=1
assert count==11452
print('Exact adjacent reciprocal-sum and edge-ratio identities:',count)
print('All Part XXX finite constituent checks passed.')
