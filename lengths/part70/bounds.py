"""Check the scalar inequalities in the proof, using rational arithmetic.
Python 3.10+ standard library only. The large-cutoff check is separate.
"""
from fractions import Fraction as Q
from math import comb, factorial
from rankcheck import tests,require
L=2**24
# Smoothness discriminant from values of squared critical points.
# Standard Sylvester determinant for two polynomials (leading first).
def resultant(a,b):
    m,n=len(a)-1,len(b)-1
    A=[[0]*i+a+[0]*(n-1-i) for i in range(n)] + [[0]*i+b+[0]*(m-1-i) for i in range(m)]
    for j in range(m+n-1):
        if not A[j][j]:
            t=next(i for i in range(j+1,m+n) if A[i][j])
            A[j],A[t]=A[t],[-x for x in A[j]]
        for i in range(j+1,m+n):
            u=Q(A[i][j],A[j][j])
            for h in range(j,m+n):
                A[i][h]-=A[j][h]*u
    r=Q(1)
    for i,row in enumerate(A): r*=row[i]
    return r
def mul(a,b):
    out=[0]*(len(a)+len(b)-1)
    for i,x in enumerate(a):
        for j,y in enumerate(b):
            out[i+j]+=x*y
    return out
A=[7,-70,147,-36]
B=mul([1,-14,49,-36],[1,-14,49,-36])+[0]
R=[823543,-8131898880,5276639821824,-619173642240000]
for u in range(4):
    v=resultant(A,[ -x for x in B[:-1]]+[u])
    require(v==sum(c*u**(3-i) for i,c in enumerate(R)),'critical polynomial')
require(abs(resultant(R,[v*16**(3-j) for j,v in enumerate(R)]))==2**72*3**33*5**7*7**24*2869913239,'smoothness')
require(mul(mul(mul([1,4],[1,0,0]),[1,6,9]),[1,-10,25])==[1,0,-42,-44,465,900,0,0],'shift')
require(4*16**7<21**7 and (Q(7,4)-Q(9,8)**7+1)>Q(46,100),'analytic bounds')
require(sum(c*(Q(3,2)**(7-2*i)+4)/16**(2*i) for i,c in enumerate([0,14,49,36]))<4*Q(46,100),'Rouche')
for i in range(7):
    for j in range(7):
        a=Q(60*comb(6,i),comb(6,j))
        require(a.denominator==1 and a<=1200,'integral parameter')
U,T=Q(1,2**10),Q(1,2**22)
require(U*(1-60*U)**6 > 1200*T*(1+900*T)**6,'grid series')
require(3+60*U<8 and 3+900*T<8 and 900==2**2*3**2*5**2,'grid scale')
d,s,M=719,500,2100000
V=7*d-14
require(3*V<2**16 and 10*s*(3*d+16+11*(s-1))<(V-10*s)*M,'grid dimension')
require(7*(M+14)+21<L and M+14+6+100*s<L,'grid height')
require(Q(4)-Q(36,25)*Q(277,100)>Q(10,L),'gap')
# Small determinants
require(500*(1100+9)<560000 and 21+7*1200000<L,'small resultant')
for a,b,d,U in tests:
    e=len(U)-1
    n=7*sum(U)+e+1
    row_log=8*2*max(U)+20
    B=n*(row_log+9)
    require(n<=500 and row_log<=1100 and B<560000,'minor bound')
    require(2*e*(B+10)+10+9*2*e*d<1200000,'resultant nonzero')
    require(560000+3000<Q(L,20),'integer rounds to zero')
# Pair counts.
for d in range(80,6001):
    s=d//4
    r=2*d-s
    N=14*d-28
    J=150*d+50000
    require((7*s-93)*J>2*7*r*(4*(r-1)+20+(3*N).bit_length()),'middle height')
    require(7*(2*(J+N.bit_length())+1+18*d)+21<L,'middle nonzero')
    require(J+N.bit_length()+10*d+30<Q(3*d,100)*L,'middle error')
    require(r-d-Q(36,25)*d/2>=Q(3*d,100) and Q(64,25)*(d-1)/2-d>=Q(3*d,100),'middle exponents')
for d in range(6000,10000):
    s=d//350
    require((7*s-93)*500>=2*d,'large slack')
require(Q(7,700)-Q(50,10000)>Q(2,1000),'large slack beyond 10000')
require(125000*Q(2,1000)>14*17,'large pair height')
require(11*Q(7,350)+Q(125100,L)<Q(1,4),'large derivative cost')
require(Q(64,25)*Q(5999,12000)-1>Q(1,4) and 1-Q(1,350)-Q(36,50)>Q(1,4),'large slope margins')
print('PASS: smoothness, shifted powers, local series, denominator, margins and heights.')
