"""Exact finite arithmetic checks for Part XXXV; no search for solutions."""
from math import isqrt, factorial, prod
from fractions import Fraction as Q
# Degree-weighted factor removal, and integer contact budgets.
count=0
for t in range(2,101):
    D=16*t
    J=40*D*(D.bit_length()+1)+1
    D1=8*(J+4*t);a1=D1**2//4
    assert a1-D1*J>=4*t*D1
    assert 4*a1<=(D1+1)*(D1+2)
    for d in range(1,D+1):
        e=D1//d
        assert e*d*d*(d.bit_length()+1)<=D1*D*(D.bit_length()+1)
        count+=1
print("Degree-weighted factor-removal budgets",count)
# Outer cut shift identity and factorial lower product bound at rational points.
count=0
for k in range(10,151,4):
    assert (k-3)*(k-2)>=24
    F=lambda z:prod(z-(2*j-k-1) for j in range(1,k+1))
    for s in (Q(1,4),Q(1,2),Q(3,4)):
        v=k-2+s;z=2*v-k+1
        assert prod(abs(v-j) for j in range(k))>=Q(factorial(k-2),16)
        y=z-4
        assert abs(F(z)/F(y))==Q((y+k+1)*(y+k+3),(k-1-y)*(k-3-y))
        assert abs(F(z)/F(y))>=Q((k-3)*(k-2),6)
        count+=1
print("Runge outer-cut constituent checks",count)
print("All Part XXXV finite constituent checks passed.")
