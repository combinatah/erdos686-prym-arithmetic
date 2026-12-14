"""Exact local arithmetic for the Prym rank lower bound. Standard library only.
Analytic justification and precision proof are in Prym-Rank-Lower.tex.
"""
from math import comb, prod
from itertools import permutations
p=7
P=lambda x:x**5-5*x**3+4*x
P1=lambda x:5*x**4-15*x*x+4
P2=lambda x:20*x**3-30*x
lines=[(1,1,[(-1,-2,1),(0,-1,2),(1,0,1),(2,1,1)]),
       (3,1,[(2,-2,1),(-2,-1,1),(1,0,1),(0,2,2)]),
       (3,2,[(-1,-1,1),(2,0,2),(-2,1,1),(1,2,1)]),
       (4,1,[(0,-2,1),(1,0,1),(-2,1,1),(2,2,2)])]
expected=[[1,0,0,1,0,6],[5,6,3,5,4,2],[5,4,0,1,2,2],[6,3,0,5,3,1]]
def inv(x): return pow(x%p,-1,p)
def coeff(a,b,y,j):
    return sum(k*comb(n,j)*(a**j*(a*y+b)**(n-j)-4*y**(n-j))
               for n,k in [(1,4),(3,-5),(5,1)] if n>=j)
def local(a,b,x,y,e):
    assert P(x)==P(y)==0 and (x-a*y-b)%p==0
    c=[coeff(a,b,y,j) for j in range(6)]
    assert e in (1,2) and all(z%p==0 for z in c[:e]) and c[e]%p!=0
    d=inv(P1(x)); xp=4*P1(y)*d%p
    H=[1,x*x,x*y,y*y,x,y]
    Hp=[0,2*x*xp,y*xp+x,2*y,xp,1]
    A=[h*d%p for h in H]
    B=[(hp*d-h*P2(x)*xp*d*d)%p for h,hp in zip(H,Hp)]
    b0=(c[0]//p)*inv(c[e])%p
    if e==1:return [h*b0%p for h in A]
    b1=(c[1]//p-c[3]*b0)*inv(c[2])%p
    return [(h*b1+k*b0)%p for h,k in zip(A,B)]
def determinant(M):
    return sum((-1)**sum(t[i]>t[j] for i in range(len(t)) for j in range(i+1,len(t))) *
               prod(M[i][t[i]] for i in range(len(t))) for t in permutations(range(len(M))))
def verify():
    def mul(a,b):
        c=[0]*(len(a)+len(b)-1)
        for i,x in enumerate(a):
            for j,y in enumerate(b):c[i+j]=(c[i+j]+x*y)%p
        return c
    pol=[0,4,0,-5,0,1]; pol2=mul(pol,pol); pol4=mul(pol2,pol2)
    R=[3*c%p for c in pol4]
    for i,c in enumerate(pol2):R[i]=(R[i]+2*c)%p
    R[0]=(R[0]+1)%p
    divisor=[4,0,-15,0,5]
    for i in range(len(R)-1,3,-1):
        q=R[i]*inv(5)%p
        for j,c in enumerate(divisor):R[i-4+j]=(R[i-4+j]-q*c)%p
    assert not any(R)
    assert [((3*4**4-6)%7),((2*4**2-4)%7), (1-2)%7]==[6,0,6]
    assert p not in (2,5)
    M=[]
    for a,b,pts in lines:
        assert (a**5-4)%p!=0 and len({y%p for x,y,e in pts})==len(pts)
        assert sum(e for x,y,e in pts)==5
        rows=[local(a,b,x,y,e) for x,y,e in pts]
        v=[sum(row[j] for row in rows)%p for j in range(6)]
        print((a,b),rows,v)
        M.append(v)
    assert M==expected
    d=determinant([row[:4] for row in M]);dplus=determinant([row[4:] for row in M[:2]])
    print('determinants:',d,dplus,'mod 7:',d%p,dplus%p)
    assert d==dplus==-24
    print('All exact finite Prym-log certificate checks passed.')
if __name__=='__main__':verify()
