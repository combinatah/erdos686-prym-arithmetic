"""Proof certificate for the two-solution exclusion at length seven.
Python 3.10+ standard library only. No floating point or randomness.
The contact conditions use all seven roots of X**7=4 at a split prime.
The last e+1 rows test surjectivity at the rational grid point (1,2).
"""
from math import comb, isqrt
from fractions import Fraction as Q
import sys

# Centi-units of w at the two ends, degree in (x,y), and u_j=r_j/2.
tests = [
(177,200,13,(11,7,4,0)),
(200,245,13,(12,7,3,0)),
(245,275,12,(10,5,0)),
(275,330,14,(12,6,0)),
(330,400,16,(14,7,0)),
(400,480,16,(15,6,0)),
(480,550,12,(10,0)),
(550,660,14,(12,0)),
(660,800,16,(14,0)),
(800,930,18,(16,0)),
(930,1170,22,(20,0)),
(1170,1540,28,(26,0)),
(1540,2110,38,(36,0)),
(2110,2800,50,(48,0)),
(2800,4000,66,(64,0)),
]
def require(t,detail):
    if not t: raise ArithmeticError(detail)

def truncated(a,b,p):
    return [sum(a[j]*b[i-j] for j in range(i+1))%p for i in range(len(a))]

def powers(alpha,p,h):
    # t = z^2. Recursively solve for H(t) reducing the t^h term
    # against the constant term of dG/dH. Then verify all coefficients.
    row=[alpha]+[0]*(h-1)
    def equation():
        seq=[[1]+[0]*(h-1),row[:]]
        for i in range(2,8):
            seq.append(truncated(seq[-1],row,p))
        val=[0]*h
        for j,c in enumerate([1,-14,49,-36]):
            for i in range(h-j):
                val[i+j]+=c*(seq[7-2*j][i]-4*(i==0))
        return seq,[z%p for z in val]
    inv=pow(7*alpha**6,-1,p)
    for i in range(1,h):
        row[i]=-inv*equation()[1][i]%p
    seq,val=equation()
    require(not any(val),'series equation')
    return seq

def matrix(d,U,p,series):
    e=len(U)-1
    basis=[(a,b,j) for a in range(7) for b in range(d-a,-1,-2) for j in range(e+1)]
    A=[]
    for r,u in enumerate(U):
        for h in range(u):
            for alpha,seq in series.items():
                row=[]
                for a,b,j in basis:
                    i=h-(d-a-b)//2
                    c=0 if i<0 or r>j else seq[a][i]*comb(j,r)*pow(alpha,2*(j-r),p)
                    row.append(c%p)
                A.append(row)
    for r in range(e+1):
        A.append([pow(2,b,p) if j==r else 0 for a,b,j in basis])
    require(len(A)==7*sum(U)+e+1 and len(basis)<=500 and len(A)<=len(basis),'dimensions')
    return A

def rank(A,p):
    pivots={}
    for row in A:
        while True:
            i=next((i for i,x in enumerate(row) if x),None)
            if i is None: break
            b=row[i]
            if i not in pivots:
                m=pow(b,-1,p)
                pivots[i]=[m*x%p for x in row]
                break
            row=[(x-b*y)%p for x,y in zip(row,pivots[i])]
    return len(pivots)

def main(p):
    require(p>7 and all(p%i for i in range(2,isqrt(p)+1)),'prime')
    roots=[a for a in range(p) if pow(a,7,p)==4]
    require(len(roots)==7,'choose a split prime')
    print('prime',p,'roots',*roots)
    series={a:powers(a,p,max(max(t[3]) for t in tests)) for a in roots}
    h=Q(36,25)
    prev=177
    print('w_left*100 w_right*100 d e rows cols rank margin')
    for a,b,d,U in tests:
        require(a==prev and a<b and d<=66 and max(U)<=64 and len(U)<=4,'coverage')
        e=len(U)-1
        margin=min(2*u-d+(4*j-e*h)*Q(w,100) for w in (a,b) for j,u in enumerate(U))
        require(margin>=Q(1,20),('slack',a,margin))
        A=matrix(d,U,p,series)
        r=rank(A,p)
        print(a,b,d,e,len(A),len(A[0]),r,margin,flush=True)
        require(r==len(A),('rank',a))
        prev=b
    require(prev==4000,'end of coverage')
    print('PASS')
if __name__=='__main__':
    main(int(sys.argv[1]) if len(sys.argv)>1 else 631)
