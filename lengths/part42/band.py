"""Second check below 2^8600. No use of screen.cpp's residue tables."""
from pathlib import Path
from fractions import Fraction as F
import subprocess
import sys
from math import prod
from verify import lam_interval

def check(k,path):
    S=2**32
    limit=2**8600
    lo,hi=lam_interval(k//2,17330)
    assert 0<(hi-lo)*2**17300<1
    c=F(k*k-1,6)
    low=c*(lo-1/lo)
    high=c*(hi-1/hi)
    B=int(low)
    assert int(high)==B and B<k
    a,b=hi.numerator,hi.denominator
    x,y=a,b
    # Store consecutive columns in the order predecessor,current.
    m,n,r,t=0,1,1,0
    rows=[]
    data=[]
    extras=[]
    while y:
        h,rem=divmod(x,y)
        x,y=y,rem
        m,n,r,t=r,t,m+h*r,n+h*t
        if t>=limit: break
        assert y>0
        d=r*n-t*m
        assert abs(d)==1
        rows.append((m,n,r,t))
        data.append("%d %d %d"%(d, S*t*(a*t-b*r)//b,S*n//t))
        # For j=0,1 use 1 <= Y/q < q'/q <= a_next+1.
        nxt=x//y
        assert nxt<10**6
        for i in range(0,nxt+3):
            for s in (0,d):
                extras.append((len(rows)-1,i,s))
    assert t>=limit
    lines=subprocess.run([str(Path(path).resolve())],
        input="%d %d %d\n"%(k,B,len(rows))+"\n".join(data)+"\n",
        text=True,stdout=subprocess.PIPE,check=True).stdout.splitlines()
    tag,ct,kept=lines.pop().split()
    assert tag=="total" and int(kept)==len(lines)
    assert int(ct)==len(rows)*sum(k//(j-1)+3 for j in range(2,k+1))
    exact=products=0
    # Coarse integer band first. Then use a narrower rigorous rational band.
    left=low*(1-F(3,k*k))
    right=high*(1+F(2,k*k))+F(1,2**100)
    floorL=int(left*b)
    ceilR=int(right*b)+1
    mod=(1<<61)-1
    for l,i,s in extras+[tuple(map(int,line.split())) for line in lines]:
        m,n,r,t=rows[l]
        Y=i*t+s*n
        if Y<=k*k or Y>=limit or Y%2==0 or t>Y: continue
        X=i*r+s*m
        if X%2==0 or X<Y+2*k: continue
        if not floorL <= Y*(a*Y-b*X) <= ceilR: continue
        exact+=1
        f,g=1,1
        for j in range(1-k,k,2):
            f=f*((X+j)%mod)%mod
            g=g*((Y+j)%mod)%mod
        if (f-4*g)%mod: continue
        products+=1
        assert prod(range(X-k+1,X+k,2))!=4*prod(range(Y-k+1,Y+k,2))
    print("Independent k=%d rows=%d main=%s near=%s extras=%d narrow=%d full=%d"%
          (k,len(rows),ct,kept,len(extras),exact,products),flush=True)

if __name__=="__main__":
    for k in (4098,4100):
        check(k,sys.argv[1])
