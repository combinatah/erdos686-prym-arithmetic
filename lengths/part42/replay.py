"""Lower range plus high line test. See Four-Point-Gap.tex.
Compile screen.cpp first. No non-standard Python modules.
"""
from math import isqrt, prod
from pathlib import Path
import subprocess
import sys
from verify import cert, self_test, lam_interval

def low(k,T,program):
    limit=16*k*T
    b=limit.bit_length()
    top=1<<(b+1)
    L,B=lam_interval(k//2,2*b+32)
    assert 0 < (B-L)*(1<<(2*b+3))<1
    A,D=B.numerator,B.denominator
    # p/q and predecessor u/v of each regular convergent.
    u,v,p,q=0,1,1,0
    num,den=A,D
    rows=[]
    lines=[]
    total=0
    per=sum(2*k//(2*j-1)+4 for j in range(1,2*k+1))
    while den:
        ai,rem=divmod(num,den)
        u,v,p,q=p,q,u+ai*p,v+ai*q
        num,den=den,rem
        if q>=top: break
        d=p*v-u*q
        assert abs(d)==1 and 0<=v<=q
        z=abs(A*q-D*p)
        assert z>0
        zmax=isqrt((k*D)//(q*z))
        assert zmax<=10**7
        lines.append(" ".join(map(str,[d,(v<<20)//q,zmax]+
            [x%prime for prime in (1000003,1000033) for x in (p,q,u,v)])))
        total+=per+zmax
        rows.append((p,q,u,v))
    assert q>=top and rows
    data="%d %d\n"%(k,len(rows)) + "\n".join(lines)+"\n"
    raw=subprocess.run([str(Path(program).resolve())],input=data,text=True,
                       stdout=subprocess.PIPE,check=True).stdout.splitlines()
    tag,n,n1,n2=raw.pop().split()
    assert tag=="total" and int(n)==total and len(raw)==int(n2)
    tested=0
    control=False
    for entry in raw:
        r,i,s=map(int,entry.split())
        assert 0<=r<len(rows)
        p,q,u,v=rows[r]
        X,Y=i*p+s*u,i*q+s*v
        if k%3==0 and (X,Y)==(2*(k//3)+k+1,2*(k//3-1)+k+1):
            control=True
        if not (k*k<Y<limit and X>=Y+2*k and (Y-k-1)%2==(X-k-1)%2==0):
            continue
        m,n=(X-k-1)//2,(Y-k-1)//2
        tested+=1
        assert prod(range(m+1,m+k+1)) != 4*prod(range(n+1,n+k+1))
    if k%3==0: assert control
    print("k=%d  b=%d  rows=%d  pairs=%d  pass1=%s  pass2=%s  products=%d  overlap=%s" %
          (k,b,len(rows),total,n1,n2,tested,control if k%3==0 else "n/a"),flush=True)


if __name__=="__main__":
    self_test()
    for k in (4098,4100):
        status,T=cert(k,return_T=True)
        assert status=="excluded"
        low(k,T,sys.argv[1])
        print("Both ranges excluded for k=%d"%k,flush=True)
