"""Independent integer-only implementation of Part LXIV replay_upper.cpp inequalities."""
import sys

def root_check(k,L,n):
    assert 100<n<=700000000 and 1<<n<L<1<<(n+1)
    W=1<<(n+48)
    for direction in (-1,1):
        x=(L+2*direction)<<48; y=x
        for bit in bin(k)[3:]:
            y=(y*y)//W+(direction<0)
            if bit=='1':y=(y*x)//W+(direction<0)
        assert direction*(y-4*W)>0

def check(k,path):
    lines=open(path).read().splitlines();tag,kk,n,L,bot=lines[0].split();n=int(n);L=int(L,16);bot=int(bot)
    assert tag=='R' and int(kk)==k
    root_check(k,L,n)
    b=(k-1).bit_length();assert 1<=bot<=3*b+32
    end=bot;count=0;K=k*k-1
    for line in lines[1:-1]:
        tag,kk,lo,hi,a,c1,c2=line.split();lo=int(lo);hi=int(hi);a=int(a,16);bb=int(c1,16);c=int(c2,16)
        assert tag=='P' and int(kk)==k and lo==end and 1<=lo<hi<600000000 and 1<<lo>=2*k and lo>=2*b
        r=3*hi+56;assert r+1<=n
        W=1<<r;x=L>>(n-r);assert W<x<2*W
        H=max(abs(a),abs(bb));V=abs(a*x*x+bb*x*W+c*W*W)+10*H*W
        slack=(6*(1<<(2*hi))+2*K)*V+5*K*H*W+300*k**3*H*(1<<(2*(r-lo)))
        v=W*W//x;temp=K*(2*(a+c)*W+bb*(x+v));mod=6*W;dist=min(temp%mod,(-temp)%mod)
        assert W*dist>slack
        end=hi;count+=1
    tag,kk,bot2,end2,count2,retry=lines[-1].split();assert tag=='OK' and int(kk)==k and int(bot2)==bot and int(end2)==end and int(count2)==count>0
    nu=2 if k%4==0 else 1;assert k%2==0 and nu*end>=1+k+(k//2+nu-1)*b
    print('UPPER CHECK',k,bot,end,count)
    return bot,end,count
if __name__=='__main__':check(int(sys.argv[1]),sys.argv[2])
