"""Arithmetic spot checks and transcript audit. Regenerate the witnesses separately."""
from fractions import Fraction as Q
from math import factorial, prod
from pathlib import Path

if not __debug__:
    raise SystemExit("run with assertions enabled")
base = Path(__file__).resolve().parent
L = 2**24


def read(name):
    return (base/name).read_text().strip().splitlines()


def analytic():
    c = [1]
    for j in range(1,5):
        c = [a-j*j*b for a,b in zip(c+[0],[0]+c)]
    assert c == [1,-30,273,-820,576]
    assert 5*sum(map(abs,c)) == 8500 < 2**14
    assert sum(abs(v)*(9-2*i) for i,v in enumerate(c)) == 4620
    assert Q(7,6)**9>4
    assert Q(7,6)*Q(30,9)*Q(54**2,54**2-16)<8
    assert 9*(Q(7,6)+Q(4,54))**8<2**14
    assert (256*10*9*3280)**25<2**675
    assert L*(Q(91,800)-Q(1,9))**2 > 675*Q(91,800)
    assert L*(2-Q(91,100)*Q(219,100))>4
    assert 4*(Q(28,10)-Q(11,10)**9)>Q(176,100)
    assert sum(abs(c[j])*(Q(4,3)**(9-2*j)+4)/16**(2*j)
               for j in range(1,5))<Q(14,10)
    assert Q(4,3)**16<2**12 and 18*16<2**9
    # Uniform envelopes after division by w or w^2, for w>=142.
    W = 142
    assert (57*W)**8<2**W
    assert (18+Q(9,W))*(9+Q(12,W)+Q(1,8)) < 170
    assert Q(12,100)*1800>170 and 9*20>170
    assert 10*Q(105,100)*W*4620*(19*W)**2<2**(2*W)
    assert 8*(2*W-1)>9*Q(105,100)*W
    assert Q(8,100)-Q(21,2*W)>Q(6,1000)
    assert Q(8,100)-Q(55,1000)-Q(7,800)>Q(6,1000)
    assert Q(6,1000)*L>1830
    assert 1800+Q(1,W)+20+29*(Q(1,400)+Q(1,W)) <1830
    assert Q(L,400)>42+9*3650
    assert Q(1,8)-Q(11,200)>=Q(7,100)
    assert Q(7,100)*128**2>22
    assert 20+(20+Q(1,W)+29*(Q(1,1280)+Q(1,W)))/32<22
    assert Q(128**2,40)>380>42*Q(1,32)+9*42
    for i in range(-4,5):
        # Integral multipliers in the sharp example.
        assert factorial(8)%prod(i-j for j in range(-4,5) if j!=i)==0
    print("PASS polynomial, height, branch, derivative and multiplicity constants")


def bands():
    prefix = read("prefix.txt")
    assert prefix[-5:-3] == ["OK 9 108 44 5","CHECK 9 108 44 5"]
    assert prefix[-3] == prefix[-2] and prefix[-2].startswith("PASS 9 42 1048577 17 ")
    assert prefix[-1]=="PASS through 2y=2^1048577"
    rows, other = read("windows9.txt"),read("ninth-powers.txt")
    assert len(rows)==len(other)==23
    assert rows[-1] == "PASS through y=2^16777216"
    assert other[-1] == "PASS 21 bands through y=2^16777216"
    prev = 2**20
    for line,check in zip(rows[1:-1],other[1:-1]):
        lo,hi,k,m,bits,err = map(int,line.split()[:6])
        a,b,c,d,e,n,extra = map(int,check.split())
        assert (lo,hi,k,m,bits)==(a,b,c,d,e)
        assert lo==prev and lo<hi<=L
        rho = Q(k,1000)
        assert Q(8,9)<rho<1 and lo*(rho/8-Q(1,9))**2>675*rho/8
        assert m-rho*hi>=399 and (2-rho)*lo-m>=399
        assert m-255<=bits<=m+256 and err<=256-m
        assert extra==8*(bits-1)+256-m-n>=0
        prev=hi
    assert prev==L
    print("PASS 5 + 17 + 21 bands, with the conversion V=2y")


def ranks():
    a,b,c = read("contacts397.txt"),read("contacts1657.txt"),read("cross.txt")
    assert len(a)==len(b)==40 and a[1:]==b[1:] and len(c)==39
    start = Q(119,100)
    costs = []
    for i,(line,check) in enumerate(zip(a[2:-1],c[1:-1])):
        low,high,D,E,orders,rows,r,l,j,margin,cost=line.split()
        d,e,b0,r,l,J,K = map(int,(D,E,rows,r,l,j,cost))
        u = list(map(int,orders.split(',')))
        x,y = Q(low),Q(high)
        assert x==start<y and (e>0)==(i<25)
        assert check==f"{low} {high} {r+l}"
        assert l==(sum(t+1 for t in range(e,-1,-2)) if e else 2)
        assert b0==9*sum(u) and b0+l<2048
        assert b0-r==([12,9,6][i] if i<3 else 0)
        assert J==sum(9*n*(9*(n-1)+18*h+12) for h,n in enumerate(u))+l*d+12*(b0+l+1)
        if e:
            delta = min(2*n-d+min(x*(2*h-e),y*(2*h-e))
                        for h,n in enumerate(u+[0]))
        else:
            delta = min(2*u[0]-d-Q(91,100)*y,Q(109,100)*x-d)
        assert Q(margin)==delta and J+5000<L*delta
        assert K==9*J+14*l*d<L
        costs.append(K)
        start=y
    assert start==142 and Q(5700,91)>Q(312,5)
    print("PASS 37 consecutive intervals over three primes, maximum resultant budget",max(costs))


if __name__=="__main__":
    analytic()
    bands()
    ranks()
