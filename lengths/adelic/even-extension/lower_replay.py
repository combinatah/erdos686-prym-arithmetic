"""Adapted proposal from Part LXIV lower.py, independent rational replay."""
import sys
from math import isqrt
from fractions import Fraction as Q
P=448; S=1<<P

def fxpow(x,k,bits,up=False):
    one=1<<bits; z=one; bump=one-1 if up else 0
    while k:
        if k%2:z=(z*x+bump)>>bits
        x=(x*x+bump)>>bits;k//=2
    return z

def proposal(k):
    m=P+72;t=1<<m;a=int(4**(-1/k)*t)
    for _ in range(6):a=((a*((k+1)*t-4*fxpow(a,k,m)))>>m)//k
    return t*S//a

def dot(x,y):return sum(a*b for a,b in zip(x,y))
def sub(v,m,w):return tuple(a-m*b for a,b in zip(v,w))
def nearest(x,y):return (x+y//2)//y

def lll(rows):
    a,b,c=rows;v,w,t=(1,0,0),(0,1,0),(0,0,1)
    for _ in range(10000):
        aa=dot(a,a);m=nearest(dot(b,a),aa)
        if m:b,w=sub(b,m,a),sub(w,m,v)
        bb=dot(b,b)
        if 4*bb<3*aa:a,b,v,w=b,a,w,v;continue
        ab=dot(a,b);det=aa*bb-ab*ab
        m=nearest(aa*dot(c,b)-ab*dot(c,a),det)
        if m:c,t=sub(c,m,b),sub(t,m,w)
        m=nearest(dot(c,a),aa)
        if m:c,t=sub(c,m,a),sub(t,m,v)
        if 4*(aa*dot(c,c)-dot(c,a)**2)<3*det:b,c,w,t=c,b,t,w;continue
        return v,w,t
    raise ArithmeticError('LLL')

def root_bracket(k,L):
    W=1<<512
    assert S<L-1<L+1<2*S
    for sign in [-1,1]:
        x=(L+sign)<<64;val=W;bias=W-1 if sign<0 else 0
        for bit in bin(k)[2:]:
            val=(val*val+bias)//W
            if bit=='1':val=(val*x+bias)//W
        assert sign*(val-4*W)>0
    return Q(L,S),Q(1,S)

def parameters(k,L):
    l,delta=root_bracket(k,L)
    C=(k*k-1)*(l-1/l)/6
    D=((k*k-1)*(3*k*k-7)*(l-l**(-3))/60-C*C/(2*l)-(k*k-1)*C/(3*l*l))
    return l,delta,C,D

def verify_row(k,data,N,U,row):
    l,delta,C,D=data;a,b,c=row
    assert N<U and a%2==0 and b%4==0
    B,E=b-2*a,c+a-b
    value=(a*l+B)*l+E;slope=2*a*l+B;phase=C*slope+c;R=a*C*C-D*slope
    dist=min(phase%8,(-phase)%8);err=(1+abs(a)+abs(b)+abs(c))*delta
    return dist-4*k*k*err>U**2*(abs(value)+2*err)+(abs(R)+50*k**4*err)/N**2+k**4*(abs(a)+k*(abs(slope)+2*err))/N**4

def candidate(k,data,N,U):
    l,_,C,D=data;l=int((l-1)*S);C=int(C*S);D=int(D*S)
    a,b=2,4;weight=k**4*(S+k*C*C//D)//N**4
    rows=[(a*weight,a*((C*C-2*l*D)//S)//N**2,a*U*U*l*l//S),(0,-b*D//N**2,b*U*U*l),(0,0,U*U*S)]
    shift=max(0,weight.bit_length()-40);rows=[tuple(z>>shift for z in row) for row in rows]
    triples=[(a*x,b*y,z) for x,y,z in lll(rows)]
    trials=triples+[sub(triples[i],m,triples[j]) for i in range(3) for j in range(i) for m in (1,-1)]
    return next((r for r in trials if verify_row(k,data,N,U,r)),None)

def generate(k):
    L=proposal(k);data=parameters(k,L);N=int(2*k/(data[0]+data[1]-1));limit=1<<(3*(k-1).bit_length()+32);rows=[]
    assert 5*N>=6*k*k
    while N<limit:
        U=min(limit,max(N+1,N**3//(4*k**3*isqrt(k))))
        while True:
            row=candidate(k,data,N,U)
            if row is not None:break
            assert U>N+1
            U=max(N+1,U//2 if U>3*N else (N+U)//2)
        rows.append((U,*row));N=U
    return L,rows

def replay(k,path):
    with open(path) as f: vals=list(map(int,f.read().split()))
    n,L,count=vals[:3];assert k==n and len(vals)==3+4*count and count>0
    data=parameters(k,L);N=int(2*k/(data[0]+data[1]-1));first=N;assert 5*N>=6*k*k
    for pos in range(3,len(vals),4):
        U,a,b,c=vals[pos:pos+4];assert verify_row(k,data,N,U,(a,b,c));N=U
    end=3*(k-1).bit_length()+32;assert N>=1<<end
    return first,end,count
if __name__=='__main__':
    k=int(sys.argv[1]);path=sys.argv[2]
    if '--generate' in sys.argv:
        L,rows=generate(k)
        with open(path,'w') as f: print(k,L,len(rows),*(v for row in rows for v in row),file=f)
    print('LOWER CHECK',k,*replay(k,path))
