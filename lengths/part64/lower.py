"""Exact lower-window certificates. Python >= 3.9, standard library.
The lattice search proposes integers. The checker needs no reduction theorem.
Use 'python3 lower.py FIRST LAST STEP [--save PATH]' to generate
and 'python3 lower.py FIRST LAST STEP --read PATH' to replay a file.
"""
import argparse
from math import isqrt

P = 448
S = 1 << P


def require(condition):
    if not condition:
        raise ArithmeticError("certificate condition failed")


def fxpow(x, k, bits, up=False):
    one = 1 << bits
    z, bump = one, (one-1 if up else 0)
    while k:
        if k % 2:
            z = (z*x+bump) >> bits
        x = (x*x+bump) >> bits
        k //= 2
    return z


def proposal(k):
    m = P+72
    t = 1 << m
    a = int(4**(-1/k)*t)
    for _ in range(6):
        a = ((a*((k+1)*t - 4*fxpow(a,k,m))) >> m)//k
    return (t*S)//a


# Intervals have endpoints in integer multiples of 1/S.
def constants(k, L):
    require(k >= 5 and S < L < 2*S)
    require(fxpow((L-1)<<32,k,P+32,True) < 4*S<<32)
    require(fxpow((L+1)<<32,k,P+32) > 4*S<<32)
    u,v = L-1,L+1
    r,s = S*S//v, 1+S*S//u
    a2 = k*k-1                         # 3 times second moment
    a4 = a2*(3*k*k-7)                   # 15 times fourth moment
    c = a2*(u-s)//6
    C = 1+a2*(v-r)//6
    d = a4*(u-1-(s**3//S**2))//60 - (C*C*s//(2*S*S)+1) - (a2*C*s*s//(3*S*S)+1)
    D = 1+a4*(v-r**3//S**2)//60 - c*c*r//(2*S*S) - a2*c*r*r//(3*S*S)
    require(0 < c <= C and 0 < d <= D and u>S)
    return u-S,v-S,c,C,d,D


def scale(a, l, r):
    return (a*l, a*r) if a>=0 else (a*r, a*l)


def extremal(l, r):
    return max(abs(l),abs(r))


def check(k, data, N, U, row):
    a,b,c = row
    u,v,L,H,d,D = data
    require(6*k*k <= 5*N and N < U)
    # P(lambda), P'(lambda), C P'(lambda), a C^2 - D P'(lambda).
    # Keep all bounds as integer numerators over S^2.
    x1,x2 = scale(a,u*u,v*v)
    y1,y2 = scale(b*S,u,v)
    p0 = extremal(x1+y1+c*S*S,x2+y2+c*S*S)
    x1,x2 = scale(2*a,u,v)
    j1,j2 = x1+b*S,x2+b*S
    p1 = extremal(j1,j2)
    l = min(L*j1,H*j1)
    h = max(L*j2,H*j2)
    y1,y2 = scale(a,L*L,H*H)
    p2 = extremal(y1-max(d*j2,D*j2), y2-min(d*j1,D*j1))
    r = (U*U*p0*N**4 + p2*N*N + k**4*(abs(a)*S+k*p1)*S)
    if k%2==0:
        require(a%2 == 0 and b%4 == 0)
        l += c*S*S
        h += c*S*S
        mod = 8*S*S
    else:
        mod = 4*S*S
    left = l % mod
    return min(left,mod-left-(h-l))*N**4 > r


def dot(x,y):
    return x[0]*y[0]+x[1]*y[1]+x[2]*y[2]


def sub(v,m,w):
    return (v[0]-m*w[0],v[1]-m*w[1],v[2]-m*w[2])


def nearest(x,y):
    return (x+y//2)//y


def lll(rows):
    a,b,c = rows
    v,w,t = (1,0,0),(0,1,0),(0,0,1)
    for _ in range(10000):
        aa = dot(a,a)
        m = nearest(dot(b,a),aa)
        if m:
            b,w = sub(b,m,a),sub(w,m,v)
        bb = dot(b,b)
        if 4*bb < 3*aa:
            a,b,v,w = b,a,w,v
            continue
        ab = dot(a,b)
        det = aa*bb-ab*ab
        m = nearest(aa*dot(c,b)-ab*dot(c,a),det)
        if m:
            c,t = sub(c,m,b),sub(t,m,w)
        m = nearest(dot(c,a),aa)
        if m:
            c,t = sub(c,m,a),sub(t,m,v)
        if 4*(aa*dot(c,c)-dot(c,a)**2) < 3*det:
            b,c,w,t = c,b,t,w
            continue
        return v,w,t
    raise ArithmeticError("too many reductions")


def candidate(k, data, N, U):
    l,_,C,_,D,_ = data
    a,b = (1,1) if k%2 else (2,4)
    # Linear change of coordinates isolates the w^-1 coefficient.
    weight = k**4*(S+k*C*C//D)//N**4
    rows = [(a*weight,a*((C*C-2*l*D)//S)//N**2,a*U*U*l*l//S),
            (0,-b*D//N**2,b*U*U*l),(0,0,U*U*S)]
    # Throw away unneeded low bits, only in the proposer.
    shift = max(0,weight.bit_length()-40)
    rows = [tuple(z>>shift for z in row) for row in rows]
    triples = [(a*x,b*y,z) for x,y,z in lll(rows)]
    for r in triples:
        if check(k,data,N,U,r):
            return r
    for i in range(3):
        for j in range(i):
            for m in (1,-1):
                r = sub(triples[i],m,triples[j])
                if check(k,data,N,U,r):
                    return r
    return None


def start(k,L):
    return max(k*k,2*k*S//(L+1-S))


def stop(k):
    return 1 << (3*(k-1).bit_length()+32)


def generate(k):
    L = proposal(k)
    data = constants(k,L)
    N,limit = start(k,L),stop(k)
    cert = []
    while N < limit:
        U = min(limit,max(N+1,N**3//(4*k**3*isqrt(k))))
        while True:
            row = candidate(k,data,N,U)
            if row is not None:
                break
            if U <= N+1:
                raise ArithmeticError("no low certificate at "+str(N))
            U = max(N+1, U//2 if U>3*N else (N+U)//2)
        cert.append((U,*row))
        N = U
    return L,cert


def verify(k, root, rows):
    data = constants(k,root)
    N = start(k,root)
    for U,a,b,c in rows:
        require(check(k,data,N,U,(a,b,c)))
        N = U
    require(N >= stop(k))


def main():
    arg = argparse.ArgumentParser(description=__doc__)
    for name in ("first","last","step"):
        arg.add_argument(name,type=int)
    arg.add_argument("--read",type=argparse.FileType("r"))
    arg.add_argument("--save",type=argparse.FileType("w"))
    cfg = arg.parse_args()
    require(5<=cfg.first<=cfg.last and cfg.step>0)
    errors = 0
    for k in range(cfg.first,cfg.last+1,cfg.step):
        try:
            if cfg.read:
                inp = list(map(int,cfg.read.readline().split()))
                require(inp[0]==k and len(inp)==3+4*inp[2])
                L, rows = inp[1], [inp[i:i+4] for i in range(3,len(inp),4)]
            else:
                L,rows = generate(k)
            verify(k,L,rows)
            if cfg.save:
                print(k,L,len(rows),*(x for row in rows for x in row),file=cfg.save)
            print("OK",k,start(k,L),stop(k).bit_length()-1,len(rows),flush=True)
        except ArithmeticError as e:
            print("FAIL",k,e,flush=True)
            errors += 1
    if cfg.read:
        require(cfg.read.read().strip()=="")
    if errors:
        raise SystemExit(1)


if __name__=="__main__":
    main()
