"""Erdos 686. Python >=3.10, Node.js >=22. See the accompanying proofs.
lower.py and replay_lower.py are from Part LXIV, commit 56991b5a101d9f8e6fd71f8bbab932445a53feb9.
Includes a BigInt adaptation of its upper intervals and a separate verifier.
"""
license_text = r'''MIT License

Copyright (c) 2026 Elijah

Permission is hereby granted, free of charge, to any person obtaining a copy
of this software and associated documentation files (the "Software"), to deal
in the Software without restriction, including without limitation the rights
to use, copy, modify, merge, publish, distribute, sublicense, and/or sell
copies of the Software, and to permit persons to whom the Software is
furnished to do so, subject to the following conditions:

The above copyright notice and this permission notice shall be included in all
copies or substantial portions of the Software.

THE SOFTWARE IS PROVIDED "AS IS", WITHOUT WARRANTY OF ANY KIND, EXPRESS OR
IMPLIED, INCLUDING BUT NOT LIMITED TO THE WARRANTIES OF MERCHANTABILITY,
FITNESS FOR A PARTICULAR PURPOSE AND NONINFRINGEMENT. IN NO EVENT SHALL THE
AUTHORS OR COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM, DAMAGES OR OTHER
LIABILITY, WHETHER IN AN ACTION OF CONTRACT, TORT OR OTHERWISE, ARISING FROM,
OUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE USE OR OTHER DEALINGS IN THE
SOFTWARE.
'''
sources = {}
sources['lower.py'] = r'''"""Exact lower-window certificates. Python >= 3.9, standard library.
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
'''

sources['replay_lower.py'] = r'''"""Verify a lower.py --save file using exact rational arithmetic.
Usage: python3 replay_lower.py FIRST LAST STEP < rows.txt
"""
import sys
from fractions import Fraction as Q


def need(condition):
    if not condition:
        raise ValueError("invalid lower certificate")


def bracket(k, L):
    # Scan binary exponent left to right, rounded against the desired inequality.
    S, W = 1 << 448, 1 << 512
    need(S < L-1 < L+1 < 2*S)
    for sign in [-1, 1]:
        x = (L+sign) << 64
        val = W
        bias = W-1 if sign < 0 else 0
        for bit in bin(k)[2:]:
            val = (val*val + bias)//W
            if bit == '1':
                val = (val*x + bias)//W
        need(sign*(val-4*W) > 0)
    return Q(L, S), Q(1, S)


def verify(k, stream):
    line = list(map(int, stream.readline().split()))
    n, L, count = line[:3]
    need(k == n and count > 0 and len(line) == 3+4*count)
    l, delta = bracket(k, L)
    C = (k*k-1)*(l-1/l)/6
    D = ((k*k-1)*(3*k*k-7)*(l-l**(-3))/60
         - C*C/(2*l) - (k*k-1)*C/(3*l*l))
    N = int(2*k/(l+delta-1))
    first = N
    need(5*N >= 6*k*k)
    for pos in range(3, len(line), 4):
        U, a, b, c = line[pos:pos+4]
        need(N < U)
        # Expand in the ordinary monomial basis before evaluation.
        B, E = b-2*a, c+a-b
        value = (a*l+B)*l+E
        slope = 2*a*l+B
        phase = C*slope
        R = a*C*C-D*slope
        M = 4
        if k%2 == 0:
            need(a%2 == 0 and b%4 == 0)
            phase += c
            M = 8
        dist = min(phase % M, (-phase) % M)
        err = (1+abs(a)+abs(b)+abs(c))*delta
        need(dist-4*k**2*err > U**2*(abs(value)+2*err) + (abs(R)+50*k**4*err)/N**2
             + k**4*(abs(a)+k*(abs(slope)+2*err))/N**4)
        N = U
    end = 3*(k-1).bit_length()+32
    need(N >= 2**end)
    print("CHECK", k, first, end, count, flush=True)


if __name__ == "__main__":
    first, last, step = map(int, sys.argv[1:])
    need(5 <= first <= last and step >= 1)
    for k in range(first, last+1, step):
        verify(k, sys.stdin)
    need(not sys.stdin.read().strip())
'''

sources['upper.cjs'] = r'''// Node.js >= 22. Run: node upper.cjs FIRST LAST [write|replay] [directory]
// Adapted from Elijah's MIT-licensed Part LXIV, see LICENSE and the paper.
// Floating-point work and lattice reductions ONLY propose integer triples.
// An exact replay does not use the proposal algorithm.
'use strict';
const fs = require('node:fs'), path = require('node:path');
const {createHash} = require('node:crypto');
function need(b, msg='certificate rejected'){if(!b)throw Error(msg)}
const pow2=n=>1n<<BigInt(n), abs=x=>x<0n?-x:x, max=(a,b)=>a>b?a:b;
function power(x,k,n,up=false){
  let a=x, shift=BigInt(n), bump=up?pow2(n)-1n:0n;
  for(const bit of k.toString(2).slice(1)){
    a=(a*a+bump)>>shift;
    if(bit==='1')a=(a*x+bump)>>shift;
  }
  return a;
}
function root(k,n){
  function inv(t){
    if(t<=42)return BigInt(Math.floor(Math.pow(4,-1/k)*2**t));
    let u=Math.floor(t/2)+12, a=inv(u)<<BigInt(t-u);
    const b=BigInt(k);
    for(let i=0;i<(t<100?3:1);i++) a=((a*((b+1n)*pow2(t)-4n*power(a,k,t)))>>BigInt(t))/b;
    return a;
  }
  return pow2(2*n+72)/inv(n+72);
}
const id=[[1,0,0],[0,1,0],[0,0,1]];
function mul(A,B){
  const [a,b,c]=B;
  return A.map(([x,y,z])=>[0,1,2].map(j=>x*a[j]+y*b[j]+z*c[j]));
}
function rdot(a,b){return a[0]*b[0]+a[1]*b[1]+a[2]*b[2];}
function sub(a,b,f){if(f) for(let j=0;j<6;j++)a[j]-=f*b[j];}
function leaf(B,t){
  let [a,b,c]=B.map(([x,y,z],i)=>[Number(x),Number(y),Number(z)*2**(3*t),...id[i]]);
  for(let it=0;it<512;it++){
    const A=rdot(a,a);
    sub(b,a,Math.round(rdot(a,b)/A));
    let B2=rdot(b,b);
    if(B2<.75*A){[a,b]=[b,a];continue}
    const D=rdot(a,b), det=A*B2-D*D;
    sub(c,b,Math.round((A*rdot(c,b)-D*rdot(c,a))/det));
    sub(c,a,Math.round(rdot(a,c)/A));
    if(A*rdot(c,c)-rdot(a,c)**2<.75*det){[b,c]=[c,b];continue}
    return [a,b,c].map(r=>r.slice(3).map(x=>{need(Number.isSafeInteger(x),'reduction overflow');return BigInt(x)}));
  }
  throw Error('proposal stalled');
}
const grow=(B,t)=>B.map(([x,y,z])=>[x,y,z<<BigInt(3*t)]);
function reduce(B,t,limit=9){
  // Truncation never occurs in the verifier.
  let norm=0n;
  for(const r of B)for(const z of r)norm=max(norm,abs(z));
  const cut=BigInt(4*norm.toString(16).length-3*t-72);
  if(cut>0n)B=B.map(r=>r.map(z=>z>>cut));
  if(t<=limit)return leaf(B,t);
  const h=Math.floor(t/2), U=reduce(B,h,limit);
  return mul(reduce(grow(mul(U,B),h),t-h,limit),U);
}
function basis(L,n,t){
  const p=3*t+76, w=pow2(p), z=L>>BigInt(n-p);
  return [[w,0n,((z*z)>>BigInt(p))-w],[0n,w,z-w],[0n,0n,w]];
}
// Independent low-precision view of the root for each interval.
function checker(k,L,n,i,j){
  const r=3*j+56, K=BigInt(k), A=K*K-1n, w=pow2(r);
  need(n>=r+1&&i>0&&j>i);
  const x=L>>BigInt(n-r);
  need(w<x&&x<2n*w);
  const v=(w*w)/x, z=x*x, m=6n*w;
  const factor=6n*pow2(2*j)+2n*A, err=300n*K*K*K*pow2(2*(r-i));
  return ([a,b,c])=>{
    const H=max(abs(a),abs(b));if(!H)return false;
    const V=abs(a*z+((b*x+(c<<BigInt(r)))<<BigInt(r)))+10n*H*w;
    const t=abs(A*(2n*(a+c)*w+b*(x+v)))%m;
    const d=t<m-t?t:m-t;
    return d*w>factor*V+H*(5n*A*w+err);
  };
}
function plan(k){
  need(Number.isSafeInteger(k)&&k>=5&&k<=10000000);
  const b=(k-1).toString(2).length, v=k%4===0?2:1;
  const cap=k%2 ? 65536 : Math.max(3*b+48,Math.ceil((k+1+(k/2+v-1)*b)/v));
  return {cap,b,join:3*b+32,n:3*cap+128};
}
function generate(k){
  const {cap,b,join,n}=plan(k), L=root(k,n);
  let bands=[],j=cap;
  while(j>join){
    const i=Math.floor((j+8+3*b+15)/2);
    need(i<j);bands.push([i,j]);j=i;
  }
  let U=null, last=0, rows=[];
  for(const [i,j] of bands.reverse()){
    const valid=checker(k,L,n,i,j), t=j+8, B=basis(L,n,t);
    let row;
    for(let retry=0;retry<4&&!row;retry++){
      U=(U&&!retry)?mul(reduce(grow(mul(U,B),last),t-last),U):reduce(B,t,[9,7,5,3][retry]);
      const v=U.map(([a,b,c])=>[a,b,c-a-b]);
      row=v.find(valid);
      if(!row){
        outer: for(let r=0;r<3;r++)for(let s=0;s<r;s++)for(const h of [1n,-1n]){
          const candidate=v[r].map((x,y)=>x+h*v[s][y]);
          if(valid(candidate)){row=candidate;break outer;}
        }
      }
    }
    need(row,'missing interval '+k+' '+i+' '+j);last=t;
    rows.push([i,j,...row.map(x=>x.toString(16))]);
  }
  return {k,n,L:L.toString(16),rows};
}
function unhex(x){
  need(typeof x==='string'&&/^-?[0-9a-f]+$/.test(x));
  return x[0]==='-'?-BigInt('0x'+x.slice(1)):BigInt('0x'+x);
}
function verify(k,data){
  const {cap,join,n}=plan(k);
  need(data.k===k&&data.n===n);
  const L=unhex(data.L);
  need(L-1n>pow2(n)&&L+1n<pow2(n+1));
  const scale=n+40;
  need(power((L-1n)<<40n,k,scale,true)<pow2(scale+2),'low root');
  need(power((L+1n)<<40n,k,scale,false)>pow2(scale+2),'high root');
  let prev=0;
  for(const row of data.rows){
    need(row.length===5);
    const [i,j]=row;
    need(Number.isSafeInteger(i)&&Number.isSafeInteger(j)&&j<=cap);
    need(!prev?i<=join:i===prev);
    need(checker(k,L,n,i,j)(row.slice(2).map(unhex)),'failed inequality '+k+' '+i+' '+j);
    prev=j;
  }
  need(prev===cap);
  return [data.rows[0][0],cap,data.rows.length];
}
if(require.main===module){
  const [, ,first,last,mode='write',dir='certificates']=process.argv;
  need(['write','replay'].includes(mode)&&+first<=+last&&+first%2===+last%2);
  if(mode==='write')fs.mkdirSync(dir,{recursive:true});
  for(let k=+first;k<=+last;k+=2){
    const file=path.join(dir,String(k)+'.json');
    const raw=mode==='write'?JSON.stringify(generate(k)):fs.readFileSync(file,'utf8');
    const result=verify(k,JSON.parse(raw));
    if(mode==='write')fs.writeFileSync(file,raw);
    console.log('PASS',k,...result,createHash('sha256').update(raw).digest('hex'));
  }
}
module.exports={plan,verify,root,power};
'''

sources['check-high.cjs'] = r'''// Independent arithmetic replay of upper.cjs certificates. No imports from the proposer.
// Node.js 22+. Usage: node check-high.cjs FIRST LAST [directory]
'use strict';
const fs=require('node:fs'),path=require('node:path'),assert=require('node:assert/strict');
const crypto=require('node:crypto');
const read=s=>{assert(typeof s==='string'&&/^-?[a-f0-9]+$/.test(s));return s.startsWith('-')?-BigInt('0x'+s.slice(1)):BigInt('0x'+s)};
const magnitude=z=>z>=0n?z:-z;
function replay(k,obj){
  const K=BigInt(k),a2=K*K-1n;
  let b=0n;while((1n<<b)<K)b++;
  assert(obj.k===k&&k>=5&&k<=10000000);
  const n=BigInt(obj.n),x=read(obj.L);
  assert(n>0n&&n<=500000000n&&x>(1n<<n)+1n&&x+1n<(2n<<n));
  // Right-to-left powering, with the two bounds rounded in opposite directions.
  const precision=n+48n, T=1n<<precision;
  for(const sign of [-1n,1n]){
    const pad=sign===1n?0n:T-1n;
    const prod=(a,b)=>(a*b+pad)>>precision;
    let r=T,u=(x+sign)<<48n;
    for(let t=K;t>0n;t>>=1n){
      if(t&1n)r=prod(r,u);
      if(t>1n)u=prod(u,u);
    }
    assert(sign*(r-4n*T)>0n,'root isolation');
  }
  let end=null;
  for(const [left,right,A,B,C] of obj.rows){
    const l=BigInt(left),h=BigInt(right);
    assert(0n<l&&l<h&&(end===null?l<=3n*b+32n:l===end));
    end=h;
    const prec=3n*h+70n, S=1n<<prec;
    assert(prec<n);
    const r=x>>(n-prec), ri=(S*S)/r;
    assert(S<r&&r<2n*S);
    const a=read(A),d=read(B),c=read(C);
    const H=magnitude(a)>magnitude(d)?magnitude(a):magnitude(d);
    assert(H>0n);
    // Directly compute C times P' at the bracket centre, avoiding the
    // reciprocal-sum identity used by the proposal code.
    const D=6n*S*S;
    const phase=a2*(r-ri)*(2n*a*r+d*S);
    const u=magnitude(phase)%D, distance=u*2n>D?D-u:u;
    const P=magnitude((a*r+d*S)*r+c*S*S);
    const allowance=(6n*(P+10n*H*S)<<(2n*h))+50n*K*K*K*H*(D>>(2n*l))+60n*K*K*H*S;
    assert(distance>allowance,'upper separation margin');
  }
  const nu=K%4n===0n?2n:1n;
  assert(end!==null&&(K%2n?end>=65536n:nu*end>=K+1n+(K/2n+nu-1n)*b),'incomplete upper range');
  return [obj.rows[0][0], Number(end), obj.rows.length];
}
if(require.main===module){
  const first=Number(process.argv[2]),last=Number(process.argv[3]),dir=process.argv[4]||'certificates';
  assert(first<=last&&first%2===last%2);
  for(let k=first;k<=last;k+=2){
    const data=fs.readFileSync(path.join(dir,k+'.json'),'utf8');
    console.log('PASS',k,...replay(k,JSON.parse(data)),crypto.createHash('sha256').update(data).digest('hex'));
  }
}
module.exports={replay};
'''

sources['cuts.cjs'] = r'''// Cut separation at odd lengths. Node.js 22+.  node cuts.cjs first last
// Float computations only suggest rows. The determinant, interval estimate,
// small-prime budgets and separation margins are all checked exactly.
'use strict';
const assert=require('node:assert/strict');
const {root,power}=require('./upper.cjs');
const abs=x=>x<0n?-x:x;
const pow2=n=>1n<<BigInt(n);
function mul([a,b,c,d],[x,y,z,w]){
  return [a*x+b*z,a*y+b*w,c*x+d*z,c*y+d*w];
}
function transform(v,b,leaf=16){
  // Rows in 2D are (denominator, signed approximation error).
  let [x,y,z,w]=v;
  const mask=abs(x)|abs(y)|abs(z)|abs(w);
  const trim=BigInt(4*mask.toString(16).length-2*b-64);
  if(trim>0n){x>>=trim;y>>=trim;z>>=trim;w>>=trim}
  if(b<=leaf){
    const scale=2**(2*b);
    let X=Number(x),Y=Number(y)*scale,Z=Number(z),W=Number(w)*scale;
    let A=1,B=0,C=0,D=1;
    for(let j=0;j<180;j++){
      const t=Math.round((X*Z+Y*W)/(X*X+Y*Y));
      Z-=t*X;W-=t*Y;C-=t*A;D-=t*B;
      if(Z*Z+W*W>=X*X+Y*Y){
        assert([A,B,C,D].every(Number.isSafeInteger));
        return [BigInt(A),BigInt(B),BigInt(C),BigInt(D)];
      }
      let u=Z;Z=X;X=u; u=W;W=Y;Y=u;
      u=C;C=A;A=u; u=D;D=B;B=u;
    }
    throw Error('reduction did not return');
  }
  const r=b>>1;
  const M=[x,y,z,w],U=transform(M,r,leaf),V=mul(U,M);
  V[1]<<=BigInt(2*r);V[3]<<=BigInt(2*r);
  return mul(transform(V,b-r,leaf),U);
}
function verifyRow(lo,hi,T,Q,U){
  const [a,b,c,d]=U;
  if(abs(a*d-b*c)!==1n)return 0;
  for(const [x,y] of [[a,b],[c,d]]){
    const den=abs(x);
    if(den<=Q||den>Q*pow2(64))continue;
    if(2n*Q*abs(x*lo+y*T)>=T)continue;
    if(2n*Q*abs(x*hi+y*T)>=T)continue;
    return den.toString(2).length;
  }
  return 0;
}
function run(k){
  assert(Number.isSafeInteger(k)&&k>=5&&k<=1023&&k%2);
  let f=1n;
  for(let i=2n;i<BigInt(k);i++)f*=i;
  const B=(f&(-f)); // largest power of two dividing (k-1)!
  // Allow deletion of any set of prime edges of combined weight <=4096 bits.
  const odd=f/B, b=Math.max((odd*odd).toString(2).length,(4n*f).toString(2).length)+1+4096,Q=pow2(b);
  // For the dyadic estimate: max gcd bound, valuation imbalance, then
  // the two-sided cut bound for a putative unbalanced partition.
  const floor=65534n;
  assert(2n*BigInt(b)+65n<floor-32n);
  const dy=BigInt(f.toString(2).length+3*k+20);
  assert(BigInt(b)+floor/2n+dy+16n<floor-4n);
  // Isolate lambda by directed powering. Then propagate both endpoints.
  const n=2*b+160,S=pow2(n),x=root(k,n);
  assert(x-1n>S&&x+1n<2n*S);
  assert(power((x-1n)<<40n,k,n+40,true)<4n*(S<<40n));
  assert(power((x+1n)<<40n,k,n+40,false)>4n*(S<<40n));
  let lo=S,hi=S,worst=0,retries=0;
  const bits=BigInt(n);
  for(let s=1;2*s<k;s++){
    lo=(lo*(x-1n))>>bits; hi=(hi*(x+1n)+S-1n)>>bits;
    let size=0;
    for(const add of [12,24,40,55]){
      const row=transform([S,lo,0n,S],b+add);
      size=verifyRow(lo,hi,S,Q,row);
      if(size)break;
      retries++;
    }
    assert(size,'unproved '+k+' '+s);
    worst=Math.max(worst,size-b);
  }
  console.log('CUT',k,(k-1)/2,b,worst,retries);
}
if(require.main===module){
  const f=Number(process.argv[2]), l=Number(process.argv[3]);
  assert(f<=l&&l%2===1);
  for(let k=f;k<=l;k+=2)run(k);
}
module.exports={verifyRow};'''

from fractions import Fraction as F
from math import comb

def check(ok):
    if not ok:
        raise ValueError("parameter failure")

def verify_seven():
    L, M = 134217728, 18500000
    for i in range(7):
        check(60 % comb(6, i) == 0)
        for j in range(7):
            v = F(60*comb(6,i), comb(6,j))
            check(v.denominator == 1 and v <= 1200)
    check(all(60 % i == 0 and 900 % i == 0 for i in range(1,7)))
    U,T = F(1,1024),F(1,2**22)
    check(U*(1-60*U)**6 > 1200*T*(1+900*T)**6)
    check(7+60*U < 8 and 7+900*T < 8)
    check(2**3>6 and 3**3>6 and 5**3>6 and 900==2**2*3**2*5**2)
    check(448*4**6 < 2**21 and 21+7*(M+14) < L)
    check(6+M+14 < F(14,100)*L)
    for h,d,s in [(1,690,4800),(6,1610,1873)]:
        V = sum(d+1-i for i in range(7))
        check(V==7*d-14 and V<2**14 and 3*V<=2**16)
        left = h*sum(3*d+16+22*j for j in range(s))
        right = (V-h*s)*M
        check(left==h*s*(3*d+16+11*(s-1)) and left<right)
        print('cells degree order V free lhs rhs',h,d,s,V,V-h*s,left,right)
        power = (F(d)+F(14,100))/s
        if h==1:
            check(power + F(10,L) < F(1438,10000))
        else:
            check(1-power-F(70,L) > F(1403,10000))
    check(min(i*(7-j)+j*(7-i) for i in range(8) for j in range(8) if 0<i+j<14)==7)
    check((6*F(1403,10000)-F(84,100))*L>6 and 45<2**6)
    print("PASS: k=7 parameters")


import argparse, concurrent.futures, hashlib, subprocess, sys, tempfile
from pathlib import Path

def compute(chunk):
    a,b = chunk
    with tempfile.TemporaryDirectory() as temp:
        root = Path(temp)
        for name, content in sources.items():
            (root/name).write_text(content, encoding='utf-8')
        data = root/'low.txt'
        def run(cmd,stdin=None):
            proc = subprocess.run(cmd,cwd=root,input=stdin,stdout=subprocess.PIPE,check=True)
            return [x.split() for x in proc.stdout.decode('ascii').splitlines()]
        args = [str(a), str(b)]
        gen = run([sys.executable,'lower.py',*args,'2','--save',str(data)])
        low = run([sys.executable,'replay_lower.py',*args,'2'],data.read_bytes())
        high = run(['node','upper.cjs',*args,'write',temp])
        again = run(['node','check-high.cjs',*args,temp])
        check(high == again)
        odd = bool(a%2)
        if odd:
            cuts = run(['node','cuts.cjs',*args])
            check(len(cuts)==len(high))
        check(len(low)==len(gen)==len(high)==(b-a)//2+1)
        result = []
        for i,k in enumerate(range(a,b+1,2)):
            g,l,u = gen[i],low[i],high[i]
            check(l[0]=='CHECK' and g[0]=='OK' and l[1:]==g[1:])
            check(u[0]=='PASS' and int(l[1])==int(u[1])==k)
            check(int(l[3])>=int(u[2]))
            file = root/(str(k)+'.json')
            check(hashlib.sha256(file.read_bytes()).hexdigest()==u[5])
            nu = 2 if k%4==0 else 1
            bits = (k-1).bit_length()
            check(int(l[3])==3*bits+32)
            if odd:
                c=cuts[i]
                check(int(u[3])==65536)
                check(c[0]=='CUT' and int(c[1])==k and int(c[2])==k//2)
                check(int(c[3])+6*k+14<32767 and int(c[4])<=64)
            else:
                check(nu*int(u[3])>=k+1+(k//2+nu-1)*bits)
            result.append((k,int(l[4]),int(u[4]),k//2 if odd else 0,u[5]))
        return result

if __name__=='__main__':
    cli = argparse.ArgumentParser()
    cli.add_argument('--full',action='store_true')
    cli.add_argument('--length',type=int)
    cli.add_argument('--jobs',type=int,default=1)
    cli.add_argument('--extract',type=Path,help='save component source files to a new directory and exit')
    opts=cli.parse_args()
    verify_seven()
    if opts.extract is not None:
        opts.extract.mkdir(parents=True,exist_ok=False)
        for name, content in sources.items():
            (opts.extract/name).write_text(content,encoding='utf-8')
        (opts.extract/'LICENSE').write_text(license_text,encoding='utf-8')
        sys.exit(0)
    allk=list(range(5,1024,2))+list(range(32770,36001,2))
    if opts.length is not None:
        check(opts.length in allk and not opts.full)
        chunks=[(opts.length,opts.length)]
    elif opts.full:
        chunks=[(k,min(b,k+18)) for a,b in [(5,1023),(32770,36000)] for k in range(a,b+1,20)]
    else:
        chunks=[(7,7),(32770,32772)]
    results=[]
    with concurrent.futures.ThreadPoolExecutor(max_workers=opts.jobs) as pool:
        for rows in pool.map(compute,chunks):
            results.extend(rows)
            for row in rows:
                print(*row,sep='\t',flush=True)
    if opts.full:
        check([r[0] for r in results]==allk)
    print('lengths, lower bands, upper bands, cut tests')
    print(len(results),*(sum(r[j] for r in results) for j in (1,2,3)))
