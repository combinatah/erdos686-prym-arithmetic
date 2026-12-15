"use strict"
// Exact checks for Part LIV. Run with node lengths/part54/check.mjs
// BigInt only for certificate arithmetic. Number indices stay small.
function check(t, why="check failed") { if (!t) throw new Error(why) }
const abs = x => x<0n?-x:x
const pow2 = n => 1n << BigInt(n)
const nearest = (n,d) => n<0n?-nearest(-n,d):(n+d/2n)/d
const dist = (n,d) => abs(n-nearest(n,d)*d)
const bits = n => abs(n).toString(2).length
const max = (x,y) => x>y?x:y
const out = (...a) => console.log(...a)

// Enclose lambda=4^(1/k). Powering uses two directed bounds at
// a single binary scale, independently of the inverse Newton proposal.
function power(x,k,D,up) {
  const adj=up?D-1n:0n
  let z=D
  while(k>0) {
    if(k%2) z=(z*x+adj)/D
    k=Math.floor(k/2)
    if(k) x=(x*x+adj)/D
  }
  return z
}
function root(k,b) {
  // A proposal. Correctness rests on the two powering comparisons.
  const t=b+64, D=pow2(t)
  let r=D, K=BigInt(k)
  for(let i=0;i<2*Math.ceil(Math.log2(t))+16;i++) {
    const s=r*( (K+1n)*D - 4n*power(r,k,D,false) )/(K*D)
    if(abs(r-s)<128n) {r=s; break}
    r=s
  }
  const L=(D*D/r)>>64n
  check(power(L<<64n,k,D,true)<4n*D,"low endpoint")
  check(power((L+1n)<<64n,k,D,false)>4n*D,"high endpoint")
  return L
}

function dot(a,b) {return a[0]*b[0]+a[1]*b[1]+a[2]*b[2]}
function sub(a,m,b) {return [a[0]-m*b[0],a[1]-m*b[1],a[2]-m*b[2]]}
function mm(a,b) {
  return a.map(([x,y,z])=>[0,1,2].map(j=>x*b[0][j]+y*b[1][j]+z*b[2][j]))
}
// Untrusted search adapted from Part XLIII. Only the checked witnesses matter.
function reduce3(B) {
  let [a,b,c]=B,v=[1n,0n,0n],w=[0n,1n,0n],t=[0n,0n,1n]
  for(let it=0;it<10000;it++) {
    const aa=dot(a,a)
    let m=nearest(dot(b,a),aa)
    if(m) {b=sub(b,m,a);w=sub(w,m,v)}
    const bb=dot(b,b)
    if(4n*bb<3n*aa) {[a,b]=[b,a];[v,w]=[w,v];continue}
    const ab=dot(a,b), det=aa*bb-ab*ab
    check(det>0n)
    m=nearest(aa*dot(c,b)-ab*dot(c,a),det)
    if(m) {c=sub(c,m,b);t=sub(t,m,w)}
    const n=nearest(dot(c,a),aa)
    if(n) {c=sub(c,n,a);t=sub(t,n,v)}
    if(4n*(aa*dot(c,c)-dot(c,a)**2n)<3n*det) {
      [b,c]=[c,b];[w,t]=[t,w];continue
    }
    return [v,w,t]
  }
  throw Error("reduction did not terminate")
}
function scale(B,s) {return B.map(([x,y,z])=>[x,y,z<<BigInt(3*s)])}
function shorten(B,s) {
  const h=Math.max(...B.flat().map(bits))-3*s-48
  if(h>0) B=B.map(r=>r.map(z=>z>>BigInt(h)))
  if(s<=10) return reduce3(scale(B,s))
  const l=Math.floor(s/2), U=shorten(B,l)
  return mm(shorten(scale(mm(U,B),l),s-l),U)
}
function propose(k,hi,extra=10) {
  const s=hi+extra, n=3*s+110, D=pow2(n), L=root(k,n), A=L*L/D
  const vs=shorten([[D,0n,A-D],[0n,D,L-D],[0n,0n,D]],s)
  return {D,L,A,vs:vs.map(([a,b,j])=>[a,b,j-a-b])}
}
function judge(k,lo,hi,z) {
  const {D,L,A,vs}=z, W=D*D/L, K=BigInt(k)
  check((W-2n)*(L+1n)<=D*D && D*D<=(W+2n)*L && L>D)
  for(const [a,b,c] of vs) {
    const H=max(abs(a),abs(b))
    if(H===0n)continue
    const E=abs(a*A+b*L+c*D)+6n*H
    const V=(K*K-1n)*(2n*a*(A-D)+b*(L-W))
    const d=dist(V,6n*D)-16n*K*K*H
    const e=6n*(E*pow2(2*hi)+50n*K**3n*H*D/pow2(2*lo))
    check(D%pow2(2*lo)===0n)
    if(d>e) return [lo,hi,Number(d*4096n/(6n*D)),Number(e*4096n/(6n*D))+1]
  }
  throw Error("no witness at "+lo+" through "+hi)
}
function upper(k,b0,end) {
  const list=[]
  for(let lo=b0;lo<end;) {
    const hi=Math.min(end,Math.floor(lo*3/2))
    list.push(judge(k,lo,hi,propose(k,hi)))
    lo=hi
  }
  out("quadratic witnesses",k,JSON.stringify(list))
}

// Real interval arithmetic, endpoints in units of 1/D.
const floorQ=(a,b)=>a>=0n?a/b:-((-a+b-1n)/b)
const ceilQ=(a,b)=>-floorQ(-a,b)
function jets(k,n) {
  const K=BigInt(k), D=pow2(n), L=root(k,n)
  const z=[0n,0n], one=[D,D]
  const plus=([a,b],[c,d])=>[a+c,b+d]
  const neg=([a,b])=>[-b,-a]
  function by([a,b],m,d=1n) {
    check(m>=0n && d>0n)
    return [floorQ(a*m,d),ceilQ(b*m,d)]
  }
  function mul([a,b],[c,d]) {
    const v=[a*c,a*d,b*c,b*d]
    return [floorQ(v.reduce((x,y)=>x<y?x:y),D),ceilQ(v.reduce(max),D)]
  }
  function series(a,b,R) {
    return Array.from({length:R+1},(_,j)=>{
      let t=z
      for(let l=0;l<=j;l++) t=plus(t,mul(a[l]||z,b[j-l]||z))
      return t
    })
  }
  const r=[[L,L+1n]], inv=[[D*D/(L+1n),ceilQ(D*D,L)]], log=[z]
  for(let v=1;v<=8;v++) {
    let h=z, power=[one]
    for(let j=1;j<=v;j++) {
      power=series(series(power,inv,v-1),inv,v-1)
      const e=BigInt(2*j)
      let moment=0n
      for(let i=1n-K;i<K;i+=2n) moment+=i**e
      const diff=j===v?plus(power[0],neg(one)):power[v-j]
      h=plus(h,by(diff,moment,e*K**(e+1n)))
    }
    log.push(h)
    let t=z
    for(let j=1;j<=v;j++) t=plus(t,by(mul(log[j],r[v-j]),BigInt(j)))
    r.push(by(t,1n,BigInt(v)))
    t=z
    for(let j=1;j<=v;j++) t=plus(t,mul(r[j],inv[v-j]))
    inv.push(neg(mul(inv[0],t)))
  }
  const s=r.map((t,i)=>by(i?t:plus(t,neg(one)),K))
  const ps=[[one,...Array(8).fill(z)]]
  for(let i=1;i<=4;i++) ps.push(series(ps[i-1],s,8))
  const mons=[]
  for(let j=1;j<=2;j++) for(let i=0;i<=2*j;i++) mons.push([j,i,K**BigInt(2*j-i)])
  const row=a=>mons.map(([j,i,b])=>by(j>=a?ps[i][j-a]:z,b))
  return {D,K,mons,row}
}

// Fraction-free Gram determinants for a small rank lattice. This is a
// proposal routine. The direct bounds below check even a bad proposal.
function reduce(B) {
  const m=B.length
  const dot=(a,b)=>a.reduce((s,x,j)=>s+x*b[j],0n)
  const L=B.map(()=>Array(m).fill(0n)),d=[1n]
  for(let i=0;i<m;i++) for(let j=0;j<=i;j++) {
    let u=dot(B[i],B[j])
    for(let t=0;t<j;t++) {
      const v=d[t+1]*u-L[i][t]*L[j][t]
      check(v%d[t]===0n)
      u=v/d[t]
    }
    if(i===j) {d.push(u);check(u>0n)}
    else L[i][j]=u
  }
  let rounds=0
  for(let i=1;i<m;) {
    check(++rounds<200000,"reduction")
    const p=i-1
    for(let j=p;j>=0;j--) {
      const q=nearest(L[i][j],d[j+1])
      if(!q) continue
      B[i]=B[i].map((u,l)=>u-q*B[j][l])
      L[i][j]-=q*d[j+1]
      for(let t=0;t<j;t++) L[i][t]-=q*L[j][t]
    }
    const mu=L[i][p],old=d[i], num=d[i-1]*d[i+1]+mu*mu
    if(4n*num>=3n*old*old) {i++;continue}
    check(num%old===0n)
    d[i]=num/old
    ;[B[i],B[p]]=[B[p],B[i]]
    for(let j=0;j<p;j++) [L[i][j],L[p][j]]=[L[p][j],L[i][j]]
    for(let j=i+1;j<m;j++) {
      const u=L[j][p],v=L[j][i]
      const a=mu*u+d[i-1]*v, b=d[i+1]*u-mu*v
      check(a%old===0n && b%old===0n)
      L[j][p]=a/old; L[j][i]=b/old
    }
    i=Math.max(1,p)
  }
  return B
}
const exps=[2,1,-1,-2,-3,-4,-5,-6]
function weight(K,N,U,a) {
  return a>0?[U**BigInt(2*a),K**BigInt(2*a)]:[K**BigInt(-2*a),N**BigInt(-2*a)]
}
function quadTrial(J,N,U) {
  const {D,K,mons,row}=J
  const matrix=exps.map(a=>{
    const [n,d]=weight(K,N,U,a)
    return row(a).map(([l,h])=>{
      const num=N**12n*n, den=D*d*K**12n
      const v=nearest((l+h)*num,2n*den)
      check(l*num>=(v-1n)*den && h*num<=(v+1n)*den)
      return v
    })
  })
  const b=mons.map(([j,i,q],l)=>[...mons.map((_,t)=>t===l?q:0n),...matrix.map(r=>r[l])])
  return reduce(b).map(v=>mons.map(([j,i,b],l)=>{
    check(v[l]%b===0n)
    return v[l]/b
  }))
}
// Test directly, without trusting the reduction or the rounded rows.
function quarticBound(J,N,U,c) {
  const {D,K,mons,row}=J
  check(c.length===8 && c.some(x=>x!==0n) && N>=K*K && U>=N)
  const q=mons.map((m,i)=>abs(c[i])*m[2]).reduce((x,y)=>x+y,0n)
  // Tail from t=7 onward, using |s| <= 4 on |z| <= 1/2.
  let err=ceilQ(D*q*pow2(17)*K**14n,N**12n*(N*N-2n*K*K))
  let delta=0n
  for(const a of [...exps,0]) {
    let l=0n,h=0n
    row(a).forEach(([x,y],i)=>{
      const v=c[i]
      l+=v*(v>=0n?x:y)
      h+=v*(v>=0n?y:x)
    })
    if(a===0) delta=dist(l,D)-(h-l)
    else {
      const [n,d]=weight(K,N,U,a)
      err+=ceilQ(n*max(abs(l),abs(h)),d)
    }
  }
  return [delta,err]
}
function first(k,windows,precision=1024) {
  const J=jets(k,precision)
  for(let i=0;i+1<windows.length;i++) {
    const N=windows[i],U=windows[i+1],v=quadTrial(J,N,U)
    let ok=false
    for(const c of v) {
      const [x,y]=quarticBound(J,N,U,c)
      if(x>y) {
        out("quartic",k,N,U,x*4096n/J.D,ceilQ(y*4096n,J.D))
        ok=true;break
      }
    }
    check(ok,"no quartic")
  }
}

// A nonzero 6 by 6 determinant uniformly on the length range.
// Interpolate the rational polynomial after integer rescaling.
function fac(n) {let f=1n;for(let i=2n;i<=n;i++)f*=i;return f}
function exact(a,b) {check(b!==0n && a%b===0n,"nonexact");return a/b}
function bin(n,r) {return fac(n)/(fac(r)*fac(n-r))}
function det(M) {
  const n=M.length, f=Array(1<<n).fill(0n)
  f[0]=1n
  for(let a=1;a<f.length;a++) {
    let j=-1
    for(let r=a;r;r&=r-1)j++
    let sign=1n
    for(let i=n-1;i>=0;i--)if(a&(1<<i)){
      f[a]+=sign*M[j][i]*f[a^(1<<i)]
      sign=-sign
    }
  }
  return f[f.length-1]
}
function sample(u,t,A) {
  const mu=[1n],d=[0n], e=Array.from({length:9},()=>[1n]),w=[0n]
  for(let v=1;v<=8;v++) {
    let a=A**BigInt(v)/BigInt(2*v+1)
    check(A%BigInt(2*v+1)===0n)
    for(let l=1;l<=v;l++) a-=exact(bin(2*v,2*l)*(u*A)**BigInt(l)*mu[v-l],BigInt(2*l+1))
    mu.push(a)
    let h=exact(a*(1n-(1n-t)**BigInt(v)),BigInt(v)*t)
    for(let j=1;j<v;j++) h-=exact(mu[j]*(1n-t)**BigInt(j)*e[j][v-j],BigInt(j)*t)
    d.push(h)
    for(let j=0;j<=8;j++) {
      let sum=0n
      for(let l=1;l<=v;l++)sum+=BigInt(l)*d[l]*e[j][v-l]
      e[j].push(j===0?exact(-t*sum,BigInt(2*v)):exact(BigInt(j)*t*sum,BigInt(v)))
    }
    w.push(exact(-2n*e[0][v],t))
  }
  function conv(a,b) {
    return a.map((_,i)=>a.slice(0,i+1).reduce((s,x,j)=>s+x*b[i-j],0n))
  }
  const w2=conv(w,w),w3=conv(w,w2),w4=conv(w2,w2)
  return det([3,4,5,6,7,8].map(i=>[w[i],w2[i],w3[i],w4[i],w[i-1],w2[i-1]]))
}
// Return coefficients multiplied by n! from f(start),...,f(start+n).
function interpolate(v,start) {
  const n=v.length-1, c=Array(n+1).fill(0n)
  let p=[1n]
  for(let i=0;i<=n;i++) {
    const a=v[0]*(fac(n)/fac(i))
    p.forEach((x,j)=>c[j]+=x*a)
    p=[...p,0n].map((x,j)=>(j?p[j-1]:0n)-BigInt(start+i)*x)
    v=v.slice(1).map((x,j)=>x-v[j])
  }
  return c
}
function checkMinor() {
  const A=fac(17)**3n
  const rows=Array.from({length:32},(_,u)=>interpolate(
    Array.from({length:19},(_,j)=>sample(BigInt(u),BigInt(j+1),A)),1))
  const cols=Array.from({length:19},(_,j)=>interpolate(rows.map(r=>r[j]),0))
  const D=fac(31)*fac(18)*A**31n, b=abs(cols[0][0])
  let err=0n
  const S=pow2(20*31+8*18)
  cols.forEach((c,j)=>c.forEach((x,i)=>{if(i+j>0) err+=abs(x)*(S>>BigInt(20*i+8*j))}))
  check(b*S>err)
  out("minor absolute lower bound 2^-106, relative error per million at most",ceilQ(1000000n*err,b*S))
  check((b*S-err)*pow2(106)>D*S)
}

function main() {
  checkMinor()
  for(const k of [4102,4103,4104]) {
    first(k,[BigInt(k)**2n,pow2(42),pow2(112)],1536)
    const end=k===4102?31000:k===4104?16000:131072
    if(k%2===0) {
      const nu=k%4===0?2:1
      check(k<8192)
      check(2*(k+1+13*(nu-1))+13*(k-1)<2*nu*end)
    }
    upper(k,112,end)
  }
  out("Direct certificates complete")
}

function jetLong(k,n,R) {
  const K=BigInt(k), D=pow2(n), L=root(k,n)
  const z=[0n,0n], one=[D,D]
  const plus=([a,b],[c,d])=>[a+c,b+d]
  const neg=([a,b])=>[-b,-a]
  function by([a,b],m,d=1n) {
    check(m>=0n && d>0n)
    return [floorQ(a*m,d),ceilQ(b*m,d)]
  }
  function mul([a,b],[c,d]) {
    const v=[a*c,a*d,b*c,b*d]
    return [floorQ(v.reduce((x,y)=>x<y?x:y),D),ceilQ(v.reduce(max),D)]
  }
  function series(a,b,R) {
    return Array.from({length:R+1},(_,j)=>{
      let t=z
      for(let l=0;l<=j;l++) t=plus(t,mul(a[l]||z,b[j-l]||z))
      return t
    })
  }
  const r=[[L,L+1n]], inv=[[D*D/(L+1n),ceilQ(D*D,L)]], log=[z]
  const moment=[K], P=Array.from({length:R+1},()=>[])
  P[0]=[one]
  for(let j=1;j<=R;j++) P[j]=[mul(P[j-1][0],mul(inv[0],inv[0]))]
  function conv(a,b,h) {
    let v=z
    for(let l=0;l<=h;l++) v=plus(v,mul(a[l],b[h-l]))
    return v
  }
  for(let v=1;v<=R;v++) {
    const e=BigInt(2*v+1)
    let Z=K**e, choose=e
    for(let j=1;j<=v;j++) {
      const f=BigInt(2*j)
      choose=exact(choose*(e-f+1n)*(e-f),f*(f+1n))
      Z-=choose*moment[v-j]
    }
    moment.push(exact(Z,e))
    let h=z
    for(let j=1;j<=v;j++) {
      const b=BigInt(2*j)
      const coeff=j===v?plus(P[j][0],neg(one)):P[j][v-j]
      h=plus(h,by(coeff,moment[j],b*K**(b+1n)))
    }
    log.push(h)
    let t=z
    for(let j=1;j<=v;j++) t=plus(t,by(mul(log[j],r[v-j]),BigInt(j)))
    r.push(by(t,1n,BigInt(v)))
    t=z
    for(let j=1;j<=v;j++) t=plus(t,mul(r[j],inv[v-j]))
    inv.push(neg(mul(inv[0],t)))
    if(v<R) {
      P[1].push(conv(inv,inv,v))
      for(let j=2;j<=R-v;j++) P[j].push(conv(P[1],P[j-1],v))
    }
  }
  const s=r.map((t,i)=>by(i?t:plus(t,neg(one)),K))
  const ps=[[one,...Array(R).fill(z)]]
  for(let i=1;i<=4;i++) ps.push(series(ps[i-1],s,R))
  const mons=[]
  for(let j=1;j<=2;j++) for(let i=0;i<=2*j;i++) mons.push([j,i,K**BigInt(2*j-i)])
  const row=a=>mons.map(([j,i,b])=>by(j>=a?ps[i][j-a]:z,b))
  return {D,K,mons,row,r}
}


// Sign runs of a univariate integer polynomial on integer arguments.
// Store forward differences at L and use Newton evaluation for bisection.
function runs(P,L,H) {
  while(P.length>1 && P[P.length-1]===0n) P.pop()
  const n=P.length-1
  let vals=Array.from({length:n+1},(_,i)=>P.reduceRight((s,x)=>s*(L+BigInt(i))+x,0n))
  const a=[]
  while(vals.length) {
    a.push(vals[0])
    vals=vals.slice(1).map((x,i)=>x-vals[i])
  }
  function val(j,t) {
    let x=t-L,z=1n,s=a[j]
    for(let r=1;r+j<=n && BigInt(r)<=x;r++) {
      z=z*(x-BigInt(r-1))/BigInt(r)
      s+=z*a[r+j]
    }
    return s
  }
  function step(j,h) {
    const ans=[]
    function add(l,r,v) {
      if(l>r) return
      const prev=ans[ans.length-1]
      if(prev && prev[2]===v) {check(prev[1]+1n===l);prev[1]=r}
      else ans.push([l,r,v])
    }
    const sign=x=>x>0n?1:x<0n?-1:0
    if(j===n||h===L)return [[L,h,sign(a[j])]]
    let first=true
    for(const [l,r,v] of step(j+1,h-1n)) {
      const x=first?l:l+1n,y=r+1n
      first=false
      const lo=sign(val(j,x)),hi=sign(val(j,y))
      if(lo===hi) {add(x,y,lo);continue}
      check(v!==0 && lo*v<hi*v)
      let b=x,e=y
      while(b<e) {
        const m=(b+e)>>1n
        if(sign(val(j,m))*v>=0)e=m
        else b=m+1n
      }
      add(x,b-1n,-v)
      if(val(j,b)===0n){add(b,b,0);b++}
      add(b,y,v)
    }
    return ans
  }
  return step(0,H)
}
function listY(J,N,U,c,d) {
  const {K,D,mons,row}=J
  const scale=mons.map((m,i)=>m[2]*abs(c[i])).reduce(max,abs(d))
  check(scale>0n && N>=K*K && U*U<=N**3n && N<=U)
  // Coefficients of R from row(2-j), with -d at order two.
  const p=Array.from({length:113},(_,j)=>{
    let l=j===2?-d*D:0n,h=l
    row(2-j).forEach(([x,y],i)=>{
      l+=c[i]*(c[i]>=0n?x:y)
      h+=c[i]*(c[i]>=0n?y:x)
    })
    check((h-l)*N**210n<=D*scale*K**210n,"increase precision")
    return l
  })
  check(p.some(x=>x!==0n))
  // Clear the positive factors D*scale, N^209 and Y^224.
  const B=Array(225).fill(0n)
  p.forEach((x,i)=>B[224-2*i]=x*K**BigInt(2*i)*N**209n)
  function signs(v) {
    const C=B.slice()
    C[224]+=v*D*scale*K**209n
    return runs(C,N,U)
  }
  const hi=signs(-1n),lo=signs(1n),res=[]
  for(const [a,b,s] of hi) if(s<=0) for(const [l,h,t] of lo) if(t>=0) {
    const left=max(a,l),right=b<h?b:h
    check(right-left<25n)
    for(let y=left;y<=right;y++)res.push(y)
  }
  check(res.length<=25)
  return res
}
function listX(J,N,ys) {
  const {K,D,r}=J,ans=[]
  check(D*K**110n>16n*N**110n)
  for(const y of ys) {
    let v=0n
    for(let i=112;i>=0;i--) {
      const [l,h]=r[i]
      check(16n*(h-l)*N**110n<D*K**110n)
      v=l+floorQ(v*K*K,y*y)
    }
    const x=nearest(v*y,D)
    if(abs(x*D-v*y)*N**110n>D*y*K**110n)continue
    if(x-y>=2n*K && !((y-K-1n)&1n) && !((x-K-1n)&1n))ans.push([x,y])
  }
  check(ans.length<=5)
  return ans
}
function forced(J,N,U,c) {
  const {D,row}=J
  let l=0n,h=0n
  row(0).forEach(([x,y],i)=>{
    l+=c[i]*(c[i]>=0n?x:y)
    h+=c[i]*(c[i]>=0n?y:x)
  })
  const [x,y]=quarticBound(J,N,U,c)
  if(x>y)return null
  check(2n*(y+h-l)<D,"no unique constant certified")
  return nearest(l,D)
}
function candidates(k,N,U) {
  check(Number.isSafeInteger(k) && k>=1024)
  const K=BigInt(k)
  check(N>=K*K && N<=U && (k>=4096?U**2n<=N**3n:U**3n<=N**4n))
  const small=jetLong(k,32*bits(U)+512,8)
  const c=quadTrial(small,N,U)[0],d=forced(small,N,U,c)
  if(d===null)return []
  const J=jetLong(k,224*(bits(N)-bits(K)+2)+512,112)
  return listX(J,N,listY(J,N,U,c,d))
}

function controls() {
  for(let i=0;i<200;i++) {
    let P=Array.from({length:12},(_,j)=>BigInt(((i+5)*(j+7)**3)%211-106)*10n**BigInt(12-j))
    if(i<20)P=[BigInt(i)**2n,-2n*BigInt(i),1n]
    const T=runs(P,0n,50n)
    let y=0n
    for(const [a,b,s] of T) {
      check(a===y)
      for(;y<=b;y++) {
        const h=P.reduceRight((v,x)=>v*y+x,0n)
        check(s===(h<0n?-1:h>0n?1:0))
      }
    }
    check(y===51n)
  }
  out("sign runs: 200 polynomial checks")
  const k=4102,K=BigInt(k),N=K*K,U=pow2(36)
  const J=jetLong(k,3660,112),J0=jets(k,600)
  for(const a of exps.concat(0))J.row(a).forEach(([x,y],i)=>{
    const [l,h]=J0.row(a)[i]
    check(x*J0.D<=h*J.D && y*J0.D>=l*J.D)
  })
  out("112-term expansion agrees through order 8 with direct moments")
  const T=3n*N+7n
  // A planted zero of the auxiliary equation, with no product assumption.
  const ys=listY(J,N,U,[1n,0n,0n,0n,0n,0n,0n,0n],T*T)
  check(ys.length===1 && ys[0]===T)
  out("planted Y",T,"before slope check, pairs after check",listX(J,N,ys).length)
  const c=quadTrial(J,N,U)[0]
  const [x,y]=quarticBound(J,N,U,c)
  check(x>y && y>0n)
  // Enlarge a successful vector to make its absolute error bound
  // about 1/5, forcing a test of the non-exclusion branch.
  for(let m=J.D/(5n*y),i=0;i<200;i++,m++) {
    const v=c.map(b=>b*m), [l,h]=quarticBound(J,N,U,v)
    if(l>h || 2n*h>=J.D)continue
    out("constant distance lower and variation upper in 1/4096 units",l*4096n/J.D,ceilQ(h*4096n,J.D))
    const d=forced(J,N,U,v)
    check(d!==null)
    const a=listY(J,N,U,v,d),b=listX(J,N,a)
    out("deliberately inconclusive multiplier",m,"Y candidates",a.length,"pairs",b.length)
    return
  }
  throw Error("failed to exercise the fallback")
}

// No arguments run all checks. Example for the general listing routine
// node lengths/part54/check.mjs list 4102 16826404 68719476736
// A returned pair is only a candidate. A failed precision check throws.
const argv=typeof process==="undefined"?[]:process.argv.slice(2)
if(argv.length===0 || argv[0]==="verify") {
  main()
  controls()
  out("All checks complete")
} else if(argv[0]==="list" && argv.length===4) {
  const pairs=candidates(Number(argv[1]),BigInt(argv[2]),BigInt(argv[3]))
  out("Candidate count",pairs.length)
  for(const [x,y] of pairs) out("X Y",x,y)
} else {
  throw Error("Usage: node check.mjs [verify | list k N U]")
}
