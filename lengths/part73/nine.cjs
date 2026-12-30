// Node.js >=22. Exact exclusion of 2^(2^24) <= y <= 2^(2^27).
// Floating arithmetic is confined to proposals. The integer verifier is below.
'use strict';
const assert=require('node:assert/strict');
const Z=n=>1n<<BigInt(n), abs=x=>x<0n?-x:x;
const mul=([a,b,c,d],[e,f,g,h])=>[a*e+b*g,a*f+b*h,c*e+d*g,c*f+d*h];
const tick=Date.now();
function say(s){console.error(Math.floor((Date.now()-tick)/1000),s)}
function roundRoot(n){
  function inverse(t){
    if(t<=52)return BigInt(Math.floor(2**t/4**(1/9)));
    const u=Math.floor(t/2)+24;
    let v=inverse(u)<<BigInt(t-u), S=Z(t);
    const T=BigInt(t);
    for(let j=0;j<(t<200?2:1);j++){
      let z=v;
      for(let i=0;i<3;i++)z=(z*z)>>T;
      v=((v*(10n*S-4n*((z*v)>>T)))>>T)/9n;
    }
    return v;
  }
  const t=n+60;
  let a=inverse(t);
  for(let i=0;i<3;i++)a=(a*a)>>BigInt(t);
  return (4n*a)>>60n;
}
function leaf(A,t){
  let [a,b,c,d]=A.map(Number),x=1,y=0,z=0,w=1;
  b*=2**(2*t);d*=2**(2*t);
  for(let it=0;it<160;it++){
    const n=a*a+b*b;
    if(c*c+d*d<n*.99999){
      [a,c]=[c,a];[b,d]=[d,b];[x,z]=[z,x];[y,w]=[w,y];continue
    }
    const q=Math.round((a*c+b*d)/n);
    if(!q || Math.abs(a*c+b*d)<.50001*n){
      const R=[x,y,z,w].map(x=>{assert(Number.isSafeInteger(x));return BigInt(x)});
      assert(abs(R[0]*R[3]-R[1]*R[2])===1n);return R;
    }
    c-=q*a;d-=q*b;z-=q*x;w-=q*y;
  }
  throw Error("proposal stalled");
}
// Here the entries have size 2^s, up to the quality of the preceding reduction.
function reduce(A,t,s){
  if(s>2*t+90){
    const b=BigInt(s-2*t-90); A=A.map(x=>x>>b);s=2*t+90;
  }
  if(t<=15)return leaf(A,t);
  const h=Math.floor(t/2), U=reduce(A,h,s), B=mul(U,A);
  B[1]<<=BigInt(2*h);B[3]<<=BigInt(2*h);
  return mul(reduce(B,t-h,s+h),U);
}
function plan(A,B){
  let bands=[];
  for(let i=A;i<B;){
    const j=Math.min(Math.floor(1.21*i),B);
    const t=Math.ceil(.9*j)+160;
    assert(9*j+700<10*t && 10*t+700<11*i);
    bands.push([i,j,t]);i=j;
  }
  return bands;
}
function basis(L,n,U,t,s){
  const z=BigInt(s), T=BigInt(t), x=L>>BigInt(n-s-2*t);
  const [a,b,c,d]=U;
  return [a<<(z-T),(a*x+(b<<(z+2n*T)))>>T,c<<(z-T),(c*x+(d<<(z+2n*T)))>>T];
}
function checkRoot(L,n){
  const T=BigInt(n+36),S=1n<<T;
  assert(L>Z(n)+1n && L<2n*Z(n)-1n);
  for(const s of [-1n,1n]){
    const x=(L+s)<<36n, pad=s>0n?0n:S-1n;
    let r=x;
    for(let i=0;i<3;i++)r=(r*r+pad)>>T;
    r=(r*x+pad)>>T;
    assert(s*(r-4n*S)>0n);
  }
}
function checkBand(L,n,[i,j,t],U){
  assert(Number.isSafeInteger(i)&&Number.isSafeInteger(j)&&i<j&&Number.isSafeInteger(t));
  assert(9*j+700<10*t && 10*t+700<11*i);
  const [a,b,c,d]=U;
  // Modulo 101 suffices to prove linear independence over Q.
  assert(((a%101n)*(d%101n)-(b%101n)*(c%101n))%101n!==0n);
  const r=2*t+96;assert(r<=n);
  const x=L>>BigInt(n-r);
  for(const [B,C] of [[a,b],[c,d]]){
    assert(abs(B)<Z(t+64));
    assert(abs(B*x+(C<<BigInt(r)))+2n*abs(B)<Z(r-t+64));
  }
  const mask=Z(64)-1n;
  console.log(i,j,t,U.map(x=>(x&mask).toString(16).padStart(16,"0")).join(" "));
}
const a=+(process.argv[2]||24), b=+(process.argv[3]||27);
assert(16<=a&&a<b&&b<=27);
const bands=plan(2**a,2**b),n=2*bands.at(-1)[2]+144;
let L=roundRoot(n);
say("root "+n);
checkRoot(L,n);
console.log("root isolated",n,"bits");
// Second root check, cubing twice with directed rounding at a different precision.
const scale=Z(n+24);
for(const j of [-1n,1n]){
  const bump=j<0n?scale-1n:0n, shift=BigInt(n+24);
  function cube(u){const v=(u*u+bump)>>shift;return (u*v+bump)>>shift;}
  assert(j*(cube(cube((L+j)<<24n))-4n*scale)>0n);
}

say("root verified");
let t=0,U=[1n,0n,0n,1n];
for(const band of bands){
  const h=band[2],s=2*(h-t)+108;
  // scaled first coordinate divided by 2^t, second multiplied by 2^t
  const A=basis(L,n,U,t,s);
  const V=reduce(A,h-t,s);
  U=mul(V,U);
  checkBand(L,n,band,U);
  // Also use the entire bracket, exact determinant and the interval endpoints.
  const [a,b,c,d]=U, [lo,hi]=band;
  assert(abs(a*d-b*c)===1n);
  for(const [v,w] of [[a,b],[c,d]]){
    const m=Math.ceil(9*hi/10),l=Math.floor(11*lo/10);
    assert(16n*abs(v)<Z(l));
    assert((abs(v*L+(w<<BigInt(n)))+abs(v))*2n<Z(n-m));
  }
  say("passed "+h);t=h;
}
console.log("PASS",a,b,bands.length);
