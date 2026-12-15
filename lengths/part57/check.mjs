// Exact finite checks for constituent arithmetic and linear algebra.
// They do not establish the analytic/Matveev inputs or prove uniform impossibility.
function rank(A) {
  A=A.map(row=>row.map(BigInt)); let r=0;
  for(let j=0;j<A[0].length && r<A.length;j++) {
    let s=r;while(s<A.length && A[s][j]===0n)s++;
    if(s===A.length)continue;
    [A[r],A[s]]=[A[s],A[r]];
    for(let i=r+1;i<A.length;i++){
      const a=A[i][j],b=A[r][j];
      if(a!==0n)for(let l=j;l<A[0].length;l++)A[i][l]=b*A[i][l]-a*A[r][l];
    }
    r++;
  }
  return r;
}
function choose(n,r){let b=1n;for(let j=1;j<=r;j++)b=b*BigInt(n-j+1)/BigInt(j);return b;}
function factorial(n){let x=1n;for(let j=1;j<=n;j++)x*=BigInt(j);return x;}
function run(){
 let arithmetic=0,leading=0,cone=0;
 const assert=(x)=>{if(!x)throw Error('check failed')};
 assert(4n**14n<64n*3n**14n);arithmetic++;
 for(const [h,b] of [[5,170],[6,200]]){
   assert(choose(17,h)*factorial(h)**2n*2048n**BigInt(h)*65536n**BigInt(h)<2n**BigInt(b));arithmetic++;
 }
 for(let k=1024n;k<=4096n;k++){
   assert(2n**200n<k**23n);assert(2n**200n<k**21n);
   assert(2n**17n<=k*k-2n);
   arithmetic+=3;
 }
 // Test the rational-function rank lemma:
 // 6t p P + (k^2-1)(t^2-1)q P' - 6t q P2 = 0,
 // where J=p/q. Eight unknown polynomial coefficients.
 function leadingCheck(k,p,q){
   p=p.map(BigInt);q=q.map(BigInt);
   const h=BigInt(k)**2n-1n, rows=Math.max(p.length+5,q.length+5)+2;
   const A=Array.from({length:rows},()=>Array(8).fill(0n));
   for(let j=0;j<=4;j++){
      for(let i=0;i<p.length;i++)A[i+j+1][j]+=6n*p[i];
      if(j)for(let i=0;i<q.length;i++){
        A[i+j+1][j]+=h*BigInt(j)*q[i];
        A[i+j-1][j]-=h*BigInt(j)*q[i];
      }
   }
   for(let j=0;j<=2;j++)for(let i=0;i<q.length;i++)A[i+j+1][5+j]-=6n*q[i];
   assert(8-rank(A)<=3);leading++;
 }
 for(const k of [7,1024,4096]){
   for(let h=-5;h<=5;h++)leadingCheck(k,[-h*(k*k-1)],[6]);
   for(let a=-2;a<=2;a++)for(let b=-2;b<=2;b++)for(let c=-2;c<=2;c++){
      leadingCheck(k,[a,b,c],[1,a]);
      leadingCheck(k,[a,b],[1,c,b,1]);
   }
 }
 // Check the five-point interpolation rank on a finite integer grid.
 const pts=[];
 for(let t=2;t<=5;t++)for(let y=1;y<=4;y++){
    const X=BigInt(t*y),Y=BigInt(y),u=Y*Y,v=X*Y,w=X*X;
    pts.push({t,row:[1n,u,v,w,u*u,u*v,v*v,v*w,w*w]});
 }
 function rec(I,start){
   if(I.length===5){
      const counts={};for(const i of I)counts[pts[i].t]=(counts[pts[i].t]||0)+1;
      const max=Math.max(...Object.values(counts)),r=rank(I.map(i=>pts[i].row));
      assert(max<=3?r===5:r<=4);cone++;return;
   }
   for(let i=start;i<=pts.length-(5-I.length);i++)rec([...I,i],i+1);
 }
 rec([],0);
 return {arithmetic,leading,cone,total:arithmetic+leading+cone};
}
console.log(JSON.stringify(run()));