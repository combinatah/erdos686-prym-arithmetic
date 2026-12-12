// Run: node verify.js. Exact integer arithmetic; no external dependencies.
function calculate(p,n,modulus) {
  const q=p**n, digits=Array.from({length:q},(_,i)=>Array.from({length:n},(_,j)=>Math.floor(i/p**j)%p));
  const enc=a=>a.reduce((s,v,i)=>s+((v%p+p)%p)*p**i,0);
  const add=(a,b)=>enc(digits[a].map((v,i)=>v+digits[b][i]));
  const times=(a,b)=>{
    const c=Array(2*n-1).fill(0);
    for(let i=0;i<n;i++)for(let j=0;j<n;j++)c[i+j]+=digits[a][i]*digits[b][j];
    for(let k=2*n-2;k>=n;k--){const v=c[k]%p;for(let j=0;j<n;j++)c[k-n+j]-=v*modulus[j];}
    return enc(c.slice(0,n));
  };
  const scalar=(a,k)=>enc(digits[a].map(v=>v*k));
  const pow=(a,k)=>{let b=1;while(k){if(k%2)b=times(b,a);a=times(a,a);k=Math.floor(k/2);}return b;};
  for(let a=1;a<q;a++)if(pow(a,q-1)!==1)throw Error("not a field");
  const freq=Array(q).fill(0),sq=Array(q).fill(0);
  for(let a=0;a<q;a++){const a2=times(a,a);const v=times(times(a,add(a2,scalar(1,-1))),add(a2,scalar(1,-4)));freq[v]++;sq[a2]++;}
  let X=0,C=2;
  for(let a=0;a<q;a++){
    X+=freq[a]*freq[scalar(a,4)]; if(pow(a,5)===4)X++;
    const f=add(add(add(add(scalar(pow(a,6),9),scalar(pow(a,5),64)),scalar(pow(a,3),-200)),scalar(a,64)),scalar(1,144));
    C+=sq[f];
  }
  return {n,X,C,trace:C-X};
}
function run(){
 const moduli={7:[[0],[1,0],[1,0,1],[1,0,0,1]],11:[[0],[1,0],[1,0,4],[1,0,0,4]]};
 return [7,11].map(p=>{
 const counts=moduli[p].map((m,i)=>calculate(p,i+1,m));
 const c=[1];for(let k=1;k<=4;k++){let v=0;for(let j=1;j<=k;j++)v-=c[k-j]*counts[j-1].trace;if(v%k)throw Error("Newton identity");c.push(v/k);}
 for(let k=5;k<=8;k++)c.push(c[8-k]*p**(k-4));
 return {p,counts,coefficients:c,order:c.reduce((a,b)=>a+b,0)};
 });
}
const results=run();
if(results[0].order!==10942||results[1].order!==31455)throw Error("unexpected group orders");
console.log(JSON.stringify(results,null,2));
