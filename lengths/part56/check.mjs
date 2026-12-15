// Finite constituent arithmetic checks; not a proof of the analytic theorems.
function check(){
 let count=0;
 const assert=(v)=>{if(!v)throw Error("check failed at "+count);count++};
 const lg=(n)=>BigInt(n.toString(2).length-1);
 for(let k=1024n;k<=4096n;k++){
  let d=k*k,R=2n*k+2n;
  let ex=(16n*(4n+R+1n))**82n*(d+1n)**7n*4n**6n*(lg(4n*(d+1n))+1n)**7n;
  assert(ex<(128n*k)**104n);
  let m2=k*k,tmD=k**12n*(m2-2n),tmN=2n**17n;
  assert(tmN<=tmD);
  assert(40n*m2*k**12n+12n*tmN*m2<=50n*tmD);
  assert((2n*k-1n)*(2n*k+1n)===4n*k*k-1n);
  assert(k**6n>100000n*k*(lg(k)+1n));
 }
 for(let k=3n;k<=101n;k+=2n){
  assert((2n*k-1n)*(2n*k+1n)===4n*k*k-1n);
  assert((2116n*k**4n)>=46n**2n*k**4n);
  assert(2116n*k**2n>2n*(3n+5n*(lg(k)+1n)));
  for(let a=2n;a<=9n;a++)for(let b=1n;b<a;b++){
   const w=a+b,v=a-b;
   const g2=(k*k-1n-6n*w)*a*a+6n*v*a*b-(k*k-1n)*b*b;
   const expanded=6n*v*a*b-6n*w*a*a+(k*k-1n)*(a*a-b*b);
   assert(g2===expanded);
  }
 }
 return count;
}
console.log('Passed '+check()+' exact integer checks');
