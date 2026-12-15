// Exact constituent tests for Part LVIII, not a uniform solution search.
function run(){
 const abs=x=>x<0n?-x:x, gcd=(a,b)=>{a=abs(a);b=abs(b);while(b){[a,b]=[b,a%b]}return a};
 const Q=([w,v,u])=>w*u-v*v;
 const polar=([w,v,u],[a,b,c])=>w*c+u*a-2n*v*b;
 const cross=([w,v,u],[a,b,c])=>[v*c-u*b,u*a-w*c,w*b-v*a];
 const detDisc=([a,b,c])=>b*b-4n*a*c;
 const zero=v=>v.every(x=>x===0n);
 let arithmetic=0,geometry=0,divisibility=0,small=0,tangent=0;
 const check=(b)=>{if(!b)throw Error("failed "+JSON.stringify({arithmetic,geometry,divisibility,small,tangent}));};
 // Taylor, determinant and discriminant budget sanity checks.
 for(let k=5n;k<=4096n;k++){
   const M=k>1024n?k:1024n;
   check(2n**33n*k < M**12n); // tail < k/M^2
   check(2n**16n*M*M <= 2n**17n*(M*M-2n));
   check(2n**42n===2n**10n*2n**12n*2n**20n);
   check(3072n**2n+4n*128n*2n*512n < 2n**25n);
   check(2n**25n*2n**64n<2n**92n);
   arithmetic+=5;
 }
 const vectors=[];
 for(let w=-2n;w<=2n;w++)for(let v=-2n;v<=2n;v++)for(let u=-2n;u<=2n;u++)vectors.push([w,v,u]);
 for(const P of vectors)for(const D of vectors){
   if(zero(D))continue;
   const A=Q(D),B=polar(P,D),J=Q(P),n=cross(P,D);
   check(B*B-4n*A*J===detDisc(n));geometry++;
   if(A===0n&&B===0n&&J===0n){check(zero(n));geometry++;}
   for(const j of [-3n,0n,2n]){
      const S=P.map((x,i)=>x+j*D[i]);
      check(Q(S)===A*j*j+B*j+J);
      check(cross(S,D).every((x,i)=>x===n[i]));geometry+=2;
   }
 }
 for(let p=1n;p<=12n;p++)for(let q=1n;q<=12n;q++){
   if(gcd(p,q)!==1n)continue;
   for(const g of [1n,2n,5n,17n]){
     const P=[g*g*q*q,g*g*p*q,g*g*p*p];
     for(const D of [[1n,2n,3n],[4n,-3n,7n],[q,p,0n],[0n,1n,p]]){
       const n=cross(P,D),d=detDisc(n);
       check(n.every(x=>x%(g*g)===0n));
       check(d%(g**4n)===0n);divisibility+=2;
     }
   }
   for(let a=-4n;a<=4n;a++)for(let b=-4n;b<=4n;b++){
     if((p*a+q*b)%2n!==0n)continue;
     const D=[q*a,(p*a+q*b)/2n,p*b],P=[q*q,p*q,p*p];
     check(polar(P,D)===0n);
     check(2n*(q*D[1]-p*D[0])===q*(q*b-p*a));
     check((q*b-p*a===0n)===zero(cross(P,D)));tangent+=3;
   }
 }
 for(let Y=3n;Y<=31n;Y+=2n)for(let X=Y+2n;X<=Y+32n;X+=2n){
   check((2n*Y-X)*(2n*Y+X)===4n*Y*Y-X*X);small++;
   const A=X*X-5n,B=Y*Y-5n;
   check((X*X-1n)*(X*X-9n)-4n*(Y*Y-1n)*(Y*Y-9n)===48n-(2n*B-A)*(2n*B+A));small++;
 }
 return {arithmetic,geometry,divisibility,tangent,small,total:arithmetic+geometry+divisibility+tangent+small};
}
console.log(JSON.stringify(run()));