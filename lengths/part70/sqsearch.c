/* Search for F_k(m) = s^2 F_k(n), m >= n+k, F_k(x)=prod_{i=1}^k (x+i).
   Two-pointer walk in n with the ratio R(n,m) kept in long double and reset
   from logs every 2048 steps. Candidates with |R/s^2-1| < 1e-12 are checked
   modulo three 61-bit-safe primes; survivors are printed for exact (bignum)
   confirmation in Python. Usage: sqsearch KMIN KMAX SMIN SMAX NMAX */
#include <stdio.h>
#include <stdlib.h>
#include <math.h>
#include <stdint.h>
typedef unsigned __int128 u128;
static const uint64_t P[3]={2305843009213693951ULL,4611686018427387847ULL,9223372036854775783ULL};
static uint64_t Fmod(uint64_t x,int k,uint64_t p){u128 r=1;for(int i=1;i<=k;i++)r=(r*((x+i)%p))%p;return (uint64_t)r;}
static long double logF(long double x,int k){long double s=0;for(int i=1;i<=k;i++)s+=logl(x+i);return s;}
int main(int c,char**v){
  int kmin=atoi(v[1]),kmax=atoi(v[2]),smin=atoi(v[3]),smax=atoi(v[4]); long long nmax=atoll(v[5]);
  for(int k=kmin;k<=kmax;k++) for(int s=smin;s<=smax;s++){
    long double T=(long double)s*s, lT=logl(T);
    long long n=0, m=k; long double R=expl(logF(m,k)-logF(n,k));
    long long hits=0;
    for(n=0;n<=nmax;n++){
      if(n>0){ R*= (long double)(n)/(long double)(n+k); }   /* F(n)/F(n-1) = (n+k)/n */
      if((n&2047)==0) R=expl(logF(m,k)-logF(n,k));
      while(R<T*(1-1e-12L)){ R*= (long double)(m+k+1)/(long double)(m+1); m++; }
      /* m is the least with R>=T(1-eps); test m (and m-1 for safety) */
      for(long long mm=m-1; mm<=m; mm++){
        if(mm<n+k) continue;
        long double r = (mm==m)?R:R*(long double)(m)/(long double)(m+k);
        if(fabsl(r/T-1)<1e-12L){
          int ok=1; for(int j=0;j<3;j++){ uint64_t p=P[j]; u128 a=Fmod(mm,k,p), b=((u128)(T)%p)*Fmod(n,k,p)%p; if(a!=b) ok=0; }
          if(ok){ printf("HIT k=%d s=%d n=%lld m=%lld\n",k,s,n,mm); fflush(stdout); hits++; }
        }
      }
    }
  }
  return 0;
}
