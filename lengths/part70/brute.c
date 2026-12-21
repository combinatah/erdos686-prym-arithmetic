/* Exhaustive check of F_k(m) = 25 F_k(n), m >= n+k, for all n with 2n+k+1 < 2^b.
   Same two-pointer walk as sqsearch.c, for one ratio. Usage: brute K B */
#include <stdio.h>
#include <stdlib.h>
#include <math.h>
#include <stdint.h>
typedef unsigned __int128 u128;
static const uint64_t P[3]={2305843009213693951ULL,4611686018427387847ULL,9223372036854775783ULL};
static uint64_t Fmod(uint64_t x,int k,uint64_t p){u128 r=1;for(int i=1;i<=k;i++)r=(r*((x+i)%p))%p;return (uint64_t)r;}
static long double logF(long double x,int k){long double s=0;for(int i=1;i<=k;i++)s+=logl(x+i);return s;}
int main(int c,char**v){int k=atoi(v[1]),b=atoi(v[2]); long double T=25; long long nmax=((1LL<<b)-k-1)/2;
 long long m=k; long double R=expl(logF(m,k)-logF(0,k)); long long cand=0, near=0;
 for(long long n=0;n<=nmax;n++){ if(n>0)R*=(long double)n/(long double)(n+k); if((n&2047)==0)R=expl(logF(m,k)-logF(n,k));
  while(R<T*(1-1e-12L)){R*=(long double)(m+k+1)/(long double)(m+1);m++;}
  if(m>=n+k && fabsl(R/T-1)<1e-12L){near++; int ok=1; for(int j=0;j<3;j++){uint64_t p=P[j]; if(Fmod(m,k,p)!=(uint64_t)((u128)25*Fmod(n,k,p)%p)) ok=0;} if(ok){printf("SOLUTION k=%d n=%lld m=%lld\n",k,n,m);cand++;}}}
 printf("k=%d b=%d n<=%lld float-near=%lld modular-confirmed=%lld\n",k,b,nmax,near,cand);}
