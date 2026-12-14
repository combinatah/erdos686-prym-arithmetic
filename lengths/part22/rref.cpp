#include <gmpxx.h>
#include <vector>
#include <iostream>
#include <cassert>
using namespace std; using Z=mpz_class;using Q=mpq_class;using V=vector<Z>;using M=vector<V>;
int main(){int m,n;cin>>m>>n;M A(m,V(n));for(auto &r:A)for(auto &x:r)cin>>x;vector<int>piv,fre;int k=0;for(int j=0;j<n;j++){int p=-1;for(int i=k;i<m;i++)if(A[i][j]!=0&&(p<0||mpz_cmpabs(A[i][j].get_mpz_t(),A[p][j].get_mpz_t())<0))p=i;if(p<0){fre.push_back(j);continue;}swap(A[k],A[p]);piv.push_back(j);Z pv=A[k][j];for(int i=k+1;i<m;i++){Z b=A[i][j];if(b==0)continue;Z g,u,v;mpz_gcd(g.get_mpz_t(),pv.get_mpz_t(),b.get_mpz_t());u=pv/g;v=b/g;Z gg=0;for(int l=j;l<n;l++){A[i][l]=u*A[i][l]-v*A[k][l];if(gg!=1)mpz_gcd(gg.get_mpz_t(),gg.get_mpz_t(),A[i][l].get_mpz_t());}if(gg>1)for(int l=j+1;l<n;l++)A[i][l]/=gg;}k++;if(k==m){for(int l=j+1;l<n;l++)fre.push_back(l);break;}}
 int a=piv.size(),d=fre.size();cerr<<"rank "<<a<<" free "<<d<<"\n";vector<vector<Q>> VQ(a,vector<Q>(d));for(int i=a-1;i>=0;i--){int j=piv[i];for(int t=0;t<d;t++){Q s=A[i][fre[t]];for(int l=i+1;l<a;l++)s+=Q(A[i][piv[l]])*VQ[l][t];VQ[i][t]=-s/Q(A[i][j]);}}cout<<n<<" "<<a<<" "<<d<<"\n";for(auto j:piv)cout<<j<<" ";cout<<"\n";for(auto j:fre)cout<<j<<" ";cout<<"\n";for(auto &r:VQ){Z den=1;for(auto &q:r)mpz_lcm(den.get_mpz_t(),den.get_mpz_t(),q.get_den_mpz_t());cout<<den;for(auto &q:r){Z v=-q.get_num()*(den/q.get_den());cout<<" "<<v;}cout<<"\n";}}
