#include <gmpxx.h>
#include <vector>
#include <iostream>
#include <algorithm>
#include <cassert>
using namespace std; using Z=mpz_class; using Q=mpq_class; using V=vector<Z>; using M=vector<V>;
Q dotQ(const vector<Q>& a,const vector<Q>& b){Q v=0;for(size_t i=0;i<a.size();i++)v+=a[i]*b[i];return v;}
void hnf(M &B){int d=B.size();for(int j=0;j<d;j++){int k=j;while(k<d&&B[k][j]==0)k++;assert(k<d);swap(B[k],B[j]);for(int i=j+1;i<d;i++){if(B[i][j]==0)continue;Z g,x,y;mpz_gcdext(g.get_mpz_t(),x.get_mpz_t(),y.get_mpz_t(),B[j][j].get_mpz_t(),B[i][j].get_mpz_t());V r0=B[j],ri=B[i];Z u=-ri[j]/g,v=r0[j]/g;for(int h=j;h<d;h++){B[j][h]=x*r0[h]+y*ri[h];B[i][h]=u*r0[h]+v*ri[h];}}if(B[j][j]<0)for(int h=j;h<d;h++)B[j][h]=-B[j][h];for(int i=0;i<j;i++){Z q;mpz_fdiv_q(q.get_mpz_t(),B[i][j].get_mpz_t(),B[j][j].get_mpz_t());for(int h=j;h<d;h++)B[i][h]-=q*B[j][h];}}}
void lll(M &B){int d=B.size(),n=B[0].size();if(d<2)return;M G(d,V(d));for(int i=0;i<d;i++)for(int j=0;j<=i;j++){for(int h=0;h<n;h++)G[i][j]+=B[i][h]*B[j][h];G[j][i]=G[i][j];}
 M lam(d,V(d));V ds(d); auto gso=[&](){for(int i=0;i<d;i++){for(int j=0;j<=i;j++){Z u=G[i][j];for(int h=0;h<j;h++){u=ds[h]*u-lam[i][h]*lam[j][h];if(h)mpz_divexact(u.get_mpz_t(),u.get_mpz_t(),ds[h-1].get_mpz_t());}if(i==j){ds[i]=u;assert(u>0);}else lam[i][j]=u;}}};
 gso();int k=1;size_t count=0;while(k<d){for(int j=k-1;j>=0;j--){Z u=2*lam[k][j]+ds[j],v=2*ds[j],r;mpz_fdiv_q(r.get_mpz_t(),u.get_mpz_t(),v.get_mpz_t());if(r!=0){for(int h=0;h<n;h++)B[k][h]-=r*B[j][h];G[k][k]+=r*r*G[j][j]-2*r*G[k][j];for(int h=0;h<d;h++)if(h!=k){G[k][h]-=r*G[j][h];G[h][k]=G[k][h];}for(int i=0;i<j;i++)lam[k][i]-=r*lam[j][i];lam[k][j]-=r*ds[j];}}
 Z prev=k>=2?ds[k-2]:Z(1);if(4*ds[k]*prev>=3*ds[k-1]*ds[k-1]-4*lam[k][k-1]*lam[k][k-1]){k++;}else{swap(B[k],B[k-1]);swap(G[k],G[k-1]);for(auto &row:G)swap(row[k],row[k-1]);gso();k=max(1,k-1);}if(++count%10000==0)cerr<<"lll steps "<<count<<"\n";}}
int main(){int n,a,d;cin>>n>>a>>d;vector<int> piv(a),fre(d);for(int &x:piv)cin>>x;for(int &x:fre)cin>>x;vector<Z> mods(a);M rows(a,V(d));for(int i=0;i<a;i++){cin>>mods[i];for(auto &x:rows[i])cin>>x;}
 M B(d,V(d));for(int i=0;i<d;i++)B[i][i]=1;
 vector<int> order(a);for(int i=0;i<a;i++)order[i]=i;sort(order.begin(),order.end(),[&](int i,int j){return mods[i]<mods[j];});int count=0;
 for(int ir:order){Z mod=mods[ir];if(mod==1)continue;V vs(d);for(int i=0;i<d;i++){for(int j=0;j<d;j++)vs[i]+=B[i][j]*rows[ir][j];mpz_mod(vs[i].get_mpz_t(),vs[i].get_mpz_t(),mod.get_mpz_t());}
 int j=0;while(j<d&&vs[j]==0)j++;if(j==d)continue;swap(vs[0],vs[j]);swap(B[0],B[j]);
 for(j=1;j<d;j++){if(vs[j]==0)continue;Z g,x,y;mpz_gcdext(g.get_mpz_t(),x.get_mpz_t(),y.get_mpz_t(),vs[0].get_mpz_t(),vs[j].get_mpz_t());V r0=B[0],rj=B[j];Z b=-vs[j]/g,c=vs[0]/g;for(int h=0;h<d;h++){B[0][h]=x*r0[h]+y*rj[h];B[j][h]=b*r0[h]+c*rj[h];}vs[0]=g;vs[j]=0;}
 Z g;mpz_gcd(g.get_mpz_t(),mod.get_mpz_t(),vs[0].get_mpz_t());Z fac=mod/g;for(auto &x:B[0])x*=fac;hnf(B);count++;if(count%5==0)cerr<<"constraint "<<count<<"\n";
 }
 M out(d,V(n));for(int i=0;i<d;i++){for(int j=0;j<d;j++)out[i][fre[j]]=B[i][j];for(int ir=0;ir<a;ir++){Z z=0;for(int j=0;j<d;j++)z-=rows[ir][j]*B[i][j];assert(z%mods[ir]==0);out[i][piv[ir]]=z/mods[ir];}}lll(out);cerr<<"done "<<count<<"\n";for(auto &row:out){for(auto &x:row)cout<<x<<" ";cout<<"\n";}}
