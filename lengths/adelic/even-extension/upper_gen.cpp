// Adapted from project Part LXIV upper.cpp; proposals only, checked separately.
#include <gmpxx.h>
#include <algorithm>
#include <cmath>
#include <iostream>
#include <array>
#include <vector>
#include <stdexcept>
using Z=mpz_class; using namespace std;
Z one(int n){return Z(1)<<n;} int bits(const Z& x){return mpz_sizeinbase(x.get_mpz_t(),2);} Z divf(const Z&a,const Z&b){Z z;mpz_fdiv_q(z.get_mpz_t(),a.get_mpz_t(),b.get_mpz_t());return z;}
Z power(Z x,int k,int n,bool up=false){if(k==1)return x;Z h=power(x,k/2,n,up), bump=up?one(n)-1:Z(0);Z y=(h*h+bump)>>n;if(k%2)y=(y*x+bump)>>n;return y;}
Z estimate(int k,int n){if(n<=44)return Z(long(ldexp(exp(-log(4.)/k),n)));int m=min(n-1,n/2+17);Z y=estimate(k,m)<<(n-m);for(int i=0;i<(n<=80?3:1);++i)y=divf((y*(one(n)*(k+1)-power(y,k,n)*4))>>n,Z(k));return y;}
Z bracket(int k,int n){int t=n+64;Z y=estimate(k,t);Z L=divf(one(n+t),y);Z center=L<<32,step=one(32),target=one(n+34);if(!(one(n)<L&&L<one(n+1)&&power(center-step,k,n+32,true)<target&&target<power(center+step,k,n+32)))throw runtime_error("bracket");return L;}
struct Mat{ Z v[3][3];};
Mat mm(const Mat&a,const Mat&b){Mat c;for(int i=0;i<3;i++)for(int j=0;j<3;j++)for(int k=0;k<3;k++)c.v[i][j]+=a.v[i][k]*b.v[k][j];return c;}
struct Row{double v[3]={},c[3]={};}; double dot(const Row&a,const Row&b){return a.v[0]*b.v[0]+a.v[1]*b.v[1]+a.v[2]*b.v[2];}
void sub(Row&a,double m,const Row&b){if(m==0)return;for(int j=0;j<3;j++){a.v[j]-=m*b.v[j];a.c[j]-=m*b.c[j];}}
Mat small(const Mat&B,int s){Row r[3];for(int i=0;i<3;i++){for(int j=0;j<3;j++)r[i].v[j]=B.v[i][j].get_d();r[i].v[2]=ldexp(r[i].v[2],3*s);r[i].c[i]=1;}Row &a=r[0],&b=r[1],&c=r[2];for(int step=0;step<500;step++){double aa=dot(a,a);sub(b,nearbyint(dot(a,b)/aa),a);double bb=dot(b,b);if(bb<.75*aa){swap(a,b);continue;}double ab=dot(a,b),det=aa*bb-ab*ab;sub(c,nearbyint((aa*dot(c,b)-ab*dot(c,a))/det),b);sub(c,nearbyint(dot(c,a)/aa),a);double ac=dot(a,c);if(aa*dot(c,c)-ac*ac<.75*det){swap(b,c);continue;}Mat u;for(int i=0;i<3;i++)for(int j=0;j<3;j++){double f=r[i].c[j];if(!(abs(f)<1e16))throw runtime_error("overflow");u.v[i][j]=long(f);}return u;}throw runtime_error("steps");}
Mat shorten(Mat b,int s,int leaf=9){int h=0;for(auto &row:b.v)for(auto &x:row)h=max(h,bits(x));h-=3*s+64;if(h>0)for(auto &row:b.v)for(auto &x:row)x>>=h;if(s<=leaf)return small(b,s);int m=s/2;Mat u=shorten(b,m,leaf),p=mm(u,b);for(auto &row:p.v)row[2]<<=3*m;return mm(shorten(p,s-m,leaf),u);}
struct Window{int lo,hi,s;};int clog2(int k){int b=0;while((1L<<b)<k)b++;return b;}
bool cert(int k,Window w,int n,const Z&L,const Z&Q,const Z&a,const Z&b,const Z&c){Z S=one(n),recip=divf(one(2*n),L);Z C=divf((L-recip)*(long(k)*k-1),Z(6));Z E=(C*L)>>(n-1);Z ha=abs(a),hb=abs(b),sm=abs(a*Q+b*L+(c<<n))+10*ha+2*hb;Z cor=a*E+b*C;mpz_fdiv_r_2exp(cor.get_mpz_t(),cor.get_mpz_t(),n);Z need=(sm<<(2*w.hi))+(12*ha+2*hb)*(long(k)*k)+((max(ha,hb)*50*k*k*k)<<(n-2*w.lo));return need<cor&&need<S-cor;}
int main(int argc,char**argv){int k=stoi(argv[1]),b=clog2(k),nu=k%4==0?2:1;int limit=(k+1+(k/2+nu-1)*b+nu-1)/nu;int hi=limit;vector<Window> bands;while(hi>3*b+32){int s=hi+8,lo=(s+3*b+15)/2;bands.push_back({lo,hi,s});hi=lo;}int n=3*(limit+8)+96;Z root=bracket(k,n);cout<<"R "<<k<<" "<<n<<" "<<root.get_str(16)<<" "<<hi<<"\n";auto build=[&](int s){int prec=3*s+72;Z L=root>>(n-prec),Q=(L*L)>>prec,S=one(prec);Mat p;p.v[0][0]=S;p.v[0][2]=Q-S;p.v[1][1]=S;p.v[1][2]=L-S;p.v[2][2]=S;return p;};auto accept=[&](const Mat&u,Window w){int prec=3*w.s+72;Z L=root>>(n-prec),Q=(L*L)>>prec;for(int i=0;i<3;i++){Z a=u.v[i][0],b=u.v[i][1],c=u.v[i][2]-a-b;if(cert(k,w,prec,L,Q,a,b,c)){cout<<"P "<<k<<" "<<w.lo<<" "<<w.hi<<" "<<a.get_str(16)<<" "<<b.get_str(16)<<" "<<c.get_str(16)<<"\n";return true;}}return false;};Mat u;int last=0,retry=0;for(auto it=bands.rbegin();it!=bands.rend();++it){Window w=*it;Mat p=build(w.s);if(last){p=mm(u,p);for(auto &row:p.v)row[2]<<=3*last;u=mm(shorten(p,w.s-last),u);}else u=shorten(p,w.s);last=w.s;if(!accept(u,w)){retry++;bool ok=false;for(int leaf:{6,4,3}){u=shorten(build(w.s),w.s,leaf);if(accept(u,w)){ok=true;break;}}if(!ok)throw runtime_error("no witness");}}cout<<"OK "<<k<<" "<<hi<<" "<<limit<<" "<<bands.size()<<" "<<retry<<"\n";}
