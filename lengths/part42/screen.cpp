// C++17. Two modular necessary conditions. Inputs produced by replay.py.
#include <cassert>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <vector>
#ifdef NDEBUG
#error "Checks must stay enabled."
#endif
using namespace std;
using i64 = int64_t;
constexpr int P=1000003, R=1000033, SCALE=1<<20;
int mod(i64 a,int m){ int r=int(a%m); return r<0 ? r+m : r; }
int addmod(int x,int y,int m){ int r=x+y; return r>=m ? r-m : r; }
int power(int a,int e,int m){
    int u=1;
    for(;e;e>>=1, a=mod(i64(a)*a,m)) if(e&1) u=mod(i64(u)*a,m);
    return u;
}
// Indexed by the doubled centre, tabulate F_k(n) modulo p, n=(Y-k-1)/2.
vector<int> values(int k,int p){
    for(int d=2;d*d<=p;d++) assert(p%d);
    vector<int> f(p),g(p),a(p);
    f[0]=1;
    for(int j=1;j<p;j++) f[j]=mod(i64(f[j-1])*j,p);
    g[p-1]=power(f[p-1],p-2,p);
    for(int j=p-1;j>0;j--) g[j-1]=mod(i64(g[j])*j,p);
    for(int j=0;j<p;j++){
        assert(mod(i64(g[j])*f[j],p)==1);
        int t=mod(2*j+k+1,p);
        a[t]=(j+k>=p)?0:mod(i64(f[j+k])*g[j],p);
    }
    // Independent direct products, including both sides of the wrap.
    for(int j : {0,1,k,p-k-1,p-k,p-1,k/3-1,k/3}){
        int u=1;
        for(int i=1;i<=k;i++) u=mod(i64(u)*(i+j),p);
        assert(a[mod(2*j+k+1,p)]==u);
    }
    return a;
}
int main(){
    int k,nrows;
    if(!(cin>>k>>nrows) || k<1024 || k>10000 || nrows<1) return 2;
    auto a=values(k,P), b=values(k,R);
    vector<int> a4(P);
    for(int t=0;t<P;t++) a4[t]=mod(4*a[t],P);
    i64 checked=0,one=0,two=0;
    for(int row=0;row<nrows;row++){
        int d,f,zmax,p,q,u,v,pr,qr,ur,vr;
        if(!(cin>>d>>f>>zmax>>p>>q>>u>>v>>pr>>qr>>ur>>vr)) return 3;
        assert((d==1||d==-1) && 0<=f && f<=SCALE);
        assert(0<=zmax && zmax<=10000000);
        for(int t:{p,q,u,v}) assert(0<=t && t<P);
        for(int t:{pr,qr,ur,vr}) assert(0<=t && t<R);
        assert(mod(i64(p)*v-i64(q)*u-d,P)==0 && mod(i64(pr)*vr-i64(qr)*ur-d,R)==0);
        for(int j=0;j<=2*k;j++){
            int s=d*j;
            // Truncation toward zero differs from s*v/q by strictly less than 2.
            int h=int(i64(s)*f/SCALE);
            int lo=j?-h-1:1;
            int hi=j?2*k/(2*j-1)-h+2:zmax;
            int x=mod(i64(lo)*p+i64(s)*u,P);
            int y=mod(i64(lo)*q+i64(s)*v,P);
            checked+=hi-lo+1;
            for(int i=lo;i<=hi;i++){
                if(a[x]==a4[y]){
                    one++;
                    int xx=mod(i64(i)*pr+i64(s)*ur,R);
                    int yy=mod(i64(i)*qr+i64(s)*vr,R);
                    if(b[xx]==mod(4*b[yy],R)){
                        two++;
                        cout<<row<<" "<<i<<" "<<s<<"\n";
                    }
                }
                x=addmod(x,p,P); y=addmod(y,q,P);
            }
        }
    }
    cout<<"total "<<checked<<" "<<one<<" "<<two<<"\n";
}
