// g++ -O3 -std=c++17 search.cpp -lgmpxx -lgmp
#include <gmpxx.h>
#include <iostream>
#include <stdexcept>
#include <vector>
#include <string>
#include <cstdint>
using namespace std;
using Z=mpz_class;
void check(bool ok){if(!ok)throw runtime_error("certificate failure");}
struct Filter{
    int M;
    vector<int> f;
    int x=1,y=0,u=0,v=1;
    explicit Filter(int mod):M(mod),f(mod,1){}
    void extend(int k){
        for(int i=0;i<M;i++) f[i]=int(int64_t(f[i])*(i+M+k)%M);
    }
    void reset(){x=1;y=0;u=0;v=1;}
    void step(const Z& a){
        int t=mpz_fdiv_ui(a.get_mpz_t(),M);
        int xx=(int64_t(t)*x+u)%M, yy=(int64_t(t)*y+v)%M;
        u=x;v=y;x=xx;y=yy;
    }
    bool pass(long r,long s,int k)const{
        int m=(r*x+s*u-k-1) % M; if(m<0)m+=M;
        int n=(r*y+s*v-k-1) % M; if(n<0)n+=M;
        m=(m+(m%2)*M)/2;n=(n+(n%2)*M)/2;
        return f[m]==4*f[n]%M;
    }
};
// Outward bounds for (a/Q)^k scaled by 2^prec.
Z power(Z a,int k,int prec,bool upper){
    Z scale=Z(1)<<prec, z=scale, bias=upper?Z(scale-1):Z(0);
    a<<=64;
    while(k){
        if(k&1)z=(z*a+bias)>>prec;
        k>>=1;
        if(k)a=(a*a+bias)>>prec;
    }
    return z;
}
int main(int argc,char** argv){
    int part=argc>1?stoi(argv[1]):0, stride=argc>2?stoi(argv[2]):1;
    check(0<=part && part<stride);
    Filter f(65537),g(65539),h(65543);
    static_assert(sizeof(long)>=8);
    uint64_t total=0,passed=0;
    for(int k=1;k<=1024;k++){
        f.extend(k);g.extend(k);h.extend(k);
        if(k<3)continue;
        int j;string hexstr;
        check(bool(cin>>j>>hexstr)&&j==k);
        if(k%stride!=part)continue;
        int w=0;while((1<<w)<k)++w;
        int b=max(1024,k*(4+w)+4), prec=2*b+4;
        Z A(hexstr,16),Q=Z(1)<<prec,limit=Z(1)<<(b+1);
        check(A>Q && A<2*Q);
        check(power(A,k,prec+64,false)>(Z(4)<<(prec+64)));
        check(power(A-1,k,prec+64,true)<(Z(4)<<(prec+64)));
        // Start with 0/1 and 1/0, then process [1; ...].
        Z p=1,q=0,u=0,v=1,lo=A,hi=Q;
        f.reset();g.reset();h.reset();
        const long C=k;
        uint64_t count=0,exact=0; bool control=false;
        while(true){
            check(hi>0);
            Z a=lo/hi, rem=lo%hi;
            Z pn=a*p+u,qn=a*q+v;
            u=p;v=q;p=pn;q=qn;
            f.step(a);g.step(a);h.step(a);
            lo=hi;hi=rem;
            check(abs(A*q-Q*p)==hi && abs(p*v-q*u)==1);
            for(auto ptr:{&f,&g,&h})check(p%ptr->M==ptr->x && q%ptr->M==ptr->y);
            if(q>=limit)break;
            check(hi>0);
            auto test=[&](long r,long s){
                if(!f.pass(r,s,k)||!g.pass(r,s,k)||!h.pass(r,s,k))return;
                Z X=r*p+s*u,Y=r*q+s*v;
                if(k%3==0 && Y==5*(k/3)-1 && X==Y+2)control=true;
                if(Y<k+1||Y>=limit/2||X<Y+2*k||X>=2*Y) return;
                if((X-k-1)%2!=0||(Y-k-1)%2!=0)return;
                ++exact;
                Z l=1,t=4;
                for(int i=1-k;i<k;i+=2){l*=X+i;t*=Y+i;}
                if(l==t){cerr<<"solution "<<k<<" "<<X<<" "<<Y<<endl;check(false);}
            };
            // hi = |A q - Q p|. Multiples of a convergent.
            Z bound=(C*Q)/(q*hi),rt;
            mpz_sqrt(rt.get_mpz_t(),bound.get_mpz_t());
            check(rt<100000000);
            count+=rt.get_ui();
            for(long r=1;r<=long(rt.get_ui());r++)test(r,0);
            Z scaled=(v<<24)/q;
            long V=scaled.get_ui();
            for(long t=1;t<=2*C;t++){
                long L=2*C/(2*t-1);
                // 0 < r+s*v/q < 2*C/(2*t-1), 0 <= v/q <= 1
                long z=(t*V)>>24; // z <= t*v/q < z+2
                count+=2*(L+2);
                for(long r=-z-1;r<=L-z;r++)test(r,t);
                for(long r=z+1;r<=L+2+z;r++)test(r,-t);
            }
        }
        check(k%3!=0 || control);
        cout<<k<<" "<<b<<" "<<count<<" "<<exact<<endl;
        total+=count;passed+=exact;
    }
    cerr<<"Complete: "<<total<<" pairs, "<<passed<<" full comparisons. No solutions.\n";
}
