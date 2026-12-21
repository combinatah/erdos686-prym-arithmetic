// Certified search for F_k(m) = R F_k(n), R = s^2, disjoint blocks (m >= n+k).
// Adapted from lengths/search.cpp (quotient four) to a general square ratio.
// Changes: ratio R in the sieve and exact test; per-length b read from the root
// file and, for even k, checked against the Part IX Runge cutoff; enumeration
// constant C = 2k (valid for R = 25 and k >= 6, see Part LXX, Lemma 2);
// the quotient-four control is replaced by a sieve-table control.
// g++ -O3 -std=c++17 search_sq.cpp -lgmpxx -lgmp
// Usage: check R PART STRIDE KMIN KMAX STEP < roots
#include <gmpxx.h>
#include <iostream>
#include <stdexcept>
#include <vector>
#include <string>
#include <cstdint>
#include <cstdlib>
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
    bool pass(long r,long s,int k,long R)const{
        int m=(r*x+s*u-k-1) % M; if(m<0)m+=M;
        int n=(r*y+s*v-k-1) % M; if(n<0)n+=M;
        m=(m+(m%2)*M)/2;n=(n+(n%2)*M)/2;
        return f[m]==int(R%M*f[n]%M);
    }
    // F_k(i) mod M computed directly, to test the table.
    int direct(long i,int k)const{int64_t z=1;for(int j=1;j<=k;j++)z=z*(((i+j)%M+M)%M)%M;return int(z);}
};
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
Z fact(int n){Z z=1;for(int i=2;i<=n;i++)z*=i;return z;}
int main(int argc,char** argv){
    check(argc==7);
    long R=stol(argv[1]);
    int part=stoi(argv[2]), stride=stoi(argv[3]);
    int kmin=stoi(argv[4]), kmax=stoi(argv[5]), kstep=stoi(argv[6]);
    bool test=getenv("PLANTED_TEST")!=nullptr;   // planted-solution test only: no claims
    check(R==25 || test);                // constants below are proved for R=25 only
    check(0<=part && part<stride && kmin>=3 && kmax<=1024 && kstep>=1);
    Filter f(65537),g(65539),h(65543);
    static_assert(sizeof(long)>=8);
    uint64_t total=0,passed=0;
    int next=kmin;
    for(int k=1;k<=kmax;k++){
        f.extend(k);g.extend(k);h.extend(k);
        if(k!=next)continue;
        next+=kstep;
        int j,b;string hexstr;
        check(bool(cin>>j>>b>>hexstr)&&j==k);
        if(((k-kmin)/kstep)%stride!=part)continue;
        // Sieve-table control: f[i] must equal F_k(i) mod M.
        for(long i: {0L,1L,7L,12345L,65536L})
            for(auto ptr:{&f,&g,&h})check(ptr->f[i% ptr->M]==ptr->direct(i,k));
        // Genuine overlapping equality F_k(n0+1)=R F_k(n0) when k=(R-1)(n0+1).
        if(k%(R-1)==0){
            long n0=k/(R-1)-1;
            for(auto ptr:{&f,&g,&h})check(ptr->f[(n0+1)% ptr->M]==int(R% ptr->M*ptr->f[n0% ptr->M]% ptr->M));
        }
        check(k>=6 || k%2==1 || test);
        if(k%2==0 && !test){
            int nu=k%4==0?2:1;
            Z rhs=Z(R)*(Z(1)<<(2*k))*fact(k-1);
            for(int e=0;e<2*nu-2;e++)rhs*=k;
            check((Z(1)<<(2*nu*b))>rhs);  // Part IX: Y^(2nu) < R 4^k k^(2nu-2) (k-1)! <= 2^(2 nu b)
        }
        int prec=2*b+4;
        Z A(hexstr,16),Q=Z(1)<<prec,limit=Z(1)<<(b+1);
        check(A>Q && A<3*Q);               // 1 < lambda < 3 (R=25, k>=3)
        check(power(A,k,prec+64,false)>(Z(R)<<(prec+64)));
        check(power(A-1,k,prec+64,true)<(Z(R)<<(prec+64)));
        Z p=1,q=0,u=0,v=1,lo=A,hi=Q;
        f.reset();g.reset();h.reset();
        const long C=2L*k;
        check(k>=3 && k!=4);
        uint64_t count=0,exact=0;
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
                if(!f.pass(r,s,k,R)||!g.pass(r,s,k,R)||!h.pass(r,s,k,R))return;
                Z X=r*p+s*u,Y=r*q+s*v;
                if(Y<k+1||Y>=limit/2||X<Y+2*k||X>=3*Y) return;   // X/Y < lambda < 3
                if((X-k-1)%2!=0||(Y-k-1)%2!=0)return;
                ++exact;
                Z l=1,t=R;
                for(int i=1-k;i<k;i+=2){l*=X+i;t*=Y+i;}
                if(l==t){cerr<<"solution "<<k<<" "<<X<<" "<<Y<<endl;check(false);}
            };
            Z bound=(C*Q)/(q*hi),rt;
            mpz_sqrt(rt.get_mpz_t(),bound.get_mpz_t());
            check(rt<100000000);
            count+=rt.get_ui();
            for(long r=1;r<=long(rt.get_ui());r++)test(r,0);
            Z scaled=(v<<24)/q;
            long V=scaled.get_ui();
            check(2*C < (1L<<24));
            for(long t=1;t<=2*C;t++){
                long L=2*C/(2*t-1);
                long z=(t*V)>>24; // z <= t*v/q < z+2
                count+=2*(L+2);
                for(long r=-z-1;r<=L-z;r++)test(r,t);
                for(long r=z+1;r<=L+2+z;r++)test(r,-t);
            }
        }
        cout<<k<<" "<<b<<" "<<count<<" "<<exact<<endl;
        total+=count;passed+=exact;
    }
    cerr<<"Complete: "<<total<<" pairs, "<<passed<<" full comparisons. No solutions.\n";
}
