/* Part LXIV, upper ranges. C++17 and GMP. All actual tests are integer
   inequalities. Floating point and lattice routines only propose triples.
   The process exits nonzero on ANY unproved interval in its assigned run. */
#include <cstdio>
#include <cstdlib>
#include <cmath>
#include <cstdint>
#include <cstring>
#include <vector>
#include <string>
#include <algorithm>
#include <stdexcept>
#include <chrono>
#include "gmp_minimal.hpp"
using std::min; using std::max;
struct Z {
    mpz_t t;
    Z(){mpz_init(t);}
    Z(long x):Z(){mpz_set_si(t,x);}
    Z(const Z& a):Z(){mpz_set(t,a.t);}
    Z(Z&& a) noexcept:Z(){mpz_swap(t,a.t);}
    ~Z(){mpz_clear(t);}
    Z& operator=(const Z& a){mpz_set(t,a.t);return *this;}
    Z& operator=(Z&& a) noexcept {mpz_swap(t,a.t);return *this;}
    Z& operator=(long a){mpz_set_si(t,a);return *this;}
    int bits()const{return int(mpz_sizeinbase(t,2));}
    double as_double()const{return mpz_get_d(t);}
    std::string hex()const{
        std::vector<char> buf(bits()/4+5); mpz_get_str(buf.data(),16,t);
        return std::string(buf.data());
    }
};
Z operator+(const Z& a,const Z& b){Z z;mpz_add(z.t,a.t,b.t);return z;}
Z operator-(const Z& a,const Z& b){Z z;mpz_sub(z.t,a.t,b.t);return z;}
Z operator*(const Z& a,const Z& b){Z z;mpz_mul(z.t,a.t,b.t);return z;}
Z operator*(const Z& a,long b){Z z;mpz_mul_si(z.t,a.t,b);return z;}
Z operator/(const Z& a,const Z& b){Z z;mpz_fdiv_q(z.t,a.t,b.t);return z;}
Z operator/(const Z& a,long b){if(b<=0)throw std::runtime_error("division");Z z;mpz_fdiv_q_ui(z.t,a.t,b);return z;}
Z operator<<(const Z& a,int b){if(b<0)throw std::runtime_error("bad shift");Z z;mpz_mul_2exp(z.t,a.t,b);return z;}
Z operator>>(const Z& a,int b){if(b<0)throw std::runtime_error("bad shift");Z z;mpz_fdiv_q_2exp(z.t,a.t,b);return z;}
bool operator<(const Z& a,const Z& b){return mpz_cmp(a.t,b.t)<0;}
Z mag(const Z& a){Z z;mpz_abs(z.t,a.t);return z;}
Z residue(const Z& a,int b){if(b<0)throw std::runtime_error("bad residue");Z z;mpz_fdiv_r_2exp(z.t,a.t,b);return z;}
Z one(int n){return Z(1)<<n;}
Z power(const Z &x,int k,int n,bool up=false){
    if(k==1)return x;
    Z half=power(x,k/2,n,up), bump=up?one(n)-1:Z(0);
    Z y=(half*half+bump)>>n;
    return k%2?(y*x+bump)>>n:y;
}
// Proposal only. Compute 4^(-1/k) by a doubling Newton iteration.
Z estimate(int k,int n){
    if(n<=44)return Z(long(std::ldexp(std::exp(-std::log(4.)/k),n)));
    int m=min(n-1,n/2+17);
    Z y=estimate(k,m)<<(n-m);
    if(n<=80){
        for(int i=0;i<3;i++)y=((y*(one(n)*(k+1)-power(y,k,n)*4))>>n)/k;
    }else y=((y*(one(n)*(k+1)-power(y,k,n)*4))>>n)/k;
    return y;
}
Z bracket(int k,int n){
    const int t=n+64;
    Z y=estimate(k,t);
    if(!(Z(0)<y))throw std::runtime_error("no inverse");
    Z L=one(n+t)/y;
    // Certify |L/2^n - lambda| < 2^-n, allowing one unit on each side.
    Z center=L<<32, step=one(32), target=one(n+34);
    if(!(one(n)<L && L<one(n+1) &&
         power(center-step,k,n+32,true)<target &&
         target<power(center+step,k,n+32,false)))throw std::runtime_error("root check");
    return L;
}

struct Mat { Z v[3][3]; };
Mat mm(const Mat& a,const Mat& b){
    Mat c;
    for(int i=0;i<3;i++)for(int j=0;j<3;j++){
        mpz_mul(c.v[i][j].t,a.v[i][0].t,b.v[0][j].t);
        for(int k=1;k<3;k++)mpz_addmul(c.v[i][j].t,a.v[i][k].t,b.v[k][j].t);
    }
    return c;
}
struct Row {double v[3];double c[3];};
double dot(const Row&a,const Row&b){
    return a.v[0]*b.v[0]+a.v[1]*b.v[1]+a.v[2]*b.v[2];
}
void sub(Row& a,double m,const Row&b){
    if(m==0)return;
    for(int i=0;i<3;i++){a.v[i]-=m*b.v[i];a.c[i]-=m*b.c[i];}
}
Mat small(const Mat&B,int s){
    Row r[3]={};
    for(int i=0;i<3;i++){
        for(int j=0;j<3;j++)r[i].v[j]=B.v[i][j].as_double();
        r[i].v[2]=std::ldexp(r[i].v[2],3*s);
        r[i].c[i]=1;
    }
    Row &a=r[0],&b=r[1],&c=r[2];
    for(int step=0;step<500;step++){
        double aa=dot(a,a);
        sub(b,std::nearbyint(dot(a,b)/aa),a);
        double bb=dot(b,b);
        if(bb<0.75*aa){std::swap(a,b);continue;}
        double ab=dot(a,b),det=aa*bb-ab*ab;
        double m=std::nearbyint((aa*dot(c,b)-ab*dot(c,a))/det);
        sub(c,m,b);
        sub(c,std::nearbyint(dot(c,a)/aa),a);
        double ac=dot(a,c);
        if(aa*dot(c,c)-ac*ac<0.75*det){std::swap(b,c);continue;}
        Mat u;
        for(int i=0;i<3;i++)for(int j=0;j<3;j++){
            double f=r[i].c[j];
            if(!(std::abs(f)<1e16))throw std::runtime_error("reduction overflow");
            u.v[i][j]=long(f);
        }
        return u;
    }
    throw std::runtime_error("reduction step budget");
}
Mat shorten(Mat b,int s,int leaf=9){
    int h=0;
    for(auto &row:b.v)for(auto &x:row)h=max(h,x.bits());
    h-=3*s+64;
    if(h>0)for(auto &row:b.v)for(auto &x:row)mpz_fdiv_q_2exp(x.t,x.t,h);
    if(s<=leaf)return small(b,s);
    int m=s/2;
    Mat u=shorten(b,m,leaf);
    Mat p=mm(u,b);
    for(auto &row:p.v)mpz_mul_2exp(row[2].t,row[2].t,3*m);
    return mm(shorten(std::move(p),s-m,leaf),u);
}

struct Window {int lo,hi,s;};
int ceil_log(int k){int b=0;while((1L<<b)<k)++b;return b;}
int top(int k){
    int b=ceil_log(k),nu=(k%4==0?2:1);
    return (k+1+(k/2+nu-1)*b+nu-1)/nu;
}
// Any proposed a,b,c must pass this test. L is rounded to within two
// units of the exact root at precision n by right shifting a bracket.
bool certificate(int k,const Window& w,int n,const Z& L,const Z& Q,
                 const Z& a,const Z& b,const Z& c){
    if(w.lo<1 || w.hi<w.lo || n<2*w.lo || !(one(n)<L))return false;
    Z S=one(n), reciprocal=one(2*n)/L;
    Z C=(L-reciprocal)*(long(k)*k-1)/6;
    Z E=(C*L)>>(n-1);
    Z ha=mag(a),hb=mag(b);
    Z small_value=mag(a*Q+b*L+(c<<n))+ha*10+hb*2;
    Z correction=residue(a*E+b*C,n);
    Z needed=(small_value<<(2*w.hi))+(ha*12+hb*2)*(long(k)*k)
             +((max(ha,hb)*50*k*k*k)<<(n-2*w.lo));
    return needed<correction && needed<S-correction;
}
struct Solver {
    int k,n,b;
    Z root;
    std::vector<Window> bands;
    bool dump;
    int retry=0;
    Solver(int len,int limit,bool store):k(len),b(ceil_log(k)),dump(store){
        int hi=limit;
        while(hi>3*b+32){
            int s=hi+8;
            int lo=(s+3*b+15)/2;
            if(!(lo<hi))throw std::runtime_error("stalled");
            bands.push_back({lo,hi,s});
            hi=lo;
        }
        boundary=hi;
        n=3*(limit+8)+96;
        root=bracket(k,n);
        if(dump)std::printf("R %d %d %s %d\n",k,n,root.hex().c_str(),boundary);
    }
    int boundary=0;
    bool accept(const Mat &u,const Window& w){
        int prec=3*w.s+72;
        Z L=root>>(n-prec),Q=(L*L)>>prec;
        for(int i=0;i<3;i++){
            const Z &a=u.v[i][0],&b=u.v[i][1];
            Z c=u.v[i][2]-a-b;
            if(certificate(k,w,prec,L,Q,a,b,c)){
                if(dump)std::printf("P %d %d %d %s %s %s\n",k,w.lo,w.hi,
                    a.hex().c_str(),b.hex().c_str(),c.hex().c_str());
                return true;
            }
        }
        return false;
    }
    Mat build(int s){
        int prec=3*s+72;
        Z L=root>>(n-prec), Q=(L*L)>>prec, S=one(prec);
        Mat p;
        p.v[0][0]=S;p.v[0][2]=Q-S;
        p.v[1][1]=S;p.v[1][2]=L-S;
        p.v[2][2]=S;
        return p;
    }
    // Share all low bits of the reduction over the successive windows.
    void run(){
        Mat u;
        int last=0;
        for(auto it=bands.rbegin();it!=bands.rend();++it){
            const Window w=*it;
            Mat p=build(w.s);
            if(last){
                p=mm(u,p);
                for(auto &row:p.v)mpz_mul_2exp(row[2].t,row[2].t,3*last);
                u=mm(shorten(std::move(p),w.s-last),u);
            }else u=shorten(std::move(p),w.s);
            last=w.s;
            if(!accept(u,w)){
                ++retry;
                bool ok=false;
                for(int leaf:{6,4,3}){
                    u=shorten(build(w.s),w.s,leaf);
                    if(accept(u,w)){ok=true;break;}
                }
                if(!ok)throw std::runtime_error("no certificate in window starting at "+std::to_string(w.lo));
            }
        }
    }
};
int main(int argc,char**argv){
    if(argc<4||argc>6){
        std::fprintf(stderr,"Usage: upper FIRST LAST STEP [LIMIT_BITS_OR_ZERO [DUMP]]\n");
        return 2;
    }
    int first=std::stoi(argv[1]),last=std::stoi(argv[2]),step=std::stoi(argv[3]);
    int limit=argc>4?std::stoi(argv[4]):0;
    if(first<5 || last<first || last>10000000 || step<1 || step>last || limit<0 || limit>200000000)return 2;
    auto start=std::chrono::steady_clock::now();
    int failures=0;
    long count=0;
    for(int k=first;k<=last;k+=step){
        try{
            if(limit==0 && k%2!=0)throw std::runtime_error("odd length needs height");
            int H=limit?limit:max(top(k),3*ceil_log(k)+48);
            if(H<=3*ceil_log(k)+32)throw std::runtime_error("no upper range");
            Solver solver(k,H,argc>5 && std::stoi(argv[5])!=0);
            solver.run();
            std::printf("OK %d %d %d %zu %d\n",k,solver.boundary,H,solver.bands.size(),solver.retry);
            count+=long(solver.bands.size());
        }catch(const std::exception&err){
            std::printf("FAIL %d %s\n",k,err.what());++failures;
        }
        std::fflush(stdout);
    }
    double elapsed=std::chrono::duration<double>(std::chrono::steady_clock::now()-start).count();
    std::fprintf(stderr,"upper: %ld windows, %d failures, %.3fs\n",count,failures,elapsed);
    return failures?1:0;
}
