/* Independent checker for the upper stream. Only GMP arithmetic is shared
   with the generator. No floating point, lattice code or proposed root
   approximation is trusted. Input: output of upper with DUMP=1. */
#include <iostream>
#include <string>
#include <cstdlib>
#include <algorithm>
#include <stdexcept>
#include "gmp_minimal.hpp"

static void need(bool ok){
    if(!ok)throw std::runtime_error("invalid witness, endpoint or input");
}
struct Integer {
    mpz_t z;
    Integer(){mpz_init(z);}
    Integer(const Integer&)=delete;
    ~Integer(){mpz_clear(z);}
    void read(){
        std::string s;
        need(bool(std::cin>>s));
        need(mpz_set_str(z,s.c_str(),16)==0);
    }
    void pow2(long n){
        need(n>=0);
        mpz_set_si(z,1);mpz_mul_2exp(z,z,n);
    }
};
static int number(){
    int n=0;need(bool(std::cin>>n));return n;
}
static void tag(const char* name){
    std::string s;need(bool(std::cin>>s));need(s==name);
}
static int clog2int(int k){
    int b=0;
    for(int j=k-1;j>0;j/=2)++b;
    return b;
}
// Independent power bracket. The endpoints are twice as far out
// as in the generator. Work left to right through the binary digits.
static void bracket(Integer& L,int n,int k){
    Integer x,y,z,unit,target,inc;
    unit.pow2(n);inc.pow2(48);target.pow2(n+50);
    need(mpz_cmp(L.z,unit.z)>0);
    need(mpz_sizeinbase(L.z,2)==(size_t)n+1);
    for(int direction: {-1,1}){
        mpz_set_si(x.z,2*direction);
        mpz_add(x.z,x.z,L.z);
        mpz_mul_2exp(x.z,x.z,48);
        mpz_set(y.z,x.z);
        int last=0;
        for(int a=k;a>1;a>>=1)++last;
        for(int i=last-1;i>=0;--i){
            for(int j=0;j<=((k>>i)&1);++j){
                mpz_mul(z.z,y.z,(j==0?y.z:x.z));
                mpz_fdiv_q_2exp(y.z,z.z,n+48);
                // A conservative upward rounding including exact products.
                if(direction<0){
                    mpz_set_si(z.z,1);
                    mpz_add(y.z,y.z,z.z);
                }
            }
        }
        if(direction<0)need(mpz_cmp(y.z,target.z)<0);
        else need(mpz_cmp(y.z,target.z)>0);
    }
}

static int window(int k,int n,const Integer& L,int start){
    tag("P");need(number()==k);
    int lo=number(),hi=number();
    need(lo==start && 1<=lo && lo<hi && hi<600000000);
    need( (1LL<<std::min(30,lo)) >= 2*k );
    Integer a,b,c,h,t,x,y,inv,D,val,slack,dist,mod,tmp;
    a.read();b.read();c.read();
    int r=3*hi+56;
    need(r+1<=n);
    D.pow2(r);
    mpz_fdiv_q_2exp(x.z,L.z,n-r);
    need(mpz_cmp(x.z,D.z)>0);
    // D=2^r, |x-D lambda|<2. Horner evaluation at x/D.
    mpz_mul(val.z,a.z,x.z);
    mpz_mul_2exp(t.z,b.z,r);mpz_add(val.z,val.z,t.z);
    mpz_mul(val.z,val.z,x.z);
    mpz_mul_2exp(t.z,c.z,2*r);mpz_add(val.z,val.z,t.z);
    mpz_abs(val.z,val.z);
    mpz_abs(y.z,a.z);mpz_abs(t.z,b.z);
    mpz_set(h.z,mpz_cmp(y.z,t.z)>0?y.z:t.z);
    mpz_mul_si(y.z,h.z,10);
    mpz_mul_2exp(y.z,y.z,r);mpz_add(val.z,val.z,y.z);
    // val >= D^2 |P(lambda)|. Compare all quantities in units 1/(6D^2).
    const long K=long(k)*k-1;
    mpz_set_si(t.z,6);mpz_mul_2exp(t.z,t.z,2*hi);
    mpz_set_si(y.z,2*K);
    mpz_add(t.z,t.z,y.z);
    mpz_mul(slack.z,val.z,t.z);
    mpz_mul_si(y.z,h.z,5*K);
    mpz_mul_2exp(y.z,y.z,r);
    mpz_add(slack.z,slack.z,y.z);
    mpz_mul_si(y.z,h.z,300);
    for(int j=0;j<3;j++)mpz_mul_si(y.z,y.z,k);
    mpz_mul_2exp(y.z,y.z,2*(r-lo));
    mpz_add(slack.z,slack.z,y.z);
    // C P' = K/6 (2P - 2(a+c) - b(lambda+1/lambda)).
    inv.pow2(2*r);mpz_fdiv_q(inv.z,inv.z,x.z);
    mpz_add(tmp.z,x.z,inv.z);
    mpz_mul(tmp.z,tmp.z,b.z);
    mpz_add(y.z,a.z,c.z);mpz_mul_2exp(y.z,y.z,r+1);
    mpz_add(tmp.z,tmp.z,y.z);mpz_mul_si(tmp.z,tmp.z,K);
    mpz_mul_si(mod.z,D.z,6);
    mpz_fdiv_q(t.z,tmp.z,mod.z);mpz_mul(t.z,t.z,mod.z);
    mpz_sub(dist.z,tmp.z,t.z);mpz_sub(t.z,mod.z,dist.z);
    if(mpz_cmp(t.z,dist.z)<0)mpz_set(dist.z,t.z);
    mpz_mul_2exp(dist.z,dist.z,r);
    need(mpz_cmp(dist.z,slack.z)>0);
    return hi;
}
int main(int argc,char**argv){
    try{
        need(argc==5);
        int first=std::stoi(argv[1]),last=std::stoi(argv[2]);
        int step=std::stoi(argv[3]),limit=std::stoi(argv[4]);
        need(first>=5 && first<=last && last<=10000000 && step>0 && step<=last);
        need(limit>=0 && limit<=200000000);
        std::ios::sync_with_stdio(false);std::cin.tie(nullptr);
        for(int k=first;k<=last;k+=step){
            tag("R");need(number()==k);
            int n=number();need(100<n && n<=700000000);
            Integer L;L.read();bracket(L,n,k);
            int bot=number(); // lower boundary explicitly announced by generator
            int b=clog2int(k);
            need(1<=bot && bot<=3*b+32);
            int end=bot,count=0;
            while(std::cin>>std::ws && std::cin.peek()=='P'){
                end=window(k,n,L,end);++count;
            }
            tag("OK");need(number()==k && number()==bot && number()==end);
            need(number()==count && count>0);number();
            if(limit)need(end>=limit);
            else{
                need(k%2==0);
                int nu=k%4==0?2:1;
                need(long(nu)*end>=1+k+long(k/2+nu-1)*b);
            }
            std::cout<<"CHECK "<<k<<" "<<bot<<" "<<end<<" "<<count<<"\n"<<std::flush;
        }
        std::string excess;need(!(std::cin>>excess) && std::cin.eof());
        return 0;
    }catch(const std::exception &e){std::cerr<<e.what()<<"\n";return 1;}
}
