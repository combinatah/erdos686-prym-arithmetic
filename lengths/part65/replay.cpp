// Independent replay. Use only the integer reader and root interval from
// Part LXIV's independent checker. The lattice basis routines are absent.
#define main part64_replay_main
#include "../part64/replay_upper.cpp"
#undef main

static int parity(const Integer& a){
    Integer t;
    mpz_fdiv_r_2exp(t.z,a.z,1);
    Integer zero;
    return mpz_cmp(t.z,zero.z)!=0;
}
static void checkone(int k){
    const long s=21840,n=65616;
    tag("C");
    need(number()==k);
    Integer L;
    L.read();
    bracket(L,n,k);
    int p[3][3];
    for(int j=0;j<3;++j){
        Integer a,b,c,tmp,z,err,ab;
        a.read();b.read();c.read();
        int i=0;
        for(const Integer *f:{&a,&b,&c}){
            need(mpz_sizeinbase(f->z,2)<=s+12);
            p[j][i++]=parity(*f);
        }
        // Exact Horner numerator, denominator 2^(2n).
        mpz_mul(z.z,a.z,L.z);
        mpz_mul_2exp(tmp.z,b.z,n);
        mpz_add(z.z,z.z,tmp.z);
        mpz_mul(z.z,z.z,L.z);
        mpz_mul_2exp(tmp.z,c.z,2*n);
        mpz_add(z.z,z.z,tmp.z);
        mpz_abs(z.z,z.z);
        // |lambda - L/2^n| < 2/2^n and both arguments lie in (1,2).
        mpz_abs(ab.z,a.z);mpz_mul_2exp(err.z,ab.z,2);
        mpz_abs(ab.z,b.z);mpz_add(err.z,err.z,ab.z);
        mpz_mul_2exp(err.z,err.z,n+1);
        mpz_add(z.z,z.z,err.z);
        need(mpz_sizeinbase(z.z,2)<=2*n-2*s+12);
    }
    int sum=0;
    for(int i=0;i<3;++i)
        sum+=p[0][i]*(p[1][(i+1)%3]*p[2][(i+2)%3]+p[1][(i+2)%3]*p[2][(i+1)%3]);
    need(sum%2==1);
    tag("OK");need(number()==k);
    need(number()<=12);need(number()<=12);
}
int main(int argc,char**argv){
    int first=5,last=16383,step=2;
    if(argc!=1 && argc!=4)return 2;
    if(argc==4){first=std::stoi(argv[1]);last=std::stoi(argv[2]);step=std::stoi(argv[3]);}
    if(first<5 || first>last || last>16383 || step<1 || step>16384)return 2;
    std::ios::sync_with_stdio(false);
    int count=0;
    for(int k=first;k<=last;k+=step){checkone(k);++count;}
    std::cin>>std::ws;
    need(std::cin.eof());
    std::cout<<"Verified "<<count<<" bases, first "<<first<<" step "<<step<<"\n";
    return 0;
}
