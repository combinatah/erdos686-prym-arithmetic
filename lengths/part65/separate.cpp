// Proposal routines shared with Part LXIV. The only acceptance tests here
// are the root bracket, the exact determinant and three integer bounds.
#define main part64_program_main
#include "../part64/upper.cpp"
#undef main
constexpr int s=21840;
constexpr int nbits=3*s+96;
Z det(const Mat& A) {
    auto &a=A.v[0], &b=A.v[1], &c=A.v[2];
    return a[0]*(b[1]*c[2]-c[1]*b[2])
          -a[1]*(b[0]*c[2]-c[0]*b[2])
          +a[2]*(b[0]*c[1]-c[0]*b[1]);
}
void check(bool ok){if(!ok)throw std::runtime_error("certificate failed");}
void certify(int k, bool dump){
    Z L=bracket(k,nbits), Q=(L*L)>>nbits, S=one(nbits);
    Mat p;
    p.v[0][0]=S; p.v[0][2]=Q-S;
    p.v[1][1]=S; p.v[1][2]=L-S;
    p.v[2][2]=S;
    Mat A=shorten(p,s);
    for(auto &r:A.v)r[2]=r[2]-r[0]-r[1];
    check(mag(det(A))<Z(2) && Z(0)<mag(det(A)));
    int cmax=0,emax=0;
    for(auto &r:A.v){
        Z a=r[0],b=r[1],c=r[2];
        Z e=mag(a*Q+b*L+(c<<nbits))+mag(a)*5+mag(b);
        for(auto &x:r)cmax=max(cmax,x.bits()-s);
        emax=max(emax,e.bits()+2*s-nbits);
        check(cmax<=12 && emax<=12);
    }
    if(dump){
        std::printf("C %d %s",k,L.hex().c_str());
        for(auto &r:A.v)for(auto &x:r)std::printf(" %s",x.hex().c_str());
        std::printf("\n");
    }
    std::printf("OK %d %d %d\n",k,cmax,emax);
    std::fflush(stdout);
}
int main(int argc,char**argv){
    int first=5,last=16383,step=2;
    if(argc!=1 && argc!=4 && argc!=5)return 2;
    if(argc>1){first=std::stoi(argv[1]);last=std::stoi(argv[2]);step=std::stoi(argv[3]);}
    if(first<5 || last>16383 || last<first || step<=0 || step>16384)return 2;
    for(int k=first;k<=last;k+=step)certify(k,argc==5);
    return 0;
}
