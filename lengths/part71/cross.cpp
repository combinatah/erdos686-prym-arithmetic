// Independent rank lower bounds. Read the table from contacts397.txt.
// Work in F_1009[t]/(t^9-4), without any roots in the base field.
// No NumPy, split-prime arithmetic, or imports from contacts.py.
#include <algorithm>
#include <array>
#include <cassert>
#include <iostream>
#include <sstream>
#include <string>
#include <utility>
#include <vector>
#ifdef NDEBUG
#error "Checks must be enabled"
#endif

constexpr int p=1009, N=134;
int mod(int x){return (x%p+p)%p;}
int inverse(int x){
    for(int i=1;i<p;++i) if(i*x%p==1) return i;
    throw "non-unit";
}
struct R {
    std::array<int,9> v{};
    R(int n=0){v[0]=mod(n);}
    R operator+(const R &b) const{
        R a;
        for(int i=0;i<9;++i) a.v[i]=(v[i]+b.v[i])%p;
        return a;
    }
    R operator*(const R &b) const{
        R a;
        for(int i=0;i<9;++i) if(v[i])
            for(int j=0;j<9;++j)
                a.v[(i+j)%9]+=v[i]*b.v[j]*(i+j<9 ? 1:4);
        for(auto &x:a.v) x%=p;
        return a;
    }
};
using Series=std::array<R,N>;
Series powH[10];
R alpha;

R residual(int h){
    const int c[5]={1,-30,273,-820,576};
    R t;
    for(int j=0;j<=std::min(4,h);++j)
        t=t+R(c[j])*(powH[9-2*j][h-j]+R(h==j ? -4:0));
    return t;
}
void make_series(){
    alpha.v[1]=1;
    powH[0][0]=R(1);
    for(int a=1;a<=9;++a) powH[a][0]=powH[a-1][0]*alpha;
    for(int h=1;h<N;++h){
        // Omit H_h initially. Reinsert a*alpha^(a-1)*H_h in each power.
        for(int a=2;a<=9;++a) for(int j=0;j<h;++j)
            powH[a][h]=powH[a][h]+powH[a-1][h-j]*powH[1][j];
        R y=R(-inverse(36))*alpha*residual(h);
        for(int a=1;a<=9;++a)
            powH[a][h]=powH[a][h]+R(a)*powH[a-1][0]*y;
    }
    for(int h=0;h<N;++h) assert(residual(h).v==R().v);
}
// Enumerate in increasing total degree, unlike the split-prime code.
using Mon=std::pair<int,int>;
std::vector<Mon> basis(int d){
    std::vector<Mon> r;
    for(int t=d%2;t<=d;t+=2)
        for(int a=0;a<=std::min(8,t);++a) r.emplace_back(a,t-a);
    return r;
}
R coeff(Mon mon,int d,int i){
    auto [a,b]=mon;
    int index=i-(d-a-b)/2;
    assert(index<N);
    return index<0 ? R(0):powH[a][index];
}
using Row=std::vector<int>;
using Matrix=std::vector<Row>;
int rank(Matrix a){
    int n=a.size(),m=a.front().size(),r=0;
    for(int c=0;c<m && r<n;++c){
        int j=r;
        while(j<n && !mod(a[j][c])) ++j;
        if(j==n) continue;
        std::swap(a[j],a[r]);
        int t=inverse(mod(a[r][c]));
        for(int i=c;i<m;++i) a[r][i]=t*mod(a[r][i])%p;
        // At most 2047 updates, each bounded by 1008^2.
        for(int i=r+1;i<n;++i){
            int t=mod(a[i][c]);
            if(t) for(int k=c;k<m;++k) a[i][k]-=t*a[r][k];
        }
        ++r;
    }
    return r;
}
int main(){
    make_series();
    std::string line;
    std::getline(std::cin,line);
    std::getline(std::cin,line);
    int count=0;
    std::cout<<"prime 1009, nine power-basis coordinates\n";
    while(std::getline(std::cin,line) && line.substr(0,4)!="PASS"){
        int d,e,b,r,l;
        std::string low,high,stairs;
        std::istringstream input(line);
        assert(input>>low>>high>>d>>e>>stairs>>b>>r>>l);
        assert(0<d && d<=136 && 0<=e && e<=4);
        auto first=basis(d), second=basis(e);
        int width=first.size()*l;
        assert(l==(e ? int(second.size()):2) && b+l<2048 && width<2048);
        Matrix a;
        std::replace(stairs.begin(),stairs.end(),',',' ');
        std::istringstream u(stairs);
        int n,j=0;
        while(u>>n){
            assert(0<n && n<N && j<6);
            for(int i=0;i<n;++i){
                int start=a.size();
                a.resize(start+9,Row(width));
                int col=0;
                for(auto z:first) for(int k=0;k<l;++k){
                    R y=e ? coeff(second[k],e,j):(k ? alpha:R(1));
                    R val=coeff(z,d,i)*y;
                    for(int h=0;h<9;++h) a[start+h][col]=val.v[h];
                    ++col;
                }
            }
            ++j;
        }
        assert(int(a.size())==b);
        if(r<b) assert(rank(a)==r);
        for(int k=0;k<l;++k){
            Row v(width);
            int pos=k;
            for(auto mon:first){
                int y=1;
                for(int j=0;j<mon.second;++j) y=2*y%p;
                v[pos]=y;
                pos+=l;
            }
            a.push_back(std::move(v));
        }
        int aug=rank(std::move(a));
        assert(aug==r+l);
        std::cout<<low<<" "<<high<<" "<<aug<<std::endl;
        ++count;
    }
    assert(count==37);
    std::cout<<"PASS 37 augmented ranks\n";
}
