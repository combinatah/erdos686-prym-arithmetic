// C++17 with signed 128-bit integers. Read the 35 coefficients of F_0.
#include <iostream>
#include <numeric>
#include <cassert>
#include <cstdlib>
using Z = long long;
using Wide = __int128;
constexpr Z H = 120;

void emit(Z x,Z y,Z z,Z w){
    if(std::abs(w)>256*H || std::gcd(std::gcd(x,y),std::gcd(z,w))!=1) return;
    std::cout<<x<<" "<<y<<" "<<z<<" "<<w<<"\n";
}

int main(){
    Z form[5][5][5]={};
    for(int i=0;i<=4;++i) for(int j=0;j<=4-i;++j) for(int k=0;k<=4-i-j;++k){
        Z c;
        if(!(std::cin>>c) || std::abs(c)>120000 || (4-i-j-k>2 && c)) return 2;
        form[i][j][k]=c;
    }
    emit(0,0,0,1);
    // Canonical sign: the first nonzero coordinate is positive.
    for(Z x=0;x<=H;++x) for(Z y=x?-2*H:0;y<=2*H;++y){
        Z X[]={1,x,x*x,x*x*x,x*x*x*x},Y[]={1,y,y*y,y*y*y,y*y*y*y};
        Z coeff[3][5]={};
        for(int i=0;i<=4;++i) for(int j=0;j<=4-i;++j) for(int k=0;k<=4-i-j;++k){
            Z c=form[i][j][k];
            if(c) coeff[4-i-j-k][k]+=c*X[i]*Y[j];
        }
        for(Z z=(x||y)?-2*H:1;z<=2*H;++z){
            Z a[3]={};
            for(int i=0;i<=2;++i) for(int j=4-i;j>=0;--j) a[i]=a[i]*z+coeff[i][j];
            auto [A,B,C]=a;
            if(!C){
                if(!B){if(!A) return 3;continue;}
                if(A%B==0)emit(x,y,z,-A/B);
                continue;
            }
            Wide D=Wide(B)*B-4*Wide(A)*C;
            if(D<0)continue;
            Z lo=0,hi=Z(1)<<57;
            if(Wide(hi)*hi<=D) return 4;
            while(hi-lo>1){
                Z mid=(hi+lo)/2;
                if(Wide(mid)*mid<=D)lo=mid;
                else hi=mid;
            }
            if(Wide(lo)*lo!=D)continue;
            if((-B+lo)%(2*C)==0)emit(x,y,z,(-B+lo)/(2*C));
            if(lo && (-B-lo)%(2*C)==0)emit(x,y,z,(-B-lo)/(2*C));
        }
    }
}
