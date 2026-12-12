// g++ -O3 -std=c++17 offsets.cpp -lgmpxx -lgmp -o offsets
#include <gmpxx.h>
#include <algorithm>
#include <iostream>
#include <stdexcept>
#include <vector>
using namespace std;
using Z=mpz_class;
#define check(x) do{if(!(x)){cerr<<k<<" line "<<__LINE__<<endl;return 1;}}while(0)
Z power(Z a, int j){Z r;mpz_pow_ui(r.get_mpz_t(),a.get_mpz_t(),j);return r;}
Z magnitude(const Z& a){return abs(a);}
int main(){
    for(int k=3;k<=1023;k+=2){
        int h=k/2,w=0;
        while((1<<w)<k)++w;
        Z B=Z(1)<<max(1024,4+k*(4+w));
        Z D=Z(1)<<h, M=power(8,h)*power(k,h+1);
        Z H=4*power(64,h)*power(k,k);
        check(144*M*M<B && (H<<80)<B);
        // Central series S(z)^2 = product(1-(2j)^2 z).
        int l=(h+3)/2;
        vector<Z> f(l+1),s(l+1),bin(h+4);
        f[0]=s[0]=bin[0]=1;
        for(int j=1;j<=h;j++)for(int i=l;i>0;i--)f[i]-=4*j*j*f[i-1];
        for(int i=1;i<=l;i++){
            Z v=f[i];
            for(int j=1;j<i;j++)v-=s[j]*s[i-j];
            check(v%2==0);s[i]=v/2;
        }
        for(int j=1;j<=h+3;j++)bin[j]=bin[j-1]*(4*j-2)/j;
        vector<Z> c[3];
        for(int t=0;t<3;t++){
            int r=h+1+t;
            vector<Z> a(r/2+1);
            for(int j=0;j<=r/2;j++)a[j]=(s[j]*bin[r-2*j])<<(4*j);
            for(int x=0;x<k;x+=2){
                Z v=0;
                for(auto& z:a)v=v*(x*x)+z;
                if(r%2)v*=-x;
                Z lead=-2*D*D*v, denom=Z(1)<<(2*r);
                check(lead%denom==0);
                c[t].push_back(magnitude(lead/denom));
            }
        }
        vector<Z> groups[3];
        for(int i=0;i<=h;i++){
            int t=0;while(t<2 && c[t][i]==0)t++;
            check(c[t][i]>0 && h>t);
            groups[t].push_back(c[t][i]);
        }
        for(int t=0;t<=2;t++){
            auto& v=groups[t];
            if(v.empty())continue;
            sort(v.begin(),v.end());
            // alpha = 4^(e/k) enclosed by exact integer powers
            int e=h-t;
            Z q=Z(1)<<80, R=Z(1)<<(80*k+2*e), p;
            mpz_root(p.get_mpz_t(),R.get_mpz_t(),k);
            check(power(p,k)<R && power(p+1,k)>R);
            // |alpha*a - 4*b| > 2^-48 * a for every entry b.
            size_t i=0;
            for(auto& a:v){
                Z lo=(p-(Z(1)<<32))*a, hi=(p+1+(Z(1)<<32))*a;
                while(i<v.size() && 4*q*v[i]<lo)i++;
                check(i==v.size() || 4*q*v[i]>hi);
            }
        }
        cout<<k<<" "<<groups[0].size()<<" "<<groups[1].size()<<" "<<groups[2].size()<<"\n";
    }
}
