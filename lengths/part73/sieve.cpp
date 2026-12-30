// Part LXXIII. Rank sieve on the projective line over a degree-nine field.
// Compile with g++ -O3 -mavx2 -std=c++17 -fopenmp or cl /O2 /arch:AVX2 /openmp /EHsc /std:c++17.
#include <algorithm>
#include <array>
#include <cassert>
#include <chrono>
#include <cstdio>
#include <cstdlib>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <string>
#include <vector>
#include <immintrin.h>
#include <omp.h>
using namespace std;

int p;
using V=array<int,9>;
using Point=array<uint8_t,8>;
int inv[16];
V times(const V& x,const V& y){
    V z={};
    for(int i=0;i<9;i++)for(int j=0;j<9;j++){
        if(i+j<9)z[i+j]+=x[i]*y[j];
        else z[i+j-9]+=4*x[i]*y[j];
    }
    for(int& i:z)i%=p;
    return z;
}
V invert(const V& x){
    long long n=1;
    for(int j=0;j<9;j++)n*=p;
    V u={1},v=x;
    for(n-=2;n;n/=2){
        if(n%2)u=times(u,v);
        v=times(v,v);
    }
    V t={1};
    assert(times(x,u)==t);
    return u;
}
int deg(const V& a){int j=8;while(j>=0 && !a[j])--j;return j;}
bool coprime(V a,V b){
    int n;
    while((n=deg(b))>0){
        for(int i=deg(a);i>=n;--i){
            int s=(p-a[i])*inv[b[n]]%p;
            for(int j=0;j<=n;j++)a[i-n+j]=(a[i-n+j]+s*b[j])%p;
        }
        swap(a,b);
    }
    return n==0;
}
int power(int r){int a=1;while(r--)a*=p;return a;}
vector<Point> targets(){
    vector<Point> T;
    for(int r=1;r<=4;r++)for(int s=0;s<r;s++)
      for(int b=0;b<power(s);b++){
        V v={};v[s]=1;
        int m=b;
        for(int i=0;i<s;i++){v[i]=m%p;m/=p;}
        V w=invert(v);
        for(int a=0;a<power(r-1);a++){
            V u={};u[r]=1;
            int t=a;
            for(int i=0;i<r;i++)if(i!=s){u[i]=t%p;t/=p;}
            if(!coprime(u,v))continue;
            V y=times(u,w);
            Point P={};
            for(int i=0;i<8;i++)P[i]=uint8_t(y[i+1]);
            T.push_back(P);
        }
    }
    assert(int(T.size())==power(6)+power(4)+power(2)+1);
    return T;
}

constexpr int R=160;
alignas(32) uint8_t tables[16][16][32];
struct Mat{
    int h, rows,cols;
    vector<uint8_t> M;
    void read(const string& name){
        ifstream in(name,ios::binary);
        int H[4]={};
        in.read((char*)H,sizeof(H));
        h=H[1];rows=H[2];cols=H[3];
        assert(in && H[0]==p && rows>=h && cols>=h && rows<=R && cols<=R && h>0);
        M.assign(8*p*rows*R,0);
        for(int i=0;i<8;i++)for(int j=0;j<rows;j++)for(int k=0;k<cols;k++){
            int x=in.get();
            assert(x>=0 && x<p);
            for(int z=1;z<p;z++)M[((i*p+z)*rows+j)*R+k]=uint8_t(x*z%p);
        }
        assert(in.get()==EOF);
    }
};
template<int W> int test(const Mat& m,const Point& v){
    const __m256i P=_mm256_set1_epi8(char(p));
    alignas(32) uint8_t A[R][R];
    const int n=m.rows,h=m.h;
    const uint8_t *src[8];
    for(int i=0;i<8;i++)src[i]=&m.M[(i*p+v[i])*n*R];
    for(int i=0;i<n;i++){
        for(int b=0;b<W;b++){
            const int off=i*R+b*32;
            __m256i u=_mm256_loadu_si256((const __m256i*)(src[0]+off));
            for(int j=1;j<8;j++){
                u=_mm256_add_epi8(u,_mm256_loadu_si256((const __m256i*)(src[j]+off)));
                u=_mm256_min_epu8(u,_mm256_sub_epi8(u,P));
            }
            _mm256_store_si256((__m256i*)&A[i][32*b],u);
        }
    }
    int rank=0;
    for(int j=0;j<m.cols && rank<h;j++){
        int i=rank;
        while(i<n && !A[i][j])i++;
        if(i==n)continue;
        int pi=A[i][j];
        int q=j/32;
        if(i!=rank)for(int b=q;b<W;b++)swap(*(__m256i*)&A[i][32*b],*(__m256i*)&A[rank][32*b]);
        for(int a=rank+1;a<n;a++){
            int val=A[a][j];
            if(!val)continue;
            __m256i table=_mm256_load_si256((const __m256i*)tables[pi][val]);
            for(int b=q;b<W;b++){
                __m256i u=_mm256_load_si256((const __m256i*)&A[a][32*b]);
                __m256i w=_mm256_load_si256((const __m256i*)&A[rank][32*b]);
                u=_mm256_add_epi8(u,_mm256_shuffle_epi8(table,w));
                u=_mm256_min_epu8(u,_mm256_sub_epi8(u,P));
                _mm256_store_si256((__m256i*)&A[a][32*b],u);
            }
        }
        rank++;
    }
    return rank;
}

int main(int argc,char** argv){
    assert(argc>=3);
    p=atoi(argv[1]);
    assert(p==7 || p==13);
    for(int i=1;i<p;i++)for(int j=1;j<p;j++)if(i*j%p==1)inv[i]=j;
    for(int i=1;i<p;i++)for(int j=1;j<p;j++)for(int y=0;y<p;y++)
        tables[i][j][y+16]=tables[i][j][y]=uint8_t((p-j)*inv[i]*y%p);
    auto T=targets();
    cout<<"p "<<p<<" classes "<<T.size()<<endl;
    for(int a=2;a<argc;a++){
        Mat m;
        m.read(argv[a]);
        auto clk=chrono::steady_clock::now();
        vector<int> ranks(T.size());
        int n=int(T.size());
        int (*fn)(const Mat&,const Point&)=m.cols<=32?test<1>:m.cols<=64?test<2>:m.cols<=96?test<3>:m.cols<=128?test<4>:test<5>;
#pragma omp parallel for schedule(static) num_threads(8)
        for(int i=0;i<n;i++)ranks[i]=fn(m,T[i]);
        ofstream out(string(argv[a])+".hits");
        int count=0;
        for(int i=0;i<n;i++)if(ranks[i]<m.h){
            count++;
            out<<ranks[i];
            for(auto x:T[i])out<<" "<<int(x);
            out<<"\n";
        }
        cout<<argv[a]<<" "<<m.h<<" "<<m.rows<<" "<<m.cols<<" hits "<<count<<endl;
        cerr<<argv[a]<<" seconds "<<chrono::duration<double>(chrono::steady_clock::now()-clk).count()<<endl;
    }
}
