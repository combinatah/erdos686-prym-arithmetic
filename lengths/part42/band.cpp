// Independent fixed-point band check for j >= 2. No modular sieve here.
#include <cassert>
#include <cstdint>
#include <iostream>
#ifdef NDEBUG
#error "Checks must stay enabled."
#endif
using Z=__int128;
using I=int64_t;
constexpr I S=I(1)<<32;
int main(){
  int k,B,n;
  if(!(std::cin>>k>>B>>n)) return 2;
  assert((k==4098 || k==4100) && B>0 && B<k && n>0);
  const Z unit=Z(S)*S*S;
  I count=0,near=0;
  for(int l=0;l<n;++l){
    I sign,e,f;
    if(!(std::cin>>sign>>e>>f)) return 2;
    assert((sign==1||sign==-1) && -S<=e && e<=S && 0<=f && f<=S);
    for(I j=2;j<=k;j++){
      const I s=sign*j;
      const I b=(s*f)/S;
      // t=Y/q>=1, t<k/(j-1); |s*v/q-b|<2.
      for(I i=-b;i<=k/(j-1)+2-b;i++){
        I t=i*S+s*f;
        assert(-2*S<=t && t<=(k+4)*S);
        Z u=Z(t)*(Z(t)*e+Z(j)*S*S);
        ++count;
        if((B-2)*unit<=u && u<=(B+3)*unit){
          ++near;
          std::cout<<l<<" "<<i<<" "<<s<<"\n";
        }
      }
    }
  }
  std::cout<<"total "<<count<<" "<<near<<"\n";
}
