/* A second verifier for the local --emit stream. Only the public GMP API.
   Read positive a,b. Check gcd and the full integer ninth powers directly.
   Compile with assertions on. */
#include <stdio.h>
#include <assert.h>
#include <gmp.h>
#ifdef NDEBUG
#error "Checks must be enabled"
#endif
_Static_assert(sizeof(long)>=8, "Requires 64-bit long");
int main(void){
    const long limit=16777216;
    long next=1048576, count=0;
    mpz_t a,b,g,u,v;
    mpz_inits(a,b,g,u,v,NULL);
    puts("lower upper k m bits_b bits_abs_diff slack_bits");
    while(next<limit){
        long l,h,k,m;
        assert(scanf("%ld %ld %ld %ld",&l,&h,&k,&m)==4);
        assert(getchar()=='\n');
        assert(l==next && l<h && h<=limit && 889<=k && k<1000);
        assert(l*(9*k-8000)*(9*k-8000)>675L*648000*k);
        assert(0<m && m<2*limit);
        assert(1000*m>=k*h+399000 && (2000-k)*l>=1000*m+399000);
        assert(mpz_inp_raw(a,stdin)>0 && mpz_inp_raw(b,stdin)>0);
        assert(mpz_cmp_ui(b,0)>0 && mpz_cmp(a,b)>0);
        long bits=(long)mpz_sizeinbase(b,2);
        assert(bits>=m-255 && bits<=m+256);
        mpz_gcd(g,a,b);
        assert(mpz_cmp_ui(g,1)==0);
        mpz_pow_ui(u,a,9);
        mpz_pow_ui(v,b,9);
        mpz_mul_2exp(v,v,2);
        mpz_sub(u,u,v);
        long used=(long)mpz_sizeinbase(u,2);
        /* |a^9-4b^9| < 2^(8(bits-1)+256-m) <= b^8 * 2^(256-m). */
        long slack=8*(bits-1)+256-m-used;
        assert(slack>=0);
        printf("%ld %ld %ld %ld %ld %ld %ld\n",l,h,k,m,bits,used,slack);
        fflush(stdout);
        next=h;
        ++count;
    }
    assert(next==limit && getchar()==EOF && !ferror(stdin));
    printf("PASS %ld bands through y=2^%ld\n",count,next);
    mpz_clears(a,b,g,u,v,NULL);
    return 0;
}
