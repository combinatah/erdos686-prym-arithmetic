/* Exact length-nine certificates, C11 and GMP, 64-bit limbs.
   The search routine uses the private GMP 6.x hgcd ABI. No claimed
   bound depends on the accuracy or optimality of its output.
   Compile locally with a suitable static libgmp.a, as in README.md. */
#include <assert.h>
#include <stdio.h>
#include <gmp.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>
#ifdef NDEBUG
#error "Checks must be enabled"
#endif
_Static_assert(sizeof(long) >= 8 && GMP_NUMB_BITS == 64, "Requires LP64 and 64-bit limbs");

static void mul_scaled(mpz_t z,const mpz_t x,const mpz_t y,long n){
    mpz_mul(z,x,y);
    mpz_tdiv_q_2exp(z,z,n);
}

/* Untrusted seed and inverse ninth root iteration at increasing precisions. */
static void inverse(mpz_t r,long n){
    if(n<=80){
        mpz_t tmp;
        mpz_init(tmp);
        mpz_setbit(tmp,9*n-2);
        mpz_root(r,tmp,9);
        mpz_clear(tmp);
        return;
    }
    long m=n/2+24;
    inverse(r,m);
    mpz_t v,h;
    mpz_inits(v,h,NULL);
    mpz_mul_2exp(r,r,n-m);
    mul_scaled(v,r,r,n);
    mul_scaled(v,v,v,n);
    mul_scaled(v,v,v,n);
    mul_scaled(v,v,r,n);
    mpz_mul_2exp(v,v,2);
    mpz_setbit(h,n+3); mpz_setbit(h,n+1);
    mpz_sub(h,h,v);
    mul_scaled(r,r,h,n);
    mpz_tdiv_q_ui(r,r,9);
    mpz_clears(v,h,NULL);
}

static void propose_root(mpz_t R,long n){
    mpz_t r;
    mpz_init(r);
    long t=n+32;
    inverse(r,t);
    mul_scaled(R,r,r,t);
    mul_scaled(R,R,R,t);
    mul_scaled(R,R,R,t);
    mpz_tdiv_q_2exp(R,R,30);
    mpz_clear(r);
}

/* Compute a lower bound for x^9 / 2^(8n), with absolute error <255
   for 0<x<2*2^n. Eight successive multiplications, each rounded down. */
static void lower_power(mpz_t out,const mpz_t x,long n){
    assert(mpz_cmp_ui(x,0)>0 && mpz_sizeinbase(x,2)<=(size_t)(n+1));
    mpz_set(out,x);
    for(int i=2;i<=9;i++) mul_scaled(out,out,x,n);
}
static void check_root(const mpz_t R,long n){
    mpz_t x,z,T;
    mpz_inits(x,z,T,NULL);
    mpz_setbit(T,n+2);
    mpz_sub_ui(x,R,256);
    lower_power(z,x,n);
    mpz_add_ui(z,z,256);
    assert(mpz_cmp(z,T)<0);
    mpz_add_ui(x,R,256);
    lower_power(z,x,n);
    assert(mpz_cmp(z,T)>0);
    mpz_clears(x,z,T,NULL);
}

/* Candidate generation. These declarations describe the GMP hgcd
   matrix layout, see GMP gmp-impl.h and mpn/generic/hgcd_matrix.c. */
struct block {mp_size_t capacity,used; mp_ptr row[2][2];};
extern mp_size_t __gmpn_hgcd_itch(mp_size_t);
extern void __gmpn_hgcd_matrix_init(struct block *,mp_size_t,mp_ptr);
extern mp_size_t __gmpn_hgcd(mp_ptr,mp_ptr,mp_size_t,struct block *,mp_ptr);
static void propose_rows(mpz_t a,mpz_t b,mpz_t c,mpz_t d,const mpz_t R,long s){
    mpz_t U,V;
    mpz_inits(U,V,NULL);
    mpz_set(U,R);
    mpz_setbit(V,s);
    mp_size_t n=(mp_size_t)mpz_size(U);
    assert(n>5 && mpz_size(V)==(size_t)n);
    struct block M;
    mp_ptr mm=calloc(4*((n+1)/2+1),sizeof(mp_limb_t));
    mp_ptr scratch=calloc(__gmpn_hgcd_itch(n)+100,sizeof(mp_limb_t));
    assert(mm && scratch);
    __gmpn_hgcd_matrix_init(&M,n,mm);
    mp_size_t nn=__gmpn_hgcd(mpz_limbs_modify(U,n+1),mpz_limbs_modify(V,n+1),n,&M,scratch);
    assert(nn>0 && nn<=n && M.used>0 && M.used<=M.capacity);
    mpz_limbs_finish(U,nn);
    mpz_limbs_finish(V,nn);
    mpz_clears(U,V,NULL);
    free(scratch);
    mpz_import(a,M.used,-1,sizeof(mp_limb_t),0,0,M.row[0][0]);
    mpz_import(b,M.used,-1,sizeof(mp_limb_t),0,0,M.row[1][0]);
    mpz_import(c,M.used,-1,sizeof(mp_limb_t),0,0,M.row[0][1]);
    mpz_import(d,M.used,-1,sizeof(mp_limb_t),0,0,M.row[1][1]);
    free(mm);
}

/* Public mpz API only for verification. */
static void check_rows(FILE *log,const mpz_t R,long s,long m,const mpz_t a,const mpz_t b,
                       const mpz_t c,const mpz_t d){
    mpz_t X,Y;
    mpz_inits(X,Y,NULL);
    mpz_mul(X,a,d);
    mpz_mul(Y,b,c);
    mpz_sub(X,X,Y);
    assert(mpz_cmp_ui(X,1)==0);
    assert(mpz_cmp_ui(b,0)>0);
    long bits=(long)mpz_sizeinbase(b,2);
    assert(bits>=m-255 && bits<=m+256);
    mpz_mul(X,b,R);
    mpz_mul_2exp(Y,a,s);
    mpz_sub(X,X,Y);
    mpz_abs(X,X);
    mpz_mul_2exp(Y,b,8);
    mpz_add(X,X,Y);
    long err=(long)mpz_sizeinbase(X,2)-s;
    assert(err<=256-m);
    fprintf(log,"%ld %ld %ld %016lx\n",m,bits,err,mpz_get_ui(b));
    fflush(log);
    mpz_clears(X,Y,NULL);
}
int main(int argc,char **argv){
    long cap=16777216;
    int emit=(argc==2 && strcmp(argv[1],"--emit")==0);
    FILE *log=emit ? stderr : stdout;
    if(emit) { /* stdout is reserved for the raw stream. */ }
    else if(argc==2 && strcmp(argv[1],"--quick")==0) cap=1200000;
    else if(argc!=1) return 2;
    long l=1048576;
    fprintf(log,"lower upper rho/1000 m bits_b err_exp low64_b\n");
    while(l<cap){
        long k=889;
        while(k<1000 && l*(9*k-8000)*(9*k-8000)<=675L*k*648000L) ++k;
        assert(k<1000 && 9*k>8000);
        /* l*(k/8000-1/9)^2 > 675*k/8000. */
        assert(l*(9*k-8000)*(9*k-8000)>675L*k*648000L);
        long h=((2000-k)*l-800000)/k;
        if(h>cap) h=cap;
        assert(h>l);
        long m=((2000-k)*l+k*h)/2000;
        assert(1000*m-k*h>=399000 && (2000-k)*l-1000*m>=399000);
        long s=2*m+192;
        mpz_t R,a,b,c,d;
        mpz_inits(R,a,b,c,d,NULL);
        propose_root(R,s);
        check_root(R,s);
        propose_rows(a,b,c,d,R,s);
        fprintf(log,"%ld %ld %ld ",l,h,k);
        check_rows(log,R,s,m,a,b,c,d);
        if(emit){
            printf("%ld %ld %ld %ld\n",l,h,k,m);
            assert(mpz_out_raw(stdout,a)>0 && mpz_out_raw(stdout,b)>0);
            assert(fflush(stdout)==0);
        }
        mpz_clears(R,a,b,c,d,NULL);
        l=h;
    }
    fprintf(log,"PASS through y=2^%ld\n",cap);
    return 0;
}
