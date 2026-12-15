#pragma once
// Use the standard GMP header when available. This fallback declares just
// the C integer ABI on 64-bit systems that ship the static library alone.
#if __has_include(<gmp.h>) && !defined(USE_MINIMAL_GMP)
#include <gmp.h>
#else
static_assert(sizeof(unsigned long)==8 && sizeof(int)==4);
extern "C" {
struct gmp_integer { int alloc, size; unsigned long *limbs; };
using mpz_t=gmp_integer[1];
using Zp=gmp_integer*;
using Zs=const gmp_integer*;
void __gmpz_init(Zp);
void __gmpz_clear(Zp);
void __gmpz_set(Zp,Zs);
void __gmpz_set_si(Zp,long);
int __gmpz_set_str(Zp,const char*,int);
void __gmpz_swap(Zp,Zp);
void __gmpz_add(Zp,Zs,Zs);
void __gmpz_addmul(Zp,Zs,Zs);
void __gmpz_sub(Zp,Zs,Zs);
void __gmpz_mul(Zp,Zs,Zs);
void __gmpz_mul_si(Zp,Zs,long);
void __gmpz_mul_2exp(Zp,Zs,unsigned long);
void __gmpz_fdiv_q_2exp(Zp,Zs,unsigned long);
void __gmpz_fdiv_r_2exp(Zp,Zs,unsigned long);
void __gmpz_fdiv_q(Zp,Zs,Zs);
unsigned long __gmpz_fdiv_q_ui(Zp,Zs,unsigned long);
void __gmpz_abs(Zp,Zs);
void __gmpz_neg(Zp,Zs);
int __gmpz_cmp(Zs,Zs);
double __gmpz_get_d(Zs);
size_t __gmpz_sizeinbase(Zs,int);
char* __gmpz_get_str(char*,int,Zs);
}
#define mpz_init __gmpz_init
#define mpz_clear __gmpz_clear
#define mpz_set __gmpz_set
#define mpz_set_si __gmpz_set_si
#define mpz_set_str __gmpz_set_str
#define mpz_swap __gmpz_swap
#define mpz_add __gmpz_add
#define mpz_addmul __gmpz_addmul
#define mpz_sub __gmpz_sub
#define mpz_mul __gmpz_mul
#define mpz_mul_si __gmpz_mul_si
#define mpz_mul_2exp __gmpz_mul_2exp
#define mpz_fdiv_q_2exp __gmpz_fdiv_q_2exp
#define mpz_fdiv_r_2exp __gmpz_fdiv_r_2exp
#define mpz_fdiv_q __gmpz_fdiv_q
#define mpz_fdiv_q_ui __gmpz_fdiv_q_ui
#define mpz_abs __gmpz_abs
#define mpz_neg __gmpz_neg
#define mpz_cmp __gmpz_cmp
#define mpz_get_d __gmpz_get_d
#define mpz_sizeinbase __gmpz_sizeinbase
#define mpz_get_str __gmpz_get_str
#endif
