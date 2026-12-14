import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Tactic.LinearCombination
import Mathlib.Algebra.Group.Int.Units
import Mathlib.Data.Rat.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.RingTheory.Coprime.Lemmas

namespace Erdos686.Projection

-- A collision under two distinct quadratic projections means equality.
theorem no_double_collision {K : Type} [Field K] (u v x y a b : K)
    (hab : a ≠ b)
    (h1 : u + v^2 + a*v = x + y^2 + a*y)
    (h2 : u + v^2 + b*v = x + y^2 + b*y) :
    u = x ∧ v = y := by
  have h : (a-b)*(v-y) = 0 := by
    linear_combination h1 - h2
  have hy : v = y := sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_left (sub_ne_zero.mpr hab))
  subst v
  simp at h1
  exact ⟨h1, rfl⟩

-- Clear denominators in X = T - Y^2 - bY with Y = r/s.
def entry (s r T b i : ℤ) : ℤ := s^2*T-r^2-b*r*s+i*s^2

theorem entry_coprime (s r T b i : ℤ) (h : IsCoprime s r) :
    IsCoprime s (entry s r T b i) := by
  have hh := (h.mul_right h).neg_right.add_mul_left_right (s*T-b*r+i*s)
  convert hh using 1
  unfold entry
  ring

def block (s r T b : ℤ) : ℕ → ℤ
| 0 => 1
| k+1 => block s r T b k * entry s r T b (k+1)

theorem block_coprime (s r T b : ℤ) (h : IsCoprime s r) (k : ℕ) :
    IsCoprime s (block s r T b k) := by
  induction k with
  | zero => exact isCoprime_one_right
  | succ k ih => exact ih.mul_right (entry_coprime _ _ _ _ _ h)

theorem integral_lift (s r T b z : ℤ) (k : ℕ) (hs : 0 < s)
    (h : IsCoprime s r) (hk : 0 < k)
    (eq : block s r T b k = 4*s^k*z) : s = 1 := by
  have hd : s ∣ block s r T b k := by
    rw [eq]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (dvd_pow_self s hk.ne') 4) z
  have hu := Int.isUnit_iff.mp ((block_coprime s r T b h k).isUnit_of_dvd hd)
  omega

theorem sign_normalize (k x y : ℤ)
    (hg : k ≤ |x-y|) (hr : k ≤ |x+y+k+1|) :
    (k ≤ |(-k-1-x)-(-k-1-y)| ∧ k ≤ |(-k-1-x)+(-k-1-y)+k+1|)
    ∧ (k ≤ |(-k-1-x)-y| ∧ k ≤ |(-k-1-x)+y+k+1|) := by
  rw [show -k-1-x-(-k-1-y) = -(x-y) by ring,
      show -k-1-x+(-k-1-y)+k+1 = -(x+y+k+1) by ring,
      show -k-1-x-y = -(x+y+k+1) by ring,
      show -k-1-x+y+k+1 = -(x-y) by ring, abs_neg, abs_neg]
  exact ⟨⟨hg,hr⟩,⟨hr,hg⟩⟩

theorem disjoint (k m n : ℤ) (h : n < m) (hg : k ≤ |m-n|) :
    n+k ≤ m := by
  rw [abs_of_pos (sub_pos.mpr h)] at hg
  omega

theorem split_at_successor (k : ℤ) : 16*k^2+9-5^2 = (k+1)*(16*k-16) := by ring

#print axioms no_double_collision
#print axioms entry_coprime
#print axioms block_coprime
#print axioms integral_lift
#print axioms sign_normalize
#print axioms disjoint
#print axioms split_at_successor
end Erdos686.Projection
namespace Erdos686.Projection
open Polynomial

-- The four residues need not be distinct. A common multiple has
-- a degree-four divisor as soon as all four factors are retained.
theorem four_factors {K : Type} [Field K] (a b c d : K) (H : K[X])
    (ha : H.eval a = 0) (hb : H.eval b = 0)
    (hc : H.eval c = 0) (hd : H.eval d = 0) :
    (X-C a)*(X-C b)*(X-C c)*(X-C d) ∣ H^4 := by
  have h1 : X-C a ∣ H := dvd_iff_isRoot.mpr ha
  have h2 : X-C b ∣ H := dvd_iff_isRoot.mpr hb
  have h3 : X-C c ∣ H := dvd_iff_isRoot.mpr hc
  have h4 : X-C d ∣ H := dvd_iff_isRoot.mpr hd
  rw [show H^4 = H*H*H*H by ring]
  exact mul_dvd_mul (mul_dvd_mul (mul_dvd_mul h1 h2) h3) h4

theorem quartic_test {K : Type} [Field K] [GCDMonoid K[X]] (a b c d : K) (H E : K[X])
    (ha : H.eval a = 0) (hb : H.eval b = 0)
    (hc : H.eval c = 0) (hd : H.eval d = 0)
    (hE : (X-C a)*(X-C b)*(X-C c)*(X-C d) ∣ E)
    (hnz : gcd E (H^4) ≠ 0)
    (test : (gcd E (H^4)).natDegree < 4) : False := by
  have h := natDegree_le_of_dvd
    (dvd_gcd hE (four_factors a b c d H ha hb hc hd)) hnz
  have hh : ((X-C a)*(X-C b)*(X-C c)*(X-C d)).natDegree = 4 := by
    have hab := mul_ne_zero (X_sub_C_ne_zero a) (X_sub_C_ne_zero b)
    have habc := mul_ne_zero hab (X_sub_C_ne_zero c)
    rw [natDegree_mul habc (X_sub_C_ne_zero d), natDegree_mul hab (X_sub_C_ne_zero c),
        natDegree_mul (X_sub_C_ne_zero a) (X_sub_C_ne_zero b),
        natDegree_X_sub_C, natDegree_X_sub_C, natDegree_X_sub_C, natDegree_X_sub_C]
  rw [hh] at h
  exact (not_le.mpr test) h

theorem projected_image (c b x y : ℤ) :
    4*(x+y^2+b*y) =
    (2*y+c)^2+c^2-2*b*c-2*c+2*(2*x+c)+2*(b-c)*(2*y+c) := by ring

#print axioms four_factors
#print axioms quartic_test
#print axioms projected_image
end Erdos686.Projection
