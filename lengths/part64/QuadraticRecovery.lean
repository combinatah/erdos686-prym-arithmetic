import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/- Selected algebraic implications used in Part LXIV. -/
namespace Erdos686.QuadraticRecovery

theorem even_residue (a b c x y : ℤ) :
    2*a*((2*x+1)-(2*y+1))^2 + 4*b*((2*x+1)-(2*y+1))*(2*y+1)
      + c*(2*y+1)^2 - c =
    8*(a*(x-y)^2 + b*(x-y)*(2*y+1)) + 4*c*(y*(y+1)) := by
  ring

theorem even_modulus (a b c x y : ℤ) :
    8 ∣ 2*a*((2*x+1)-(2*y+1))^2 + 4*b*((2*x+1)-(2*y+1))*(2*y+1)
      + c*(2*y+1)^2 - c := by
  rw [even_residue]
  have hy : 2 ∣ y*(y+1) := by
    have hh : 2 ∣ y ∨ 2 ∣ (y+1) := by omega
    rcases hh with h | h
    · exact dvd_mul_of_dvd_left h _
    · exact dvd_mul_of_dvd_right h _
  obtain ⟨q,h⟩ := hy
  rw [h]
  exact ⟨a*(x-y)^2+b*(x-y)*(2*y+1)+c*q, by ring⟩

theorem odd_modulus (a b c x y : ℤ) :
    4 ∣ a*(2*x-2*y)^2 + b*(2*x-2*y)*(2*y)+c*(2*y)^2 :=
  ⟨a*(x-y)^2+b*(x-y)*y+c*y^2, by ring⟩

variable {F : Type*} [Field F]

theorem phase (a b c l : F) (hl : l ≠ 0) :
    (l-1/l)*(2*a*l+b) =
      2*(a*l^2+b*l+c)-2*(a+c)-b*(l+1/l) := by
  field_simp
  ring

theorem expansion (a b c l e w C D : F) :
    w*(a*((l-e)-1)^2+b*((l-e)-1)+c) =
      w*(a*(l-1)^2+b*(l-1)+c)-C*(2*a*(l-1)+b)
      + (a*C^2-D*(2*a*(l-1)+b))/w
      + a*(w*e^2-C^2/w) - (2*a*(l-1)+b)*(w*e-C-D/w) := by
  simp only [div_eq_mul_inv]
  ring

variable [LinearOrder F] [IsStrictOrderedRing F]

theorem obstruction (q phase bound residue modulus : F)
    (hi : q+phase ≤ bound) (lo : -bound ≤ q+phase)
    (hq : ∃ i : ℤ, q=residue+modulus*i)
    (gap : ∀ i : ℤ, bound < -(residue+modulus*i+phase) ∨
                        bound < residue+modulus*i+phase) : False := by
  obtain ⟨i, rfl⟩ := hq
  rcases gap i with a|a <;> linarith

theorem short_row (R A J k N : F)
    (hr : 0 ≤ R) (ha : 0 ≤ A) (hk : 1024 ≤ k)
    (hn : k^2 ≤ N) (hj : k^3*J ≤ 10*R+5/2*k^2*A) :
    R*N^2+k^4*(A+k*J) ≤ (101/100)*R*N^2+4*k^4*A := by
  have H : 1000*k^2 ≤ N^2 := by
    have h : 1000 ≤ k^2 := by nlinarith
    nlinarith [mul_nonneg (sub_nonneg.mpr hn) (show 0 ≤ N+k^2 by nlinarith),
      mul_nonneg (sub_nonneg.mpr h) (sq_nonneg k)]
  have r := mul_nonneg hr (sub_nonneg.mpr H)
  have j := mul_le_mul_of_nonneg_left hj (sq_nonneg k)
  have a := mul_nonneg ha (sq_nonneg (k^2))
  linarith

theorem volume_margin :
    (8:F) * (101/100*4*(1/5)/64) < (4/3)*(44/100)^3 := by
  norm_num

theorem cubic_step (s N M : F) (hs : 0 < s) (h : N^3 < M*s^2) :
    (N/s)^3 < M/s := by
  rw [div_pow, div_lt_div_iff₀ (pow_pos hs 3) hs]
  convert mul_lt_mul_of_pos_right h hs using 1
  ring

end Erdos686.QuadraticRecovery
#print axioms Erdos686.QuadraticRecovery.even_modulus
#print axioms Erdos686.QuadraticRecovery.odd_modulus
#print axioms Erdos686.QuadraticRecovery.phase
#print axioms Erdos686.QuadraticRecovery.expansion
#print axioms Erdos686.QuadraticRecovery.obstruction
#print axioms Erdos686.QuadraticRecovery.short_row
#print axioms Erdos686.QuadraticRecovery.volume_margin
#print axioms Erdos686.QuadraticRecovery.cubic_step
