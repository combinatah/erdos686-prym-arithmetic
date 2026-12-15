import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp

/- Algebraic steps in Part LXVII.  This file does not formalize
   the resultant argument or the asymptotic theorem. -/
namespace Erdos686.ParallelLines

theorem threshold_formula (r s : ℤ) :
    (r+s)*(r+s+1) - s*(s+1) - r*(r+1) = 2*r*s := by ring

theorem res_scaling (a b p q : ℤ) (hp : p ≤ a) (hq : q ≤ b) :
    a*q+b*p-p*q ≤ a*b := by
  nlinarith only [mul_nonneg (sub_nonneg.mpr hp) (sub_nonneg.mpr hq)]

theorem difference_charge (r : ℤ) :
    r*r = r*(r-1)+r := by ring

theorem all_shifted_points (t T S a : ℤ)
    (h : 0 ≤ t ∧ t ≤ T+S-2) (ha : 0 ≤ a ∧ a < S) :
    -S ≤ t-a ∧ t-a ≤ T+S ∧ (t-a)+a = t := by omega

theorem high_interval_size (T S : ℤ) (ht : 1 ≤ T) (hs : S ≤ T) :
    (T+S)-(-S)+1 ≤ 4*T := by omega

theorem line_factor (m n i j a b r : ℤ) :
    b*(m+i+r*a)-a*(n+j+r*b) = b*(m+i)-a*(n+j) := by ring

theorem gap_index (m n i j t : ℤ) (h : t = i-j) :
    (m-n+t)-(m+i) = -(n+j) := by rw [h]; ring

theorem sum_index (m n i j t k : ℤ) (h : k+1+t = i+j) :
    m+n+k+1+t = (m+i)+(n+j) := by omega

variable {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]

theorem interpolation_score (k b r x : R) (hb : 0 < b)
    (he : k^2*x = b^2) :
    (r*k^2/b)*x = r*b := by
  field_simp
  nlinarith only [congrArg (fun w => r*w) he]

theorem positive_consumption (tau t f k mass energy : R)
    (ht : 0 < t) (hf : 0 ≤ f) (ha : 0 ≤ tau)
    (hm : tau*t*f ≤ 3*k*mass) (hc : mass^2 ≤ 4*t*energy) :
    tau^2*t*f^2 ≤ 36*k^2*energy := by
  have h1 := mul_self_le_mul_self (mul_nonneg (mul_nonneg ha ht.le) hf) hm
  have h2 := mul_le_mul_of_nonneg_left hc (sq_nonneg (3*k))
  apply le_of_mul_le_mul_left _ ht
  nlinarith only [h1,h2]

theorem energy_loss (A B β : R) (ha : 1 ≤ A) (hb : 0 < β)
    (hd : A-B < β/4) :
    (1-β/2)*A^2 < B^2 := by
  have h1 := mul_lt_mul_of_pos_left hd (show 0 < 2*A by linarith)
  have h2 := mul_nonneg (mul_nonneg hb.le (show 0 ≤ A by linarith))
    (show 0 ≤ A-1 by linarith)
  nlinarith only [h1,h2,sq_nonneg (A-B)]


theorem boundary_width (u x y m : ℤ)
    (hx : -2*m ≤ x ∧ x ≤ 2*m) (hy : -2*m ≤ y ∧ y ≤ 2*m)
    (hc : (u ≤ 0 ∧ 0 < u+x) ∨ (u+x ≤ 0 ∧ 0 < u)) :
    -4*m ≤ u+y ∧ u+y ≤ 4*m := by omega

theorem short_direction (x y h m : ℤ) (hm : 0 < m)
    (hx : -4*m ≤ x ∧ x ≤ 4*m) (hy : -4*m ≤ y ∧ y ≤ 4*m)
    (he : y-x = h*m) : h ≤ 8 := by
  by_contra! hb
  nlinarith [mul_pos (sub_pos.mpr hb) hm]

theorem truncation_contraction (a b d : R) :
    min a d - min b d ≤ max (a-b) 0 := by
  rcases le_total a d with ha | ha <;> rcases le_total b d with hb | hb
  · rw [min_eq_left ha, min_eq_left hb]
    exact le_max_left _ _
  · rw [min_eq_left ha, min_eq_right hb]
    exact le_trans (sub_nonpos.mpr ha) (le_max_right _ _)
  · rw [min_eq_right ha, min_eq_left hb]
    exact le_trans (show d-b ≤ a-b by linarith) (le_max_left _ _)
  · rw [min_eq_right ha, min_eq_right hb, sub_self]
    exact le_max_right _ _

theorem diagonal_ratio (k H N f : R) (hk : 0 < k) (hn : 0 < N)
    (hf : 0 < f) (hsize : k^2 ≤ N*H) :
    k/(N*f) ≤ H/(k*f) := by
  apply (div_le_div_iff₀ (mul_pos hn hf) (mul_pos hk hf)).mpr
  nlinarith only [mul_le_mul_of_nonneg_right hsize hf.le]

#print axioms boundary_width
#print axioms short_direction
#print axioms truncation_contraction
#print axioms diagonal_ratio

#print axioms threshold_formula
#print axioms res_scaling
#print axioms difference_charge
#print axioms all_shifted_points
#print axioms high_interval_size
#print axioms line_factor
#print axioms gap_index
#print axioms sum_index
#print axioms interpolation_score
#print axioms positive_consumption
#print axioms energy_loss
end Erdos686.ParallelLines
