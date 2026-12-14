import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

namespace Erdos686.Pivot

theorem top_test (t a y R : ℝ) (ha : 0 < t*a)
    (hy : 2*|y| < t*a) (hb : 2*(t*a) < R) :
    0 < t*a-y ∧ t*a-y < R := by
  have h := abs_le.mp (le_refl |y|)
  constructor <;> linarith

theorem lift_bound (r B C t E N : ℝ)
    (hr : 0 ≤ r)
    (h : B ≤ t*C+N*E) :
    r*B+N*E ≤ t*r*C+(r+1)*N*E := by
  nlinarith [mul_le_mul_of_nonneg_left h hr]

theorem fiber (m q d b h k : ℝ)
    (hq : q*h ≤ m*h-b)
    (hd : d*h ≤ b/16)
    (hm : 64*k*m ≤ b)
    (hcost : 0 ≤ b) :
    m*h-(q*h+4*k*m+d*h+10*k*m+2*k*m) ≥ b/2 := by
  linarith

theorem valuation_step (x y u v g : ℤ)
    (hx : g ∣ x-u) (hy : g ∣ y-v) : g ∣ x*y-u*v := by
  have e : x*y-u*v = (x-u)*y+u*(y-v) := by ring
  rw [e]
  exact dvd_add (dvd_mul_of_dvd_left hx _) (dvd_mul_of_dvd_right hy _)

#print axioms top_test
#print axioms lift_bound
#print axioms fiber
#print axioms valuation_step
end Erdos686.Pivot
