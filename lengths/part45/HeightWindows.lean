import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.LinearCombination

/-!
Algebra used in the length-seven proof. The imported mathematical
results and the large-integer certificates remain manuscript inputs.
-/
noncomputable section
namespace Erdos686.HeightWindows

def seven (x : ℝ) := x*(x^2-1)*(x^2-4)*(x^2-9)
def G (w : ℝ) := w^7-42*w^5-44*w^4+465*w^3+900*w^2
def F (t w : ℝ) :=
  (t^7-16)*w^5 - 42*(t^5-16)*w^3 - 44*(t^4-16)*w^2 +
    465*(t^3-16)*w + 900*(t^2-16)

theorem shift (x : ℝ) : seven x ^ 2 = G (x^2-4) := by
  unfold seven G
  ring

theorem transform (t w : ℝ) :
    G (t*w)-16*G w = w^2*F t w := by
  unfold F G
  ring

theorem gradient_at_point :
    G (-4) = 0 ∧ G (-3) = 0 ∧
    (7*(-4:ℝ)^6-210*(-4)^4-176*(-4)^3+1395*(-4)^2+1800*(-4)) = 1296 := by
  unfold G
  norm_num

theorem seventh_diff (r s : ℝ) :
    r^7-s^7 = (r-s)*(r^6+r^5*s+r^4*s^2+r^3*s^3+r^2*s^4+r*s^5+s^6) := by
  ring

theorem determinant (p q a b r : ℝ) :
    b*p-a*q = q*(b*r-a)-b*(q*r-p) := by ring

theorem unit_det (a b c d p q : ℤ)
    (hd : a*d-b*c=1) (h : b*p-a*q=0) :
    q=b*(d*p-c*q) := by
  linear_combination -q*hd-d*h

theorem impossible_denominator (a b c d p q : ℤ)
    (hd : a*d-b*c=1) (h : b*p-a*q=0)
    (hq : 0 < q) (hsmall : q < b) : False := by
  have hc := unit_det a b c d p q hd h
  have hb : 0 < b := by omega
  by_cases h' : d*p-c*q ≤ 0
  · have hx := mul_nonpos_of_nonneg_of_nonpos hb.le h'
    omega
  · have hx := mul_le_mul_of_nonneg_left
      (show 1 ≤ d*p-c*q by omega) hb.le
    omega

-- If x >= r > s >= 0, then (x-s)^2/x >= (r-s)^2/r.
theorem increase (x r s : ℝ) (hs : 0 ≤ s) (hr : s ≤ r) (hx : r ≤ x) :
    x*(r-s)^2 ≤ r*(x-s)^2 := by
  have m : 0 ≤ x*r-s^2 := by
    nlinarith [mul_le_mul hr (hr.trans hx) hs (hs.trans hr)]
  nlinarith [mul_nonneg (sub_nonneg.mpr hx) m]

theorem height_contradiction (x r s : ℝ) (hs : 0 ≤ s)
    (hr : s < r) (hx : r ≤ x) (hbig : 625*r < (r-s)^2)
    (hsmall : (x-s)^2 ≤ 625*x) : False := by
  have h := increase x r s hs hr.le hx
  have h1 := mul_lt_mul_of_pos_left hbig (lt_of_lt_of_le (lt_of_le_of_lt hs hr) hx)
  have h2 := mul_le_mul_of_nonneg_left hsmall (hs.trans hr.le)
  linarith

theorem cutoff (L : ℝ) (h : 268435456 ≤ L) :
    625*(1793/12500:ℝ)*L < (1793/12500*L-L/7)^2 := by
  nlinarith [mul_nonneg (show 0 ≤ L by linarith) (sub_nonneg.mpr h)]

theorem abc_ratio (L Q C R : ℝ) (h : 268435456 ≤ L)
    (hq : Q ≤ 1793/2500*L) (hc : 7*Q ≤ C)
    (hr : R ≤ 17+9*Q-2*L) : 2348791 < C-9/8*R := by
  linarith

theorem band_error (A B : ℝ) (ha : A ≤ 1/128) (hb : B ≤ 40/128) :
    A+B < 1 := by linarith

#print axioms shift
#print axioms transform
#print axioms gradient_at_point
#print axioms seventh_diff
#print axioms determinant
#print axioms unit_det
#print axioms impossible_denominator
#print axioms increase
#print axioms height_contradiction
#print axioms cutoff
#print axioms abc_ratio
#print axioms band_error
end Erdos686.HeightWindows
