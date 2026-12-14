import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
Algebraic steps for the four-point determinant and Runge rounding arguments.
The coefficient estimates, divided differences, and existence of the relevant
analytic functions are supplied by the manuscript.
-/
noncomputable section
namespace Erdos686.Gap

def m1 (u : ℝ) := (1-u)/3
def m2 (u : ℝ) := (1-u)*(3-7*u)/15
def m3 (u : ℝ) := (1-u)*(3-18*u+31*u^2)/21
def b (u t : ℝ) :=
  -t*(m1 u)^2/4 - (m1 u)^2*(1-t) + m2 u*(2-t)/2
def c (u t : ℝ) :=
  -t*m1 u*b u t/2 - t^2*(m1 u)^3/12
  - m1 u*(1-t)*(b u t+3*t*(m1 u)^2/4)
  - m2 u*(1-t)^2*m1 u + m3 u*(1+(1-t)+(1-t)^2)/3

theorem jet_identity (u t : ℝ) :
    42525 * (2*(b u t)^2 - m1 u*c u t) =
    (1-u)^2 * ((1-t)*(12+1524*u-6288*u^2) +
                 t^2*(-17+781*u-2852*u^2)) := by
  unfold c b m1 m2 m3
  ring

theorem jet_lower (u t : ℝ) (hu : 0 ≤ u) (hu' : u ≤ 1/49)
    (ht : 0 ≤ t) (ht' : t ≤ 1/3) :
    4/100000 < m1 u * (2*b u t^2 - m1 u*c u t) := by
  have h1 : 12 ≤ 12+1524*u-6288*u^2 := by
    nlinarith [mul_nonneg hu (sub_nonneg.mpr hu')]
  have h2 : -17 ≤ -17+781*u-2852*u^2 := by
    nlinarith [mul_nonneg hu (sub_nonneg.mpr hu')]
  have h3 : 8 ≤ (1-t)*(12+1524*u-6288*u^2) := by
    nlinarith [mul_nonneg (sub_nonneg.mpr ht') (sub_nonneg.mpr h1)]
  have h4 : -(17/9) ≤ t^2*(-17+781*u-2852*u^2) := by
    nlinarith [mul_nonneg (sq_nonneg t) (sub_nonneg.mpr h2)]
  have hs : (48/49 : ℝ)^2 ≤ (1-u)^2 := by nlinarith
  have h5 : (48/49 : ℝ)^2 * (8 + -(17/9)) ≤
      42525 * (2*b u t^2 - m1 u*c u t) := by
    rw [jet_identity]
    exact mul_le_mul hs (add_le_add h3 h4) (by norm_num) (sq_nonneg _)
  have ha : 16/49 ≤ m1 u := by unfold m1; linarith
  have hd : 13/100000 < 2*b u t^2 - m1 u*c u t := by linarith
  nlinarith [mul_nonneg (sub_nonneg.mpr ha) (sub_nonneg.mpr hd.le)]

-- The last three rows after the first row is subtracted. Each x_i is
-- z_i-z_0, each t_i is z_i-z_1, and s is z_3-z_2.
def det3 (x a b' y c' d z e f : ℝ) :=
  x*(c'*f-d*e) - a*(y*f-d*z) + b'*(y*e-c'*z)

theorem newton_det (x y z t u s a₁ a₂ a₃ b₁ b₂ b₃ : ℝ) :
    det3 x (x*a₁) (x*b₁)
      y (y*(a₁+t*a₂)) (y*(b₁+t*b₂))
      z (z*(a₁+u*(a₂+s*a₃))) (z*(b₁+u*(b₂+s*b₃))) =
    x*y*z*t*u*s*(a₂*b₃-a₃*b₂) := by
  unfold det3
  ring

theorem nonzero_minor (a b' c' e : ℝ)
    (h0 : 4/100000 < a * (2*b'^2 - a*c'))
    (he : |e| < 24/1000000) :
    0 < b'*(2*a*b') - c'*a^2 + e := by
  linarith [(abs_lt.mp he).1]

theorem spacing (k x y z : ℝ)
    (hd : 64*300*x^4*y^2 < k^7*z^2) :
    (128*x^2*y)^2 < k^7*z^2 := by
  nlinarith [sq_nonneg (x^2*y)]

theorem curved (B₀ B₁ B₂ a b' : ℝ)
    (ha : 0 ≤ a) (ha' : a ≤ 1/3) (hb : 8/100 ≤ b')
    (h0 : 1 ≤ B₀) (h0' : B₀ ≤ 1004/1000)
    (h1 : 97/100 ≤ B₁) (h2 : B₂ ≤ 104/100) :
    4/100 < B₁*(a*B₁ + b'*B₀) - B₂*(a*B₀) := by
  have h01 : 97/100 ≤ B₀*B₁ := by nlinarith
  have h02 : B₀*B₂ ≤ 1004/1000*(104/100) := by
    exact mul_le_mul_of_nonneg_left h2 (by linarith) |>.trans
      (mul_le_mul_of_nonneg_right h0' (by norm_num))
  have h3 : -(105/1000) ≤ B₁^2 - B₀*B₂ := by nlinarith
  have h4 := mul_le_mul_of_nonneg_left h3 ha
  have h5 := mul_le_mul hb h01 (by norm_num : (0:ℝ) ≤ 97/100)
    (by linarith : 0 ≤ b')
  nlinarith

theorem only_integer (a b' : ℤ) (x : ℝ)
    (ha : |(a:ℝ) - x| < 1/2) (hb : |(b':ℝ) - x| < 1/2) : a = b' := by
  have h1 : (a:ℝ) < (b':ℝ) + 1 := by
    linarith [(abs_lt.mp ha).2, (abs_lt.mp hb).1]
  have h2 : (b':ℝ) < (a:ℝ) + 1 := by
    linarith [(abs_lt.mp hb).2, (abs_lt.mp ha).1]
  have h3 : a < b' + 1 := by exact_mod_cast h1
  have h4 : b' < a + 1 := by exact_mod_cast h2
  omega

theorem rounded_line (C z Q E : ℝ) (hQ : 1 ≤ Q) (hC : 0 ≤ C)
    (hc : C ≤ Q^3) (hz : 0 ≤ z) (hz' : z*Q^2 ≤ 1/256)
    (hE : |E| *Q ≤ 2*C*z + 1024*Q^2*C*z^2) : |E| < 1/16 := by
  have hQ' : 0 < Q := by linarith
  have ha : C*z ≤ Q*(1/256) := by
    nlinarith [mul_le_mul_of_nonneg_right hc hz, mul_le_mul_of_nonneg_left hz' hQ'.le]
  have hprod := mul_le_mul hz' ha (by positivity : 0 ≤ C*z) (by norm_num : (0:ℝ) ≤ 1/256)
  apply lt_of_mul_lt_mul_right _ hQ'.le
  nlinarith

theorem divisor_line (X Y D p q : ℤ) (ν : ℕ) :
    Y^ν*D ∣ q*(X*Y^ν*D)-p*(Y*Y^ν*D) := by
  exact ⟨q*X-p*Y, by ring⟩

-- Integral change of coordinates. i = d*(q_prev*X-p_prev*Y).
theorem unimodular (p q u v X Y d : ℤ)
    (hd : d*(p*v-u*q)=1) :
    d*(v*X-u*Y)*p + d*(p*Y-q*X)*u = X ∧
    d*(v*X-u*Y)*q + d*(p*Y-q*X)*v = Y := by
  constructor
  · calc
      _ = d*(p*v-u*q)*X := by ring
      _ = X := by rw [hd, one_mul]
  · calc
      _ = d*(p*v-u*q)*Y := by ring
      _ = Y := by rw [hd, one_mul]

theorem signed_box (i s h v q j k : ℤ) (hq : 0 < q) (hj : 1 ≤ j)
    (hY : 0 < i*q+s*v)
    (hu : (2*j-1)*(i*q+s*v) < 2*k*q)
    (hl : (h-2)*q < s*v) (hr : s*v < (h+2)*q) :
    -h-1 ≤ i ∧ i ≤ 2*k/(2*j-1)-h+2 := by
  have hp : 0 < 2*j-1 := by omega
  have hx : 0 < i+h+2 := by
    by_contra! hh
    nlinarith [mul_nonpos_of_nonpos_of_nonneg hh hq.le]
  have hy : (i+h-2)*(2*j-1) ≤ 2*k := by
    apply le_of_mul_le_mul_right _ hq
    nlinarith [mul_lt_mul_of_pos_right hl hp]
  have hz := (Int.le_ediv_iff_mul_le hp).mpr hy
  omega

theorem grid_rounding (q v f s h H : ℤ) (hq : 0 < q) (hH : 0 < H)
    (hf : 0 ≤ H*v-f*q) (hf' : H*v-f*q < q)
    (hs : -H < s) (hs' : s < H)
    (hh : -H < s*f-h*H) (hh' : s*f-h*H < H) :
    (h-2)*q < s*v ∧ s*v < (h+2)*q := by
  have h1 := mul_le_mul_of_nonneg_right hs.le hf
  have h2 := mul_le_mul_of_nonneg_right hs'.le hf
  have h3 := mul_lt_mul_of_pos_left hf' hH
  have h4 := mul_lt_mul_of_pos_right hh hq
  have h5 := mul_lt_mul_of_pos_right hh' hq
  constructor
  · apply lt_of_mul_lt_mul_left _ hH.le
    nlinarith
  · apply lt_of_mul_lt_mul_left _ hH.le
    nlinarith

#print axioms unimodular
#print axioms signed_box
#print axioms grid_rounding

#print axioms jet_identity
#print axioms jet_lower
#print axioms newton_det
#print axioms nonzero_minor
#print axioms spacing
#print axioms curved
#print axioms only_integer
#print axioms rounded_line
#print axioms divisor_line

end Erdos686.Gap
