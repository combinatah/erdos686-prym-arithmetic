import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
Supporting algebra for Part XLIII. The real analytic estimates, the
lattice construction and external Diophantine theorems are paper inputs.
-/
noncomputable section
namespace Erdos686.Quadratics

theorem quadratic_expansion (a b c r l C Y : ℝ) :
    Y^2 * (a*r^2+b*r+c) + C*(2*a*l+b) =
    Y^2 * (a*l^2+b*l+c) - (Y^2*(l-r)-C)*(2*a*l+b)
    + a*(Y*(l-r))^2 := by ring

theorem separation (d e v t s : ℝ) (h : |d+e| ≤ t)
    (h' : |v-e| ≤ s) (h'' : t+s < |v+d|) : False := by
  have ha := abs_le.mp h
  have hb := abs_le.mp h'
  have hc : |v+d| ≤ t+s := by
    apply abs_le.mpr
    constructor <;> linarith
  exact (not_lt.mpr hc) h''

theorem dyadic_test (eps dist H D e : ℝ) (z : ℝ)
    (h' : 0 ≤ D)
    (hz : |z| ≤ e + 5*H) (hy : dist ≤ 44*H + D*|z| + eps)
    (hs : 44*H + D*(e+5*H) + eps < dist) : False := by
  linarith [mul_le_mul_of_nonneg_left hz h']

theorem pair_identity (a b c d H : ℝ) :
    (a*b-c*d)*(a*b+c*d) - H*(a^2+b^2-c^2-d^2) =
      (a^2-H)*(b^2-H)-(c^2-H)*(d^2-H) := by ring

theorem symmetric_jet (u v : ℝ) :
    (u-v)*(3*(u+v)^2+(u-v)^2-12) =
      4*((u^3-3*u)-(v^3-3*v)) ∧
    (u-v)*(u+v)*((u+v)^2+(u-v)^2-8) =
      2*((u^4-4*u^2+2)-(v^4-4*v^2+2)) := by
  constructor <;> ring

theorem main_cancel (A J f g h x y V : ℝ)
    (hv : A*V = f*A^2 + g*A^4*y + h*J^2*x) :
    A*V - f*A^2 - g*A^4*y - h*J^2*x = 0 := by linarith

theorem first_order (A J B K f g h r y V W : ℝ) :
    (A*W + B*V) - f*(2*A*B) - g*(4*A^3*B)*y - h*(2*J*K*r) =
    A*W+B*V-2*f*A*B-4*g*A^3*B*y-2*h*J*K*r := by ring

theorem residual_sign (t x y : ℝ)
    (ht : 0 ≤ t) (ht' : t ≤ 1/25) (hx : 16 ≤ x)
    (hy : 0 ≤ y) (hm : y ≤ 2*t*x) :
    (982*t-22)/33075 - (1+551*t)*x/330750 +
        (139-10099*t)*y/2381400 < -x/661500 := by
  have hh : 16*t ≤ t*x := by nlinarith
  have hc : 0 ≤ t*y := by positivity
  linarith

theorem prefactor (t : ℝ) (ht' : t ≤ 1/25) :
    2/5 < (1-t)^2*(1-4*t)*(1-9*t) := by
  have h1 : (24/25)^2 ≤ (1-t)^2 := by nlinarith
  have h2 := mul_le_mul h1 (show 21/25 ≤ 1-4*t by linarith)
    (by norm_num) (sq_nonneg _)
  have h3 := mul_le_mul h2 (show 16/25 ≤ 1-9*t by linarith)
    (by norm_num) (by linarith)
  linarith

theorem dual_pair (a b c u v w r C : ℝ) :
    a*(u-r^2*w+2*r*C) + b*(v-r*w+C) + w*(a*r^2+b*r+c) =
      a*u+b*v+c*w+C*(2*r*a+b) := by ring

theorem shifted_forms (u v w B l C : ℝ) (h : l*C=B*(l^2-1)) :
    u-l^2*w+2*l*C = u-2*B+(2*B-w)*l^2 ∧
    l*(v-l*w+C) = v*l+(B-w)*l^2-B := by
  constructor <;> linarith

#print axioms quadratic_expansion
#print axioms separation
#print axioms dyadic_test
#print axioms pair_identity
#print axioms symmetric_jet
#print axioms main_cancel
#print axioms first_order
#print axioms residual_sign
#print axioms prefactor
#print axioms dual_pair
#print axioms shifted_forms
end Erdos686.Quadratics
