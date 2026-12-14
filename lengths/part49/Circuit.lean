import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

namespace Erdos686.Circuit

theorem hilbert (t g : ℝ) :
    (t+2)*(t+1) - (t-g+2)*(t-g+1) = g*(2*t+3-g) := by ring

theorem residual (t g s d : ℝ) (hg : 0 ≤ g)
    (ht : d-s+g-1 ≤ 2*t) :
    g*(d+2-s) ≤ g*(2*t+3-g) := by
  nlinarith [mul_le_mul_of_nonneg_left ht hg]

theorem gap (s d : ℝ) :
    (d-2*s)^2 = d^2-4*s*(d-s) := by ring

theorem component (s d g : ℝ) (hs : 2*s ≤ d)
    (hg : g ≤ s) (hp : 1 ≤ g) :
    g^2 < g*(d+2-s)-1 := by
  nlinarith [mul_nonneg (show 0 ≤ g by linarith) (show 0 ≤ d-s-g by linarith)]

theorem degree (d s g b : ℕ) (h : 2*s ≤ d)
    (hg : g ≤ s) (hb : b ≤ (d-s+g)/2) :
    g+b ≤ d-s+g+2 := by omega

theorem cover (a b : ℝ) (hb : b < a/2) :
    a/2+b < a := by linarith

#print axioms hilbert
#print axioms residual
#print axioms gap
#print axioms component
#print axioms degree
#print axioms cover
theorem paired (t u g : ℝ) :
    (t+2)*(t+1)-(t-g+2)*(t-g+1) +
    ((u+2)*(u+1)-(u-g+2)*(u-g+1)) = 2*g*(t+u+3-g) := by ring

#print axioms paired
end Erdos686.Circuit
