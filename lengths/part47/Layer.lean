import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.LinearCombination

namespace Erdos686.Layer

theorem index (k a b r s : ℕ) (h : a+b = k-1-r)
    (hr : r < k) : r + (a+b+s) + 1 = k+s := by omega

-- When r+j=k+s the remaining factorial ratio is a quotient of binomials.
theorem carry (K R J S T B C : ℕ)
    (h : K = B*R*T) (g : J = C*S*T) :
    C*(K*S) = B*(R*J) := by rw [h,g]; ring

theorem remainder (x y j t : ℤ) :
    (y+j-t)*x = y*x - (t-j)*x := by ring

theorem slope_layer (k r s h : ℕ) (hr : r < k)
    (hh : k-1-r+s=h) : r+h+2 = k+s+1 := by omega

theorem lower_order (k r s h i : ℕ)
    (hh : k-1-r+s=h) (hi : i < k-1-r) : i+s<h := by omega

theorem capacity (d k D : ℝ) (hk : 0 ≤ k) (hd : 8*k ≤ d*D) :
    d*k*D/16 ≤ k*(D+1)-k*(k-1)/2-(1-d/8)*D*k := by
  nlinarith [mul_le_mul_of_nonneg_left hd hk]

theorem costs (x : ℝ) (hx : 0 < x) :
    6*x+16*x < 400*x/16 ∧ 24*x+6*x < 400*3*x/16 := by
  constructor <;> linarith

theorem excess (d : ℝ) (hd : 0 ≤ d) (h : d ≤ 1) :
    (d+8*d^2/100000)^2+d^2+16*d^2/100000 ≤ 3*d^2 := by
  have a : d+8*d^2/100000 ≤ 11*d/10 := by
    nlinarith
  nlinarith [sq_nonneg d, mul_self_le_mul_self (show 0 ≤ d+8*d^2/100000 by
    nlinarith [sq_nonneg d]) a]

#print axioms index
#print axioms carry
#print axioms remainder
#print axioms slope_layer
#print axioms lower_order
#print axioms capacity
#print axioms costs
#print axioms excess
end Erdos686.Layer
