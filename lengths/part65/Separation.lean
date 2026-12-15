import Mathlib.Data.Rat.Defs
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

namespace Erdos686.Separation

def det {R : Type*} [CommRing R] (a b c d e f g h i : R) : R :=
  a*e*i+b*f*g+c*d*h-c*e*g-b*d*i-a*f*h

theorem eval_column {R : Type*} [CommRing R] (a b c d e f g h i z : R) :
    det a b (a*z^2+b*z+c) d e (d*z^2+e*z+f) g h (g*z^2+h*z+i) =
      det a b c d e f g h i := by
  unfold det
  ring

theorem zero_from_minors (a b c d e f g h i x y z : ℤ)
    (hn : det a b c d e f g h i ≠ 0)
    (ha : det x y z d e f g h i = 0)
    (hb : det a b c x y z g h i = 0)
    (hc : det a b c d e f x y z = 0) :
    x = 0 ∧ y = 0 ∧ z = 0 := by
  have h1 : x*det a b c d e f g h i =
      a*det x y z d e f g h i+d*det a b c x y z g h i+g*det a b c d e f x y z := by
    unfold det
    ring
  have h2 : y*det a b c d e f g h i =
      b*det x y z d e f g h i+e*det a b c x y z g h i+h*det a b c d e f x y z := by
    unfold det
    ring
  have h3 : z*det a b c d e f g h i =
      c*det x y z d e f g h i+f*det a b c x y z g h i+i*det a b c d e f x y z := by
    unfold det
    ring
  simp only [ha, hb, hc, mul_zero, add_zero] at h1 h2 h3
  exact ⟨(mul_eq_zero.mp h1).resolve_right hn, (mul_eq_zero.mp h2).resolve_right hn,
    (mul_eq_zero.mp h3).resolve_right hn⟩

theorem budget : (2:ℚ)*2^24/2^30 + 4*2^24/2^40 < 1 := by norm_num

#print axioms eval_column
#print axioms zero_from_minors
#print axioms budget
end Erdos686.Separation
