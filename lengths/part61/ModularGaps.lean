import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-!
Elementary identities used in the change of coordinates and transfer of rank
in Part LXI. These do not formalize the local intersection or prime estimate.
-/

namespace Erdos686.ModularGaps

section Chart
variable {R : Type*} [CommRing R]

def second (x s t z : R) := x + (t^2-s^2)*z

theorem plus_normal (x s t z : R) :
    s*second x s t z - t*x = (t-s)*(s*(t+s)*z-x) := by
  unfold second
  ring

theorem minus_normal (x s t z : R) :
    s*second x s t z + t*x = (t+s)*(s*(t-s)*z+x) := by
  unfold second
  ring

theorem both_normal (x s t z : R) :
    second x s t z - x = (t-s)*(t+s)*z := by
  unfold second
  ring

theorem on_plus (x s z : R) : second x s s z = x := by
  simp [second]

theorem on_minus (x s z : R) : second x s (-s) z = x := by
  unfold second
  ring

end Chart

theorem nonzero_lift {R S : Type*} [CommRing R] [CommRing S]
    (f : R →+* S) {x : R} (h : f x ≠ 0) : x ≠ 0 := by
  intro hx
  apply h
  rw [hx, map_zero]

theorem affine_squares {F : Type*} [Field F] {a b j s : F}
    (hj : j ≠ 0) (hs : s ≠ 0) (hb : j*b = 0)
    (ha : a^2*s = s) : b = 0 ∧ (a = 1 ∨ a = -1) := by
  have h0 : b = 0 := (mul_eq_zero.mp hb).resolve_left hj
  have h1 : (a^2-1)*s = 0 := by rw [sub_mul, ha, one_mul, sub_self]
  have h2 : a^2-1 = 0 := (mul_eq_zero.mp h1).resolve_right hs
  have h3 : (a-1)*(a+1) = 0 := by
    rw [show (a-1)*(a+1) = a^2-1 by ring, h2]
  refine ⟨h0, ?_⟩
  rcases mul_eq_zero.mp h3 with h | h
  · exact Or.inl (sub_eq_zero.mp h)
  · exact Or.inr (eq_neg_of_add_eq_zero_left h)

theorem short_truncation {B D p : ℕ} (h : B+4*D+5 < p) :
    B + 2*D < p-1 := by omega

#print axioms plus_normal
#print axioms minus_normal
#print axioms both_normal
#print axioms on_plus
#print axioms on_minus
#print axioms nonzero_lift
#print axioms affine_squares
#print axioms short_truncation
end Erdos686.ModularGaps
