import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

/-!
Part LXII. Elementary arithmetic steps for matching and interpolation.
No analytic estimates, curve theory or global impossibility statements
are assumed as axioms or claimed as formal results here.
-/

namespace Erdos686.SparseFibres

/-- At a prime, the two low-level counts differ by at most h. -/
theorem common_excess (left right low₁ low₂ h c : ℕ)
    (hle : low₂ ≤ low₁ + h)
    (he : left + low₁ ≤ right + low₂ + c) :
    left ≤ min left right + h + c := by omega

theorem row_loss (v w h c : ℕ)
    (hmatch : v - h ≤ min (v-h) w + h + c) :
    v ≤ min (v-h) w + 2*h + c := by omega

/-- The pivot weight grows on every replacement in the local reduction. -/
theorem pivot (i j r : ℕ) (h : r ≤ i+j) (hn : i ≠ r ∨ j ≠ 0) :
    r < i+2*j := by omega

/-- The homogeneous triangular remainder map does not increase total degree. -/
theorem degree_drop (i j s a b : ℕ) (hdeg : i+j ≤ s)
    (hm : s ≤ a) : (a-s+i) + (b+j) ≤ a+b := by omega

/-- Rank budget for the simultaneous lower-bound conditions. -/
theorem lower_slack {s r B d : ℕ} (hr : r ≤ s)
    (hd : (s-r)*B + 2*s^2 ≤ s*d) :
    2*((s-r)*B + r*(r-1)) + s^2 ≤ 2*s*(d+1) - s*(s-1) := by
  have h1 : r*(r-1) ≤ s*s :=
    Nat.mul_le_mul hr ((Nat.sub_le r 1).trans hr)
  have h2 : s*(s-1) ≤ s*s :=
    Nat.mul_le_mul (le_refl s) (Nat.sub_le s 1)
  have h3 : 2*((s-r)*B + r*(r-1)) + s^2 + s*(s-1) ≤ 2*s*(d+1) := by
    nlinarith
  omega

/-- Combined multiplicity wins once the loss on both sides is small. -/
theorem exhaust (s r : ℕ) (hr : r ≤ s)
    (hm : 100*s ≤ 100*r + 2) : r = s := by omega

/-- A single point cannot fill a fibre if its multiplicity is at most s-1. -/
theorem multiple_roots (s r t : ℕ) (hr : r < s) (he : s ≤ r+t) :
    1 ≤ t := by omega

theorem adjacent_numerator (a b k : ℕ) (hk : b ≤ k)
    (ha : b < a) (hnear : a*k < b*k + 2*b) :
    a = b+1 ∧ k < 2*b := by
  have h1 := Nat.mul_le_mul_right k (show b+1 ≤ a by omega)
  have h2 : a < b+2 := by
    by_contra! h
    have h3 := Nat.mul_le_mul_right k h
    nlinarith
  constructor
  · omega
  · nlinarith

/-- The two possible gcds on the same ray are adjacent. -/
theorem scale_step (d b k : ℕ) (hd : 0 < d)
    (hb : k < 2*b) (hspan : d*b ≤ k) : d = 1 := by
  by_contra h
  have h2 := Nat.mul_le_mul_right b (show 2 ≤ d by omega)
  omega

theorem power_of_two_pair (u v : ℕ) (hu : 0 < u)
    (ht : u+2 = v) (hdiv : u ∣ v) (heven : 2 ∣ u) :
    u = 2 ∧ v = 4 := by
  have h2 : u ∣ 2 := by
    rw [← ht] at hdiv
    exact (Nat.dvd_add_right (dvd_refl u)).mp hdiv
  have h3 := Nat.le_of_dvd (by decide : 0 < 2) h2
  omega

/-- Arithmetic for the coefficient box in the exponential approximation. -/
theorem box_budget (B : ℕ) (hb : 2 ≤ B) :
    (1000*B^2 + 10000*B^2 + 3 + 12*B*(10000*B^2)) * (20*B*(10000*B^2))
      < (1000*B^2)*(10000*B^2+1)^2 := by
  have h1 : 3 ≤ B^2 := by nlinarith
  have h2 : B^2 ≤ B^3 := by nlinarith [Nat.mul_le_mul_left (B^2) hb]
  have h3 : B^3 ≤ B^6 := by
    have h4 : 1 ≤ B^3 := by omega
    nlinarith [Nat.mul_le_mul_left (B^3) h4]
  have h5 : B^5 ≤ B^6 := by nlinarith [Nat.mul_le_mul_left (B^5) hb]
  nlinarith

#print axioms common_excess
#print axioms row_loss
#print axioms pivot
#print axioms degree_drop
#print axioms lower_slack
#print axioms exhaust
#print axioms multiple_roots
#print axioms adjacent_numerator
#print axioms scale_step
#print axioms power_of_two_pair
#print axioms box_budget

end Erdos686.SparseFibres
