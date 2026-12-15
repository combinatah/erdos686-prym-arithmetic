import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp

/-!
Part LXIII. Selected finite dimensional and numerical implications.
The bounds for heights, logarithms and the global theorem are not assumed here.
-/
namespace Erdos686.ExceptionalSlopes

theorem jet_budget (d : ℕ) :
    (d+1)*(d+2) ≤ 2*(d*(d+1)+1) := by
  have h : d ≤ d^2 := by
    cases d with
    | zero => simp
    | succ n => nlinarith
  nlinarith

theorem distinct_columns (d i j p q : ℕ)
    (h : i+j ≤ d) (g : p+q ≤ d) (e : i=p) (f : d-i-j=d-p-q) : j=q := by
  omega

theorem reduced_lengths {k l u v : ℕ} (huv : Nat.Coprime u v) (hv : 0 < v)
    (he : k*u = l*v) : ∃ q, k=v*q ∧ l=u*q := by
  have hvk : v ∣ k := huv.symm.dvd_of_dvd_mul_right (by rw [he]; exact dvd_mul_left v l)
  obtain ⟨q,hq⟩ := hvk
  refine ⟨q, hq, ?_⟩
  apply Nat.eq_of_mul_eq_mul_right hv
  rw [← he,hq]
  ring

section
variable {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]

theorem leading_dominates {c tail B : R} (hb : 0 < B) (hc : B ≤ c)
    (ht : -B/2 ≤ tail) : 0 < c+tail := by linarith

theorem near_unit_gap {m n g : R} (hg : 0 < g) (h : m+1 ≤ n) :
    g ≤ n*g - m*g := by
  have h1 := mul_le_mul_of_nonneg_right h hg.le
  linarith

theorem lower_height {D U W : R} (hbig : 4*D ≤ W) (hw : 4 ≤ W)
    (hliou : W-1 ≤ D*(U+1)) : W ≤ 2*(D*U) := by
  nlinarith

theorem exponent_size {D U W u A : R} (hd : 0 ≤ D)
    (hw : 0 < W) (hu : 0 ≤ u) (hl : W ≤ 2*(D*U))
    (hh : u*U ≤ A*W) : u ≤ 2*D*A := by
  apply le_of_mul_le_mul_right _ hw
  calc
    u*W ≤ u*(2*(D*U)) := mul_le_mul_of_nonneg_left hl hu
    _ = (2*D)*(u*U) := by ring
    _ ≤ (2*D)*(A*W) := mul_le_mul_of_nonneg_left hh (by linarith)
    _ = 2*D*A*W := by ring

theorem common_error {H₁ H₂ A B e : R} (ha : 0 < A)
    (hl : H₁/(4*A) ≤ e) (hu : e ≤ B*H₂) :
    H₁ ≤ 4*A*B*H₂ := by
  have h := (div_le_iff₀ (by linarith : 0 < 4*A)).mp (hl.trans hu)
  convert h using 1
  ring

theorem power_comparison {eta delta : R} (hd : 40*delta < eta) (he : 0 < eta) :
    (3:R)/2-2*eta+22*delta < 3/2-eta/2 := by linarith

theorem independent_exclusion {A W K H C x : R} (ha : 0 < A) (hk : 0 < K)
    (hsmall : 8*C*A^11*W^2 < K*H)
    (hupper : H/(8*A) ≤ x)
    (hlower : x ≤ C*A^10*W^2/K) : False := by
  have h := hupper.trans hlower
  have hg := (div_le_div_iff₀ (by linarith : 0 < 8*A) hk).mp h
  have ha1 : K*H ≤ 8*C*A^11*W^2 := by
    convert hg using 1 <;> ring
  exact (not_le.mpr hsmall) ha1

/-- Eliminate the first derivative from the second coefficient. -/
theorem eliminate_first {C D E B S P : R} (h : D + C^2*S = 0) :
    E/2 + 2*C*D*S + 2*C^3*(S^2-P) + B*S = E/2 - 2*C^3*P + B*S := by
  have h1 : D = -(C^2*S) := by linarith
  rw [h1]
  ring

/-- The maximum product of two displacements at a fixed sum. -/
theorem product_bound (x y : R) : x*y ≤ (x+y)^2/4 := by
  nlinarith [sq_nonneg (x-y)]

/-- Normalize the limiting coefficient by c and use c^4 P ≤ 9/4. -/
theorem sign_bound {p : R} (hp : p ≤ 9/4) :
    2*(1/3 : R)^3*p - 4/45*3 ≤ -(1/10) := by
  linarith
end

#print axioms jet_budget
#print axioms distinct_columns
#print axioms reduced_lengths
#print axioms leading_dominates
#print axioms near_unit_gap
#print axioms lower_height
#print axioms exponent_size
#print axioms common_error
#print axioms power_comparison
#print axioms independent_exclusion
#print axioms eliminate_first
#print axioms product_bound
#print axioms sign_bound
end Erdos686.ExceptionalSlopes
