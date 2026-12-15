import Mathlib.RingTheory.Ideal.Operations
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
Selected algebraic steps of Part LX, with no extra axioms.
The power bound below applies to the ring truncated at degree B+1
after quotienting by the two series. Its dimension bound must be supplied.
-/
namespace Erdos686.PowerGaps
open Module

section Length
variable {K R : Type*} [Field K] [CommRing R] [Algebra K R] [FiniteDimensional K R]

/-- Once two powers agree, all higher powers agree. -/
theorem stabilized (I : Ideal R) {i : ℕ} (h : I^(i+1) = I^i)
    (j : ℕ) : I^(i+j) = I^i := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [← Nat.add_assoc, pow_succ, ih, ← pow_succ, h]

/-- Nilpotence in the truncated quotient plus the rank estimate kills the B-th layer. -/
theorem layer_zero (I : Ideal R) {B : ℕ} (hd : finrank K R ≤ B)
    (hn : I^(B+1) = ⊥) : I^B = ⊥ := by
  by_contra h
  have strict (i : ℕ) (hi : i ≤ B) : I^(i+1) < I^i := by
    apply lt_of_le_of_ne (Ideal.pow_le_pow_right (Nat.le_add_right i 1))
    intro he
    have step := stabilized I he (B-i)
    have last := stabilized I he (B+1-i)
    rw [show i+(B-i) = B by omega] at step
    rw [show i+(B+1-i) = B+1 by omega, hn] at last
    exact h (step.trans last.symm)
  let rankAt := fun n : ℕ => finrank K (Submodule.restrictScalars K (I^n))
  have descend (i : ℕ) (hi : i ≤ B) : rankAt (i+1) < rankAt i :=
    Submodule.finrank_lt_finrank_of_lt ((Submodule.restrictScalars_lt K).2 (strict i hi))
  have bound (i : ℕ) (hi : i ≤ B+1) : rankAt i + i ≤ B := by
    induction i with
    | zero => exact (Submodule.finrank_le (Submodule.restrictScalars K (I^0))).trans hd
    | succ i ih =>
      have hm := descend i (by omega)
      specialize ih (by omega)
      omega
  have := bound (B+1) le_rfl
  omega

theorem power_certificate (I : Ideal R) {B : ℕ} (hd : finrank K R ≤ B)
    (hn : I^(B+1) = ⊥) {x : R} (hx : x ∈ I) : x^B = 0 := by
  have hp := Ideal.pow_mem_pow hx B
  rw [layer_zero I hd hn] at hp
  exact hp
end Length

/-- The weights separate the earliest layer from every later layer. -/
theorem weight_order {i j m n e B : ℕ} (hi : i+j=e) (hb : B=e+2)
    (hl : e < m+n) : B*i+(B+1)*j < B*m+(B+1)*n := by
  have cmp := Nat.mul_le_mul_left B hl
  change B*(e+1) ≤ B*(m+n) at cmp
  have hj : j < B := by omega
  nlinarith

theorem weight_tie {i j m n B : ℕ} (hl : i+j=m+n)
    (he : B*i+(B+1)*j = B*m+(B+1)*n) : i=m ∧ j=n := by
  have hm := congrArg (fun x => B*x) hl
  constructor <;> nlinarith

theorem weight_cutoff {i j M B : ℕ}
    (h : (B+1)*M ≤ B*i+(B+1)*j) : M ≤ i+j := by
  by_contra! hlt
  have := Nat.mul_le_mul_left (B+1) (show i+j+1 ≤ M by omega)
  nlinarith

/-- After the two possible signs have been removed these denominators are nonzero. -/
theorem signs {Y V : ℤ} (hy : 0 < Y) (hv : Y < V) :
    (1 ≤ |V-Y|) ∧ (1 ≤ |V+Y|) := by
  rw [abs_of_pos (by omega : 0 < V-Y), abs_of_pos (by omega : 0 < V+Y)]
  omega

/-- Final step with the analytic estimates supplied. -/
theorem final_bound {F : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F]
    {Y d M : F} (B : ℕ) (hy : 0 < Y) (_hd : 0 < d)
    (h : d * Y⁻¹^B ≤ M * Y⁻¹^(B+1)) : d*Y ≤ M := by
  apply le_of_mul_le_mul_right _ (show 0 < Y⁻¹^(B+1) from pow_pos (inv_pos.mpr hy) _)
  rw [show d*Y*Y⁻¹^(B+1) = d * Y⁻¹^B by
        rw [pow_succ, mul_comm (Y⁻¹^B), ← mul_assoc, mul_assoc d Y Y⁻¹,
            mul_inv_cancel₀ hy.ne', mul_one]]
  exact h

/-- If two lengths are multiples of the same reduced base, their multipliers
give proportional lengths after reduction. -/
theorem common_base {r a b g : ℕ} (ha : g ∣ a) (hb : g ∣ b) :
    a/g * (r*g) = r*a ∧ b/g * (r*g) = r*b := by
  constructor
  · rw [mul_left_comm, Nat.div_mul_cancel ha]
  · rw [mul_left_comm, Nat.div_mul_cancel hb]

/-- A largest allowed divisor gives either a small base or a base with no
nontrivial divisor below the chosen cutoff. D can be the floor of sqrt H. -/
theorem pack {n r d D H X : ℕ} (he : n = r*d) (hx : n ≤ X)
    (hs : D*D ≤ H) (hd : 0 < d)
    (hmax : ∀ e : ℕ, e ∣ n → e ≤ H → e ≤ d) :
    r*D ≤ X ∨ ∀ p : ℕ, 1 < p → p ≤ D → ¬ p ∣ r := by
  by_cases h : D ≤ d
  · exact Or.inl ((Nat.mul_le_mul_left _ h).trans (he ▸ hx : r*d ≤ X))
  right
  intro p hp hpD hpdiv
  have hdiv : p*d ∣ n := by
    rw [he]
    exact Nat.mul_dvd_mul_right hpdiv d
  have hPD : p*d ≤ H := (Nat.mul_le_mul hpD (le_of_lt (lt_of_not_ge h))).trans hs
  have hbig : d < p*d := by
    simpa only [one_mul] using Nat.mul_lt_mul_of_pos_right hp hd
  exact (not_lt_of_ge (hmax _ hdiv hPD)) hbig

#print axioms pack
#print axioms stabilized
#print axioms layer_zero
#print axioms power_certificate
#print axioms weight_order
#print axioms weight_tie
#print axioms weight_cutoff
#print axioms signs
#print axioms final_bound
#print axioms common_base
end Erdos686.PowerGaps
