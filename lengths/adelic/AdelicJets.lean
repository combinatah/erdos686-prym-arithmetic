import Mathlib

/- Candidate supporting lemmas. Not kernel-checked in this environment. -/
namespace Erdos686.AdelicJets

def evalCoeffs : List ℤ → ℤ → ℤ
  | [], _ => 0
  | a :: as, x => a + x * evalCoeffs as x

theorem eval_split (l₁ l₂ : List ℤ) (x : ℤ) :
    evalCoeffs (l₁ ++ l₂) x =
      evalCoeffs l₁ x + x^l₁.length * evalCoeffs l₂ x := by
  induction l₁ with
  | nil => simp [evalCoeffs]
  | cons a as ih =>
    simp only [List.cons_append, List.length_cons, evalCoeffs, ih, pow_succ]
    ring

theorem jet_dvd (l₁ l₂ : List ℤ) (x q : ℤ) (hx : q ∣ x) :
    q^l₁.length ∣ evalCoeffs (l₁ ++ l₂) x - evalCoeffs l₁ x := by
  obtain ⟨u, hu⟩ := hx
  refine ⟨u^l₁.length * evalCoeffs l₂ x, ?_⟩
  rw [eval_split, hu, mul_pow]
  ring

theorem jet_transfer (M A B a b : ℤ)
    (ha : M ∣ A-a) (hb : M ∣ B-b) (hc : M ∣ a-4*b) :
    M ∣ A-4*B := by
  obtain ⟨u, hu⟩ := ha
  obtain ⟨v, hv⟩ := hb
  obtain ⟨w, hw⟩ := hc
  refine ⟨u-4*v+w, ?_⟩
  linear_combination hu-4*hv+hw

theorem zero_of_dvd_small (M z : ℤ) (hM : 0 < M)
    (hd : M ∣ z) (hb : |z| < M) : z = 0 := by
  obtain ⟨w, hw⟩ := hd
  by_cases h : w = 0
  · simp [hw, h]
  · have hw1 : 1 ≤ |w| := by
      by_cases hp : 0 ≤ w
      · rw [abs_of_nonneg hp]
        omega
      · rw [abs_of_neg (lt_of_not_ge hp)]
        omega
    rw [hw, abs_mul, abs_of_pos hM] at hb
    have hmul := mul_le_mul_of_nonneg_left hw1 (le_of_lt hM)
    exfalso
    nlinarith only [hb, hmul]

theorem tensor_exponents (a b c t : ℕ) (h : a+b+c=t) :
    (a+2*b)+(b+2*c)+(c+2*a)=3*t := by omega

theorem affine_error (n₀ d₀ Q R u v A β : ℝ) (hQ : Q ≠ 0) :
    d₀+Q*R*u+Q^2*v-β*(n₀+Q*u+A) =
      Q^2*(v-((β-R)/Q)*u-(β*(n₀+A)-d₀)/Q^2) := by
  field_simp [hQ]
  <;> ring

#print axioms eval_split
#print axioms jet_dvd
#print axioms jet_transfer
#print axioms zero_of_dvd_small
#print axioms tensor_exponents
#print axioms affine_error
end Erdos686.AdelicJets
