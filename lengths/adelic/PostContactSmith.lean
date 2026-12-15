import Mathlib

/- Candidate supporting declarations. Not kernel-checked in this environment.
   The general Smith decomposition, p-adic expansions and geometric rank
   criterion are not formalized here. -/
namespace Erdos686.PostContactSmith

open scoped BigOperators

theorem vanishing_tail (q w a b : ℤ) (t : ℕ)
    (hw : q ∣ w) (h : a+w^t*b=0) : q^t ∣ a := by
  obtain ⟨v,hv⟩ := hw
  refine ⟨-(v^t*b), ?_⟩
  rw [hv, mul_pow] at h
  linear_combination h

theorem primitive_smith_factor {ι : Type*} [Fintype ι]
    (q D : ℤ) (d u c : ι → ℤ)
    (hd : ∀ i, d i ∣ D) (h : ∀ i, q ∣ d i*u i)
    (hc : ∑ i, c i*u i = 1) : q ∣ D := by
  classical
  have h1 (i : ι) : q ∣ c i*(D*u i) := by
    obtain ⟨v,hv⟩ := hd i
    obtain ⟨z,hz⟩ := h i
    refine ⟨c i*v*z, ?_⟩
    calc
      c i*(D*u i) = c i*v*(d i*u i) := by rw [hv]; ring
      _ = q*(c i*v*z) := by rw [hz]; ring
  have hs (S : Finset ι) : q ∣ ∑ i ∈ S, c i*(D*u i) := by
    induction S using Finset.induction_on with
    | empty => simp
    | @insert i S hi ih =>
      rw [Finset.sum_insert hi]
      exact dvd_add (h1 i) ih
  have he : (∑ i, c i*(D*u i)) = D*(∑ i, c i*u i) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    ring
  have hsum := hs Finset.univ
  rw [he,hc,mul_one] at hsum
  exact hsum

theorem height_bound (Z C R S : ℝ) (k u : ℕ)
    (hZ : 0 < Z) (hC : 0 ≤ C) (hu : u ≤ k)
    (hR : Z^k ≤ C*R) (hS : R ≤ Z^u*S) : Z^(k-u) ≤ C*S := by
  have h := le_trans hR (mul_le_mul_of_nonneg_left hS hC)
  have he : Z^k = Z^u*Z^(k-u) := by
    rw [← pow_add, Nat.add_sub_of_le hu]
  rw [he] at h
  by_contra! hn
  have hlt := mul_lt_mul_of_pos_left hn (pow_pos hZ u)
  nlinarith only [h,hlt]

#print axioms vanishing_tail
#print axioms primitive_smith_factor
#print axioms height_bound
end Erdos686.PostContactSmith
