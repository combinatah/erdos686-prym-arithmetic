import Mathlib

/- Candidate elementary lemmas. Not kernel checked in this session. -/
namespace Erdos686.ProuhetMatching

theorem rectangle_bound (z b d : ℝ) :
    (z-2*d)*(2*b-z) ≤ (b-d)^2 := by
  nlinarith only [sq_nonneg (z-b-d)]

theorem four_rectangle_bound (a c b d : ℝ)
    (ha₁ : 2*d ≤ a) (ha₂ : a ≤ 2*b)
    (hc₁ : 2*d ≤ c) (hc₂ : c ≤ 2*b) :
    ((a-2*d)*(2*b-a))*((c-2*d)*(2*b-c)) ≤ (b-d)^4 := by
  have h₁ := rectangle_bound a b d
  have h₂ := rectangle_bound c b d
  have h₃ : 0 ≤ (c-2*d)*(2*b-c) :=
    mul_nonneg (sub_nonneg.mpr hc₁) (sub_nonneg.mpr hc₂)
  calc
    _ ≤ ((b-d)^2)*((b-d)^2) :=
      mul_le_mul h₁ h₂ h₃ (sq_nonneg (b-d))
    _ = _ := by ring

theorem maximal_valuation (a b r s T : ℕ)
    (h₁ : T ≤ a+r) (h₂ : T ≤ b+s)
    (hr : r ≤ s) : T-s ≤ min a b := by
  omega

theorem two_factor_dvd (q a b c : ℤ)
    (ha : q ∣ a) (hb : q ∣ b) : q ∣ a-c*b := by
  obtain ⟨u, hu⟩ := ha
  obtain ⟨v, hv⟩ := hb
  exact ⟨u-c*v, by rw [hu,hv]; ring⟩

theorem prouhet_eight (x : ℤ) :
    (x+1)*(x+2)*(x+4)*(x+7)-x*(x+3)*(x+5)*(x+6) =
      16*x+56 := by ring

theorem cutoff_eight :
    (139:ℕ)^8 > 5040*(16*139+56)^4 := by norm_num

#print axioms rectangle_bound
#print axioms four_rectangle_bound
#print axioms maximal_valuation
#print axioms two_factor_dvd
#print axioms prouhet_eight
#print axioms cutoff_eight
end Erdos686.ProuhetMatching
