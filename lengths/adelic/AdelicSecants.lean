import Mathlib

/- Candidate supporting lemmas; not kernel checked in this environment. -/
namespace Erdos686.AdelicSecants

theorem pair_det_dvd (q r x y z w : ℤ)
    (hx : q ∣ x) (hy : q ∣ y) (hz : r ∣ z) (hw : r ∣ w) :
    q*r ∣ x*w-y*z := by
  obtain ⟨a, ha⟩ := hx
  obtain ⟨b, hb⟩ := hy
  obtain ⟨c, hc⟩ := hz
  obtain ⟨d, hd⟩ := hw
  exact ⟨a*d-b*c, by rw [ha,hb,hc,hd]; ring⟩

theorem grid_direction (k a b : ℤ) (hk : 0 < k)
    (hab : b < a) (hb : b < k) (h : k*(a-b) < 2*b) : a=b+1 := by
  by_contra hn
  have htwo : 2 ≤ a-b := by omega
  have hmul := mul_le_mul_of_nonneg_left htwo (le_of_lt hk)
  nlinarith only [hmul,h,hb]

theorem parity_difference (i j i' j' : ℤ)
    (h : i'-i = j'-j+1) : (i'-j')-(i-j) = 1 := by omega

theorem odd_tangent_nonzero (C D a b : ℤ)
    (hC : 0 < C) (hD : D < 0) (ha : 0 < a) (hb : 0 < b) :
    C*a-4*D*b ≠ 0 := by
  have h1 : 0 < C*a := mul_pos hC ha
  have h2 : D*b < 0 := mul_neg_of_neg_of_pos hD hb
  nlinarith only [h1,h2]

theorem cancel_unit_congruence (q u C s t : ℤ)
    (hunit : s*u+t*q=1) (hd : q ∣ u*C) : q ∣ C := by
  obtain ⟨w, hw⟩ := hd
  refine ⟨s*w+t*C, ?_⟩
  linear_combination -C*hunit+s*hw

theorem secant_det_cube (Q R a b c d : ℤ)
    (ha : Q ∣ a) (hc : Q ∣ c)
    (hb : Q^2 ∣ b-R*a) (hd : Q^2 ∣ d-R*c) :
    Q^3 ∣ a*d-c*b := by
  obtain ⟨u, hu⟩ := ha
  obtain ⟨v, hv⟩ := hc
  obtain ⟨w, hw⟩ := hb
  obtain ⟨z, hz⟩ := hd
  refine ⟨u*z-v*w, ?_⟩
  linear_combination a*hz-c*hw+Q^2*z*hu-Q^2*w*hv

theorem secant_residue (Q g A B R : ℤ)
    (h : Q^2 ∣ Q*g*B-R*(Q*g*A)) (hQ : Q ≠ 0) :
    Q ∣ g*(B-R*A) := by
  obtain ⟨w, hw⟩ := h
  refine ⟨w, ?_⟩
  apply mul_left_cancel₀ hQ
  linear_combination hw

theorem strip_det_bound (x y e f g W : ℝ)
    (hx : 0 ≤ x) (hy : x ≤ y)
    (he : 0 ≤ e) (hf : 0 ≤ f) (hg : 0 ≤ g)
    (he' : e ≤ W) (hf' : f ≤ W) (hg' : g ≤ W) :
    |x*(g-e)-y*(f-e)| ≤ y*W := by
  have hy0 : 0 ≤ y := le_trans hx hy
  have hxy : 0 ≤ y-x := sub_nonneg.mpr hy
  rw [abs_le]
  constructor
  · nlinarith only [mul_nonneg hx hg, mul_nonneg hxy he,
      mul_le_mul_of_nonneg_left hf' hy0]
  · nlinarith only [mul_le_mul_of_nonneg_left hg' hx,
      mul_le_mul_of_nonneg_left he' hxy, mul_nonneg hy0 hf]

#print axioms pair_det_dvd
#print axioms grid_direction
#print axioms parity_difference
#print axioms odd_tangent_nonzero
#print axioms cancel_unit_congruence
#print axioms secant_det_cube
#print axioms secant_residue
#print axioms strip_det_bound
end Erdos686.AdelicSecants
