import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp

/- Supporting statements for the translated-grid argument. -/
namespace Erdos686.TranslatedGrid

theorem clipped_pair (a b h : ℕ) :
    min (a-h) (b-h) = min a b - h := by omega

theorem subproduct_loss (x y a b : ℕ) :
    min x y ≤ min (x+a) (y+b) ∧ min (x+a) (y+b) ≤ min x y + (a+b) := by omega

theorem translated_difference (m i n j u v : ℤ) :
    (m+u)-(-i+u) = m+i ∧ (n+v)-(-j+v) = n+j := by
  constructor <;> ring

theorem paired_translation (a b x y : ℤ) :
    (x+a)-(x+b) = a-b ∧ (y+a)-(y+b) = a-b := by
  constructor <;> ring

variable {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]

theorem pair_split (n b c : R) (hn : 0 ≤ n) (hh : n^2 ≤ n*b+c) :
    n ≤ 2*b ∨ n^2 ≤ 2*c := by
  by_cases hb : n ≤ 2*b
  · exact Or.inl hb
  · right
    have hp := mul_le_mul_of_nonneg_left (le_of_not_ge hb) hn
    nlinarith

omit [LinearOrder R] [IsStrictOrderedRing R] in
theorem mass_identity (m a : R) (ha : a ≠ 0) :
    (m-a)^2 / a = m^2/a - 2*m + a := by
  field_simp
  ring

theorem weighted_cauchy_pair (x y a b : R) (ha : 0 < a) (hb : 0 < b) :
    (x+y)^2 ≤ (a+b)*(x^2/a+y^2/b) := by
  field_simp
  nlinarith only [sq_nonneg (b*x-a*y)]

theorem round_cost (x y : R) (hx : 0 ≤ x) (hy : 0 ≤ y) (hh : y ≤ x+1) :
    y*(y+1) ≤ x^2+3*x+2 := by
  nlinarith only [mul_le_mul hh (show y+1 ≤ x+2 by linarith) (by linarith) (by linarith)]

theorem box_cost (δ : R) (hd : 0 ≤ δ) (hu : 100*δ ≤ 1) :
    (1+2*δ)^2*(1+3*δ+2*δ^2) ≤ 1+20*δ := by
  have h1 : 0 ≤ 1-100*δ := by linarith
  have h2 := mul_nonneg hd h1
  have h3 := mul_nonneg (sq_nonneg δ) h1
  have h4 := mul_nonneg (mul_nonneg (sq_nonneg δ) hd) h1
  linarith only [hd,h2,h3,h4]

theorem fourier_cost (δ : R) (hd : 0 ≤ δ) (hu : 100*δ ≤ 1) :
    1+4*δ+3*δ+2*δ^2+3*δ*(6/5+δ)*(6/5+2*δ) ≤ 1+20*δ := by
  have h1 : 0 ≤ 1-100*δ := by linarith
  have h2 := mul_nonneg hd h1
  have h3 := mul_nonneg (sq_nonneg δ) h1
  linarith only [hd,h2,h3]

theorem dimension_slack (δ : R) :
    1+20*δ+12*δ ≤ (1+16*δ)^2 := by
  nlinarith [sq_nonneg δ]

theorem mass_contradiction (s δ : R) (hs : 0 < s) (hd : 0 < δ)
    (hi : (1+30*δ)*s ≤ (1+17*δ)*s + 12*δ*s) : False := by
  nlinarith [mul_pos hd hs]

theorem fifth_power (δ g q k W C : R) (hd : 0 < δ)
    (h : δ^2*g^2*W ≤ C*k^2*q^2/δ^3) :
    δ^5*g^2*W ≤ C*k^2*q^2 := by
  have ht := (le_div_iff₀ (pow_pos hd 3)).mp h
  linarith


theorem determinant_valuation (a b h e : ℕ) (hl : a ≤ b) (hu : b ≤ a+e) :
    a-h ≤ b-h ∧ b-h ≤ a-h+e := by omega

theorem recover_intersection (a b c d m n r s : ℤ) :
    d*(a*m+b*n+r) - b*(c*m+d*n+s) = (a*d-b*c)*m + (d*r-b*s) ∧
    a*(c*m+d*n+s) - c*(a*m+b*n+r) = (a*d-b*c)*n + (a*s-c*r) := by
  constructor <;> ring

theorem intersection_back (a b c d r s : ℤ) :
    a*(d*r-b*s) + b*(a*s-c*r) = (a*d-b*c)*r ∧
    c*(d*r-b*s) + d*(a*s-c*r) = (a*d-b*c)*s := by
  constructor <;> ring

theorem diamond (i j k h s t : ℤ) (hb : 2*h ≤ k-1)
    (ht : -h ≤ t ∧ t ≤ h) (hs : -h ≤ s ∧ s ≤ h)
    (hi : 2*i = k+1+s+t) (hj : 2*j = k+1+s-t) :
    (1 ≤ i ∧ i ≤ k) ∧ (1 ≤ j ∧ j ≤ k) ∧ i-j = t ∧ i+j = k+1+s := by
  omega

#print axioms determinant_valuation
#print axioms recover_intersection
#print axioms intersection_back
#print axioms diamond

#print axioms clipped_pair
#print axioms subproduct_loss
#print axioms translated_difference
#print axioms paired_translation
#print axioms pair_split
#print axioms mass_identity
#print axioms weighted_cauchy_pair
#print axioms round_cost
#print axioms box_cost
#print axioms fourier_cost
#print axioms dimension_slack
#print axioms mass_contradiction
#print axioms fifth_power
end Erdos686.TranslatedGrid
