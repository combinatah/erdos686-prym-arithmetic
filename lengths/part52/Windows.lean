import Mathlib.Tactic.Positivity
import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace Erdos686.Windows
open scoped Function
open Polynomial
variable {I : Type} [Fintype I]

-- c i is the number of selected cells plus the positive allowance b/(8B).
theorem block [Nonempty I] (c w : I → ℝ) (b W : ℝ)
    (hc : 8 * ∑ i, c i = 9 * b) (hw : ∑ i, w i = W) :
    ∃ i, 8 * W * c i ≤ 9 * b * w i := by
  have h : (∑ i, 8 * W * c i) ≤ ∑ i, 9 * b * w i := by
    rw [← Finset.mul_sum, ← Finset.mul_sum, hw]
    nlinarith [congrArg (fun z : ℝ => z * W) hc]
  obtain ⟨i,_,hi⟩ := Finset.exists_le_of_sum_le Finset.univ_nonempty h
  exact ⟨i,hi⟩

theorem strength (a W L : ℝ)
    (hc : (a = 24 ∧ L ≤ 4*W) ∨ (a = 6 ∧ 9*L ≤ 10*W)) (hL : 0 < L) :
    27 * L ≤ 5 * a * W := by
  rcases hc with ⟨rfl,h⟩ | ⟨rfl,h⟩ <;> linarith

-- Multiply the floor bound by the weight, then use the chosen window.
theorem window_gain (a k b c W w L t : ℝ)
    (hak : 0 ≤ a*k) (hk : 20 ≤ k) (hL : 0 < L)
    (hc : 0 < c) (hw : 0 ≤ w) (hwL : w ≤ L)
    (hr : 8 * W * c ≤ 9 * b * w)
    (hg : 27 * L ≤ 5 * a * W) (ht : a*k*b ≤ (t+1)*c) :
    19*k*L ≤ 4*t*w := by
  have h1 := mul_le_mul_of_nonneg_left hr hak
  have h2 := mul_le_mul_of_nonneg_right ht hw
  have h3 := mul_le_mul_of_nonneg_right hg
    (mul_nonneg (show 0 ≤ k by linarith) hc.le)
  have h4 := mul_le_mul_of_nonneg_right hwL hc.le
  have h5 := mul_le_mul_of_nonneg_right hk (mul_nonneg hL.le hc.le)
  apply le_of_mul_le_mul_right _ hc
  linarith only [h1,h2,h3,h4,h5]

theorem gain_test (k L t w v : ℝ) (hk : 0 < k) (hL : 0 < L)
    (hg : 19*k*L ≤ 4*t*w) (hv : 2*v ≤ 9*k*L) : v < t*w := by
  linarith [mul_pos hk hL]

theorem weight_count (k L g W : ℝ) (hk : 0 < k) (hL : 0 < L)
    (hm : 49*k*L ≤ 100*W) (hu : 4*W ≤ 4*g*L + (k-g)*L) :
    k ≤ 4*g := by
  apply le_of_mul_le_mul_right _ hL
  linarith [mul_pos hk hL]

theorem high_count (k L g W : ℝ) (hk : 0 < k) (hL : 0 < L)
    (hm : 99*k*L ≤ 100*W) (hu : 10*W ≤ 10*g*L + 9*(k-g)*L) :
    k ≤ 4*g := by
  apply le_of_mul_le_mul_right _ hL
  linarith [mul_pos hk hL]

theorem transport (r : I → ℤ) (t : ℕ) (v : ℤ)
    (hc : Pairwise (IsCoprime on r))
    (hj : ∀ i, r i ^ t ∣ v) (hs : |v| < (∏ i, r i)^t) : v = 0 := by
  have hd : (∏ i, r i)^t ∣ v := by
    rw [← Finset.prod_pow]
    exact Fintype.prod_dvd_of_coprime (fun _ _ h => (hc h).pow) hj
  by_contra hv
  have ha : (∏ i, r i)^t ∣ |v| := by
    rcases le_total 0 v with h | h
    · rwa [abs_of_nonneg h]
    · rw [abs_of_nonpos h]
      exact dvd_neg.mpr hd
  exact (not_le.mpr hs) (Int.le_of_dvd (abs_pos.mpr hv) ha)

theorem repeated_factor (P : I → ℚ[X]) (s : Finset I) (n : ℚ)
    (h : ∀ i ∈ s, (P i).eval n = 0) :
    (X - C n)^s.card ∣ ∏ i, P i := by
  rw [← Finset.prod_const]
  exact dvd_trans (Finset.prod_dvd_prod_of_dvd _ P (fun i hi =>
    dvd_iff_isRoot.mpr (h i hi))) (Finset.prod_dvd_prod_of_subset s
    Finset.univ P (Finset.subset_univ s))

theorem lower_order {p q : ℚ[X]} {a : ℕ} (h : p^(a+1) ∣ q) :
    p^a ∣ derivative q := by
  obtain ⟨v,rfl⟩ := h
  rw [derivative_mul, derivative_pow_succ, pow_succ]
  apply dvd_add
  · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_left _ _) _) _
  · exact dvd_mul_of_dvd_left (dvd_mul_right _ _) _

theorem vanish_derivative {p : ℚ[X]} {n : ℚ} {a : ℕ}
    (h : (X-C n)^a ∣ p) (j : ℕ) (hj : j < a) :
    (derivative^[j] p).eval n = 0 := by
  induction j generalizing a p with
  | zero =>
    exact dvd_iff_isRoot.mp ((dvd_pow_self _ (Nat.ne_of_gt hj)).trans h)
  | succ j ih =>
    cases a with
    | zero => omega
    | succ a =>
      rw [Function.iterate_succ_apply]
      exact ih (lower_order h) (by omega)

theorem exclusion (P : I → ℚ[X]) (s : Finset I) (n : ℚ) (m : ℕ)
    (h : ∀ i ∈ s, (P i).eval n = 0) (hm : m ≤ s.card)
    (Q : Fin m → ℚ[X])
    (cert : ∑ j : Fin m, Q j * (derivative^[j.val] (∏ i, P i)) = 1) :
    False := by
  have hv : (∑ j : Fin m, Q j * (derivative^[j.val] (∏ i, P i))).eval n = 0 := by
    rw [eval_finsetSum]
    apply Finset.sum_eq_zero
    intro j _
    rw [eval_mul, vanish_derivative (repeated_factor P s n h) j.val
      (lt_of_lt_of_le j.isLt hm), mul_zero]
  rw [cert, eval_one] at hv
  exact one_ne_zero hv

#print axioms block
#print axioms strength
#print axioms window_gain
#print axioms gain_test
#print axioms weight_count
#print axioms high_count
#print axioms transport
#print axioms repeated_factor
#print axioms lower_order
#print axioms vanish_derivative
#print axioms exclusion

-- A short consecutive interval is enough. Aggregate its weights directly.
theorem interval_count (m L g W : ℝ) (hm : 0 < m) (hL : 0 < L)
    (h : ((43*m*L ≤ 100*W) ∧ (4*W ≤ 4*g*L + (m-g)*L)) ∨
         ((95*m*L ≤ 100*W) ∧ (10*W ≤ 10*g*L + 9*(m-g)*L))) :
    m ≤ 5*g := by
  apply le_of_mul_le_mul_right _ hL
  rcases h with ⟨ha,hb⟩ | ⟨ha,hb⟩ <;> linarith [mul_pos hm hL]

theorem column_factor {J : Type} [Fintype J] (R : J → ℚ[X])
    (n : ℚ) (i : J) (h : (R i).eval n = 0) :
    (∏ j, R j).eval n = 0 := by
  rw [eval_prod]
  exact Finset.prod_eq_zero (Finset.mem_univ i) h

theorem two_groups {J : Type} [Fintype J] (P : I → ℚ[X]) (R : J → ℚ[X])
    (n : ℚ) (i : I) (j : J) (hi : (P i).eval n = 0) (hj : (R j).eval n = 0)
    (U V : ℚ[X])
    (cert : U * (∏ a, P a) + V * (∏ b, R b) = 1) : False := by
  have h := congrArg (fun p : ℚ[X] => eval n p) cert
  simp only [eval_add, eval_mul, column_factor P n i hi,
    column_factor R n j hj, mul_zero, zero_add, eval_one] at h
  exact zero_ne_one h

theorem window_cap (k b a B s t : ℝ) (hk : 0 ≤ k) (hb : 0 < b)
    (hA : a ≤ 24) (hB : 0 < B) (hs : 0 ≤ s) (ht : 0 ≤ t)
    (hc : t * (8*B*s+b) ≤ 8*B*a*k*b) :
    s*t ≤ a*k*b ∧ t ≤ 192*k*B := by
  constructor
  · apply le_of_mul_le_mul_left _ (show 0 < 8*B by positivity)
    linarith only [hc, mul_nonneg ht hb.le]
  · apply le_of_mul_le_mul_right _ hb
    have u : 0 ≤ 8*B*k*b := by positivity
    have v : 0 ≤ t*(8*B*s) := by positivity
    linarith only [hc,v,mul_le_mul_of_nonneg_right hA u]

#print axioms interval_count
#print axioms column_factor
#print axioms two_groups
#print axioms window_cap

-- Bound either branch of the clamped block count, before the size comparison.
theorem clamp_blocks (h b k W u B : ℝ) (hh : 4194304 ≤ h)
    (hk : 0 < k) (hw : 4194304*k ≤ W*h) (hb : b*h ≤ W)
    (hu : 4194304*u ≤ min h (b*h^2/k)) (hB : B = max 1 u) :
    4194304*B ≤ h ∧ 4194304*k*B ≤ W*h := by
  have h1 := (le_min_iff.mp hu).1
  have h2 := (le_div_iff₀ hk).mp (le_min_iff.mp hu).2
  rw [hB]
  rcases le_total 1 u with q | q
  · rw [max_eq_right q]
    have h3 := mul_le_mul_of_nonneg_right hb (show 0 ≤ h by linarith)
    exact ⟨h1, by linarith only [h2, h3]⟩
  · rw [max_eq_left q]
    constructor <;> linarith

theorem box_slack (k b h B s t N J : ℝ)
    (hk : 0 < k) (hb : 0 < b) (hh : 0 < h) (ht : 0 ≤ t)
    (hB : 4194304*B ≤ h) (hst : s*t ≤ 24*k*b) (htB : t ≤ 192*k*B)
    (hd : 44*k^2 ≤ 100*(N-s*t)) (hJ : k*b*h ≤ 5*J) :
    10*k*s*t^2 < (N-s*t)*J := by
  have h0 : 0 < J := by linarith [show 0 < k*b*h by positivity]
  have c1 := mul_le_mul_of_nonneg_left hst (show 0 ≤ k*t by positivity)
  have c2 := mul_le_mul_of_nonneg_left htB (show 0 ≤ k^2*b by positivity)
  have c3 := mul_le_mul_of_nonneg_left hB (show 0 ≤ k^3*b by positivity)
  have c4 := mul_le_mul_of_nonneg_left hJ (show 0 ≤ k^2 by positivity)
  have c5 := mul_le_mul_of_nonneg_right hd h0.le
  linarith only [c1,c2,c3,c4,c5,show 0 < k^3*b*h by positivity]

#print axioms clamp_blocks
#print axioms box_slack

-- The following checks isolate the rounding, dimension and size arguments
-- for the variable contact orders. All supplied inequalities are explicit.
theorem variable_slack (δ k D N T : ℝ) (hd : 0 < δ) (hu : δ ≤ 1/4)
    (hk : 0 < k) (hD : 0 < D) (hN : k*D*(1-δ/16) ≤ N)
    (hT : T*(1+δ/2) ≤ k*D) : δ*k*D/4 ≤ N-T := by
  apply le_of_mul_le_mul_right _ (show 0 < 1+δ/2 by positivity)
  have n := mul_le_mul_of_nonneg_right hN (show 0 ≤ 1+δ/2 by positivity)
  have x := mul_le_mul_of_nonneg_right hu (show 0 ≤ δ*k*D by positivity)
  linarith only [n,hT,x,show 0 < δ*k*D by positivity]

theorem weighted_rounding (a S E Q B : ℝ)
    (hE : 0 < E) (hc : S^2 ≤ a*E) (hq : Q ≤ 4*a)
    (hr : 4*a*E-S^2 ≤ B*S) :
    3*Q*E ≤ 4*B*S := by
  linarith only [hc, hr, mul_le_mul_of_nonneg_right hq hE.le]

theorem square_budget (k D S E u V : ℝ) (hE : 0 < E)
    (hk : 0 < k) (hD : 0 < D) (hv : 0 ≤ V)
    (hu : 3*k*E ≤ 8*u*S)
    (hb : 9*S^2*u^2*V ≤ 64*D^2*k^2*E) :
    V*E ≤ 51*D^2 := by
  have z := mul_self_le_mul_self (show 0 ≤ 3*k*E by positivity) hu
  have z' := mul_le_mul_of_nonneg_right z hv
  apply le_of_mul_le_mul_left _ (show 0 < k^2*E by positivity)
  linarith only [z', hb, show 0 < D^2*k^2*E by positivity]

theorem rounded_gain (δ D u v : ℝ) (hd : 0 < δ) (hx : δ ≤ 1/4)
    (hu : δ ≤ u) (hD : 0 < D) (hk : 16 ≤ δ*D)
    (hc : D*(1+u) ≤ (v+1)*(1+u/2)) :
    D*(1+δ/4) ≤ v := by
  have h : 0 < u := lt_of_lt_of_le hd hu
  apply le_of_mul_le_mul_right _ (show 0 < 1+u/2 by positivity)
  have p := mul_le_mul_of_nonneg_right hx (show 0 ≤ D*u by positivity)
  have q := mul_le_mul_of_nonneg_right hu hD.le
  have z := mul_le_mul_of_nonneg_right hk h.le
  linarith only [hc,p,q,z,hk]

theorem variable_vanish (δ E L D J v : ℝ)
    (hd : 0 < δ) (he : 0 < E) (hd' : δ ≤ 1/4) (he' : E ≤ 1) (hD : 0 < D)
    (hen : 16384 < δ^2*E*L) (hJ : δ*E*J ≤ 2048*D)
    (hv : v ≤ D*L+2*D+J+δ*D*L/16) : v < D*L+δ*D*L/4 := by
  have h0 := mul_le_mul_of_nonneg_left he' hd.le
  have h1 := mul_le_mul_of_nonneg_right (show δ*E ≤ 1 by linarith) hD.le
  have h2 := mul_lt_mul_of_pos_right hen hD
  have h3 := mul_le_mul_of_nonneg_right hv (show 0 ≤ δ*E by positivity)
  apply lt_of_mul_lt_mul_left _ (show 0 ≤ δ*E by positivity)
  linarith only [h1,h2,h3,hJ,hD]

#print axioms variable_slack
#print axioms weighted_rounding
#print axioms square_budget
#print axioms rounded_gain
#print axioms variable_vanish
end Erdos686.Windows
