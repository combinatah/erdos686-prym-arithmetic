import Mathlib.Basic.Real.Basic
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.RankNullity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace Erdos686.Growth
open Module
variable {K V I : Type} [Field K] [AddCommGroup V] [Module K V]
  [FiniteDimensional K V] [Fintype I]

-- Interpolation on a set of additional points costs one dimension per point.
theorem residual [DecidableEq I] (W : Submodule K V) (ev : V →ₗ[K] (I → K))
    (hw : W ≤ LinearMap.ker ev)
    (sep : ∀ i, ∃ v, ∀ j, ev v j = if i = j then (1 : K) else 0)
    :
    Fintype.card I + finrank K W ≤ finrank K V := by
  choose v hv using sep
  have hs : Function.Surjective (W.liftQ ev hw) := by
    intro y
    refine ⟨Submodule.Quotient.mk (∑ i, y i • v i), ?_⟩
    rw [Submodule.liftQ_apply, map_sum]
    funext j
    simp [map_smul, Finset.sum_apply, hv, smul_eq_mul]
  have h := LinearMap.finrank_le_finrank_of_surjective hs
  rw [finrank_pi] at h
  exact (Nat.add_le_add_right h _).trans_eq W.finrank_quotient_add_finrank

-- Any u+1 independent multipliers give a nontrivial combination in W.
theorem annihilator (W : Submodule K V) (u : ℕ)
    (h : finrank K V ≤ finrank K W + u)
    (mul : (Fin (u+1) → K) →ₗ[K] V) :
    ∃ c, c ≠ 0 ∧ mul c ∈ W := by
  let f := W.mkQ.comp mul
  have hq := W.finrank_quotient_add_finrank
  have hlt : finrank K (V ⧸ W) < finrank K (Fin (u+1) → K) := by
    rw [finrank_pi, Fintype.card_fin]
    omega
  have hn : LinearMap.ker f ≠ ⊥ := LinearMap.ker_ne_bot_of_finrank_lt hlt
  obtain ⟨c,hc,hne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hn
  refine ⟨c,hne,?_⟩
  exact (Submodule.Quotient.mk_eq_zero W).mp (LinearMap.mem_ker.mp hc)

-- A nonempty set of binary leading monomials gains at least one on multiplication.
theorem shadow (S T : Finset ℕ) (hs : S.Nonempty)
    (h0 : ∀ a ∈ S, a ∈ T) (h1 : ∀ a ∈ S, a+1 ∈ T) :
    S.card + 1 ≤ T.card := by
  have hst : S ⊂ T := by
    refine ⟨fun a ha => h0 a ha, ?_⟩
    intro h
    have ha := h (h1 _ (S.max'_mem hs))
    have := Finset.le_max' S _ ha
    omega
  exact Finset.card_lt_card hst

-- a counts top directions, n counts all directions in that degree and below.
theorem triangular (a n : ℕ → ℕ) (h0 : n 0 = a 0) (hb : a 0 ≤ 1)
    (hn : ∀ i, n (i+1) = n i + a (i+1))
    (ha : ∀ i, 0 < a i → a i + 1 ≤ a (i+1)) (i : ℕ) :
    2 * n i ≤ a i * (a i + 1) := by
  induction i with
  | zero =>
    rw [h0]
    nlinarith
  | succ i ih =>
    rw [hn]
    by_cases hp : 0 < a i
    · have h := ha i hp
      nlinarith [Nat.mul_le_mul_left (a i + 1) h, Nat.mul_le_mul_left (a (i+1)) h]
    · have hz : a i = 0 := by omega
      rw [hz] at ih
      have he : n i = 0 := by omega
      rw [he]
      by_cases h : a (i+1) = 0
      · simp [h]
      · nlinarith [Nat.mul_le_mul_left (a (i+1)) (show 1 ≤ a (i+1) by omega)]

theorem forward (a n : ℕ → ℕ)
    (hn : ∀ i, n (i+1) = n i + a (i+1))
    (ha : ∀ i, 0 < a i → a i + 1 ≤ a (i+1))
    (i : ℕ) (hp : 0 < a i) (g : ℕ) :
    a i + g ≤ a (i+g) ∧
    2*n i + 2*g*a i + g*(g+1) ≤ 2*n (i+g) := by
  induction g with
  | zero => simp
  | succ g ih =>
    have hs := ha (i+g) (by omega)
    rw [← Nat.add_assoc i g 1, hn]
    constructor
    · omega
    · nlinarith [ih.2]

theorem incidence (n low high t u a g : ℕ)
    (shared : n ≤ low + u)
    (impose : high ≤ n + t)
    (growth : 2*low + 2*g*a + g*(g+1) ≤ 2*high) :
    2*g*a + g*(g+1) ≤ 2*t + 2*u := by omega

theorem no_square (t u a k g : ℕ) (hg : 0 < g) (gap : k + u < 2*a)
    (grid : t ≤ k*g)
    (inc : 2*(2*g)*a + (2*g)*(2*g+1) ≤ 2*t + 2*u) : False := by
  have h := Nat.mul_le_mul_right g (show k+u+1 ≤ 2*a by omega)
  nlinarith [Nat.mul_le_mul_left u (show 1 ≤ g by omega)]

#print axioms no_square
#print axioms residual
#print axioms annihilator
#print axioms shadow
#print axioms triangular
#print axioms forward
#print axioms incidence

-- The two jet rows A, B are combined with a coefficient c depending on the cell.
open scoped Function
theorem double_transport {J : Type} [Fintype J]
    (A B : I → J → ℤ) (p z : J → ℤ) (r c : I → ℤ)
    (hc : Pairwise (IsCoprime on r))
    (hm : ∀ i j, (r i)^2 ∣ p j - A i j - c i * B i j)
    (hA : ∀ i, ∑ j, A i j * z j = 0)
    (hB : ∀ i, ∑ j, B i j * z j = 0) :
    (∏ i, r i)^2 ∣ ∑ j, p j * z j := by
  rw [sq, ← Finset.prod_mul_distrib]
  apply Fintype.prod_dvd_of_coprime
  · intro i l h
    change IsCoprime (r i * r i) (r l * r l)
    rw [← sq, ← sq]
    exact (hc h).pow
  intro i
  rw [← sq]
  have h : (r i)^2 ∣ ∑ j, (p j - A i j - c i * B i j) * z j :=
    Finset.dvd_sum fun j _ => dvd_mul_of_dvd_left (hm i j) _
  simp only [sub_mul, mul_assoc, Finset.sum_sub_distrib, ← Finset.mul_sum,
    hA, hB, mul_zero, sub_zero] at h
  exact h

theorem small_value (R x : ℤ) (hd : R^2 ∣ x) (hs : |x| < R^2) : x = 0 := by
  by_contra hn
  have h : R^2 ∣ |x| := by
    rcases le_total 0 x with h | h
    · rwa [abs_of_nonneg h]
    · rw [abs_of_nonpos h]
      exact dvd_neg.mpr hd
  have ha := Int.le_of_dvd (abs_pos.mpr hn) h
  exact (not_le.mpr hs) ha

-- For the plane curve vanishing inequality, 2g_a-2 = k^2-3k.
theorem enough_degree (k q d u : ℕ) (hq : 3*q ≤ k*k)
    (hd : 7*k ≤ 4*d+3) (hk : 0 < k) (hu : u ≤ k) :
    k*k + 2*q + (u+1) < k*d + 3*k := by
  nlinarith [Nat.mul_le_mul_left k hd]

theorem projected_count (W : Submodule K V) [DecidableEq I]
    (ev : V →ₗ[K] (I → K)) (hw : W ≤ LinearMap.ker ev)
    (sep : ∀ i, ∃ v, ∀ j, ev v j = if i = j then (1 : K) else 0)
    (u : ℕ) (budget : finrank K V ≤ finrank K W + u) :
    Fintype.card I ≤ u := by
  have h := residual W ev hw sep
  omega

#print axioms double_transport
#print axioms small_value
#print axioms enough_degree
#print axioms projected_count

-- m is k times the factorial-normalized height in the application.
theorem deletion_margin (m L H k lost total kept price : ℝ)
    (hk0 : 0 ≤ k) (hl0 : 0 ≤ L) (hm : m = k * H) (hH : L ≤ 3 * H) (hp : 0 < m)
    (hdel : 96 * lost ≤ k) (ht : 32 * total ≥ 31 * m)
    (hk : total ≤ kept + lost * L)
    (ha : 32 * price ≤ 59 * m) :
    price < 2 * kept := by
  have h := mul_le_mul hdel hH hl0 hk0
  nlinarith

theorem codimension_budget (dimK dimW t b q : ℕ)
    (h : dimK*t ≤ dimW*t + 2*q*b) :
    (dimK-dimW)*t ≤ 2*q*b := by
  rw [Nat.sub_mul]
  omega

#print axioms deletion_margin
#print axioms codimension_budget
end Erdos686.Growth
