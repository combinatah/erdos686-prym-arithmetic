import Mathlib.Algebra.GCDMonoid.Nat
import Mathlib.Algebra.GCDMonoid.Finset
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Prod
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

namespace Erdos686.Midpoint
open scoped Function
variable {I J : Type} [Fintype I] [Fintype J]

def ev {K : Type} [CommRing K] (p x : J → K) : K := ∑ j, p j * x j

def liftZ (p : J → ℤ) : J → ℝ := fun j => (p j : ℝ)

theorem ev_cast (p z : J → ℤ) :
    ev (liftZ p) (liftZ z) = ((ev p z : ℤ) : ℝ) := by
  simp [ev, liftZ]

theorem transport (A : I → J → ℤ) (p : J → ℤ) (r : I → ℤ)
    (hc : Pairwise (IsCoprime on r))
    (hm : ∀ i j, r i ∣ p j - A i j)
    (z : J → ℤ) (hz : ∀ i, ev (A i) z = 0) :
    (∏ i, r i) ∣ ev p z := by
  apply Fintype.prod_dvd_of_coprime hc
  intro i
  rw [← sub_zero (ev p z), ← hz i]
  unfold ev
  rw [← Finset.sum_sub_distrib]
  exact Finset.dvd_sum fun j _ => by
    rw [← sub_mul]
    exact dvd_mul_of_dvd_left (hm i j) _

theorem half_gap (R : ℝ) (hR : 0 < R) (a : ℤ) :
    R / 2 ≤ |R / 2 - R * (a : ℝ)| := by
  rcases le_or_gt a 0 with ha | ha
  · have h : (a : ℝ) ≤ 0 := by exact_mod_cast ha
    linarith [le_abs_self (R / 2 - R * (a : ℝ)), mul_nonpos_of_nonneg_of_nonpos hR.le h]
  · have h : (1 : ℝ) ≤ (a : ℝ) := by exact_mod_cast (show 1 ≤ a by omega)
    linarith [neg_le_abs (R / 2 - R * (a : ℝ)), mul_le_mul_of_nonneg_left h hR.le]

theorem dual (p x y : J → ℝ) (B : ℝ) (hb : ∀ j, |p j| ≤ B) :
    |ev p x - ev p y| ≤ B * ∑ j, |x j - y j| := by
  unfold ev
  rw [← Finset.sum_sub_distrib, Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  rw [← mul_sub, abs_mul]
  exact mul_le_mul_of_nonneg_right (hb j) (abs_nonneg _)

theorem scale (p x : J → ℝ) (c : ℝ) :
    ev p (fun j => c * x j) = c * ev p x := by
  unfold ev
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => by ring

-- u can be any bounded representative of the evaluation on the real kernel.
theorem obstruction (A : I → J → ℤ) (p : J → ℤ) (r : I → ℤ)
    (hc : Pairwise (IsCoprime on r))
    (hm : ∀ i j, r i ∣ p j - A i j)
    (hR : 0 < ((∏ i, r i : ℤ) : ℝ))
    (u : J → ℝ) (B : ℝ) (hb : ∀ j, |u j| ≤ B)
    (hu : ∀ x : J → ℝ, (∀ i, ev (liftZ (A i)) x = 0) → ev u x = ev (liftZ p) x)
    (w : J → ℝ) (hw : ∀ i, ev (liftZ (A i)) w = 0) (hp : ev (liftZ p) w ≠ 0) :
    ∃ x : J → ℝ, (∀ i, ev (liftZ (A i)) x = 0) ∧
      ∀ z : J → ℤ, (∀ i, ev (A i) z = 0) →
      ((∏ i, r i : ℤ) : ℝ) / 2 ≤ B * ∑ j, |x j - (z j : ℝ)| := by
  let R : ℝ := ((∏ i, r i : ℤ) : ℝ)
  let c := R / 2 / ev (liftZ p) w
  let x : J → ℝ := fun j => c * w j
  have hx : ∀ i, ev (liftZ (A i)) x = 0 := by
    intro i
    rw [show x = (fun j => c * w j) from rfl, scale, hw, mul_zero]
  refine ⟨x, hx, ?_⟩
  intro z hz
  have hZ : ∀ i, ev (liftZ (A i)) (liftZ z) = 0 := by
    intro i
    rw [ev_cast, hz, Int.cast_zero]
  have he : ev (liftZ p) x = R / 2 := by
    unfold x
    rw [scale]
    exact div_mul_cancel₀ _ hp
  obtain ⟨a,ha⟩ := transport A p r hc hm z hz
  have hd := dual u x (liftZ z) B hb
  rw [hu x hx, hu _ hZ, he, ev_cast, ha, Int.cast_mul] at hd
  exact (half_gap R hR a).trans hd

#print axioms transport
#print axioms half_gap
#print axioms dual
#print axioms scale
#print axioms obstruction

-- Exact cancellation after clearing the first two nonzero-order slots.
theorem jet_two (r u a b : ℤ) (t : ℕ) (hr : r ≠ 0) (hu : IsCoprime r u)
    (h : r^(t+2) ∣ (r*u)^t * (a + r*u*b)) :
    r^2 ∣ a + r*u*b := by
  apply (hu.pow (m := 2) (n := t)).dvd_of_dvd_mul_left
  obtain ⟨v,hv⟩ := h
  refine ⟨v, ?_⟩
  apply mul_left_cancel₀ (pow_ne_zero t hr)
  rw [← mul_assoc, ← mul_pow, hv, pow_add, mul_assoc]

theorem jet_one (r u a b : ℤ) (t : ℕ) (hr : r ≠ 0) (hu : IsCoprime r u)
    (h : r^(t+2) ∣ (r*u)^t * (a + r*u*b)) : r ∣ a := by
  have h2 := jet_two r u a b t hr hu h
  have h1 : r ∣ a + r*u*b := dvd_trans (by rw [sq]; exact dvd_mul_right r r) h2
  simpa using dvd_sub h1 (dvd_mul_of_dvd_left (dvd_mul_right r u) b)

theorem tangent (r u v a b c d : ℤ) (hu : IsCoprime r u)
    (hf : r ∣ a*u+b*v) (hg : r ∣ c*u+d*v) : r ∣ a*d-b*c := by
  apply hu.dvd_of_dvd_mul_right
  rw [show (a*d-b*c)*u = (a*u+b*v)*d - (c*u+d*v)*b by ring]
  exact dvd_sub (dvd_mul_of_dvd_left hf _) (dvd_mul_of_dvd_left hg _)

-- Simultaneous second-order test. The same unknown increment occurs in both.
theorem coupled (r u a b c d : ℤ)
    (hf : r^2 ∣ a+r*u*b) (hg : r^2 ∣ c+r*u*d) : r^2 ∣ a*d-b*c := by
  rw [show a*d-b*c = (a+r*u*b)*d - (c+r*u*d)*b by ring]
  exact dvd_sub (dvd_mul_of_dvd_left hf _) (dvd_mul_of_dvd_left hg _)

theorem aggregate (r D : I → ℤ) (hc : Pairwise (IsCoprime on r))
    (h : ∀ i, r i ^ 2 ∣ D i) (M : ℤ) (hm : ∀ i, D i ∣ M) :
    (∏ i, r i)^2 ∣ M := by
  rw [sq, ← Finset.prod_mul_distrib]
  apply Fintype.prod_dvd_of_coprime
  · intro i j hij
    change IsCoprime (r i * r i) (r j * r j)
    rw [← sq, ← sq]
    exact (hc hij).pow
  · intro i
    rw [← sq]
    exact dvd_trans (h i) (hm i)

#print axioms jet_two
#print axioms jet_one
#print axioms tangent
#print axioms coupled
#print axioms aggregate

theorem exclude (r u a b c d : I → ℤ) (t s : I → ℕ)
    (hc : Pairwise (IsCoprime on r))
    (hr : ∀ i, r i ≠ 0) (hu : ∀ i, IsCoprime (r i) (u i))
    (hf : ∀ i, (r i)^(t i + 2) ∣ (r i*u i)^(t i) * (a i + r i*u i*b i))
    (hg : ∀ i, (r i)^(s i + 2) ∣ (r i*u i)^(s i) * (c i + r i*u i*d i))
    (M : ℤ) (hm : ∀ i, a i*d i-b i*c i ∣ M)
    (hp : 0 < M) (hs : M < (∏ i, r i)^2) : False := by
  have h : ∀ i, r i ^ 2 ∣ a i*d i-b i*c i := by
    intro i
    exact coupled _ (u i) _ _ _ _
      (jet_two _ _ _ _ _ (hr i) (hu i) (hf i))
      (jet_two _ _ _ _ _ (hr i) (hu i) (hg i))
  exact (not_le_of_gt hs) (Int.le_of_dvd hp (aggregate r _ hc h M hm))

#print axioms exclude



def capacity (a b : J → ℤ) : ℤ :=
  Finset.univ.gcd fun q : J × Option J =>
    match q.2 with
    | none => a q.1 ^ 2
    | some j => a q.1 * b j - b q.1 * a j

theorem lcm_bound (r u : I → ℤ) (a b : I → J → ℤ) (t : I → J → ℕ)
    (hc : Pairwise (IsCoprime on r))
    (hr : ∀ i, r i ≠ 0) (hu : ∀ i, IsCoprime (r i) (u i))
    (hf : ∀ i j, (r i)^(t i j + 2) ∣
       (r i*u i)^(t i j) * (a i j + r i*u i*b i j)) :
    (∏ i, r i)^2 ∣ Finset.univ.lcm (fun i => capacity (a i) (b i)) := by
  apply aggregate r (fun i => capacity (a i) (b i)) hc
  · intro i
    apply Finset.dvd_gcd
    rintro ⟨j, _ | l⟩ _
    · exact pow_dvd_pow_of_dvd (jet_one _ _ _ _ _ (hr i) (hu i) (hf i j)) 2
    · exact coupled _ (u i) _ _ _ _
        (jet_two _ _ _ _ _ (hr i) (hu i) (hf i j))
        (jet_two _ _ _ _ _ (hr i) (hu i) (hf i l))
  · intro i
    exact Finset.dvd_lcm (Finset.mem_univ i)

#print axioms lcm_bound
theorem size_exclusion (r u : I → ℤ) (a b : I → J → ℤ) (t : I → J → ℕ)
    (hc : Pairwise (IsCoprime on r))
    (hr : ∀ i, r i ≠ 0) (hu : ∀ i, IsCoprime (r i) (u i))
    (hf : ∀ i j, (r i)^(t i j + 2) ∣
       (r i*u i)^(t i j) * (a i j + r i*u i*b i j)) 
    (B N : ℤ)
    (hpos : 0 < Finset.univ.lcm (fun i => capacity (a i) (b i)))
    (hsize : N ≤ (∏ i, r i)^2 * B^2)
    (hsmall : Finset.univ.lcm (fun i => capacity (a i) (b i)) * B^2 < N) :
    False := by
  have h := Int.le_of_dvd hpos (lcm_bound r u a b t hc hr hu hf)
  exact (not_le_of_gt hsmall) (hsize.trans (mul_le_mul_of_nonneg_right h (sq_nonneg B)))

#print axioms size_exclusion
end Erdos686.Midpoint
