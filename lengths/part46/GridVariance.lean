import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum

/-! Algebraic parts of the contact and variance argument.
    The geometric and analytic hypotheses remain in the manuscript. -/

namespace Erdos686.GridVariance

theorem pole_identity {R : Type*} [CommRing R] (x y k f : R)
    (n : ℕ) (h : (x-y)*k = f) :
    x^n*k = y^n*k + f * ∑ r ∈ Finset.range n, x^r * y^(n-1-r) := by
  rw [← h]
  linear_combination -k * (geom_sum₂_mul x y n)

-- If t divides the shifted branch Y in a quotient modulo t^n,
-- the divided difference has the claimed vanishing after multiplication.
theorem pole_clear {R : Type*} [CommRing R] (x y t k f : R) (n : ℕ)
    (h : (x-y)*k = f) (hu : t ∣ y) (hf : t^n ∣ f) : t^n ∣ x^n*k := by
  rw [pole_identity x y k f n h]
  exact dvd_add (dvd_mul_of_dvd_left (pow_dvd_pow_of_dvd hu n) _)
    (dvd_mul_of_dvd_left hf _)

-- Write the two coordinates as g*x, g*y with coprime cofactors.
theorem clear_gcd (x y g a d : ℤ) (n : ℕ) (h : IsCoprime x y)
    (hx : d ∣ (g*x)^n*a) (hy : d ∣ (g*y)^n*a) : d ∣ g^n*a := by
  have h' : IsCoprime (x^n) (y^n) := h.pow
  obtain ⟨u, v, hu⟩ := h'
  have e : g^n*a = u*((g*x)^n*a) + v*((g*y)^n*a) := by
    rw [mul_pow, mul_pow]
    linear_combination -g^n*a*hu
  rw [e]
  exact dvd_add (dvd_mul_of_dvd_right hx u) (dvd_mul_of_dvd_right hy v)

theorem reward (d : ℝ) (hd : 0 ≤ d) (hd' : d ≤ 1) :
    1+d/6 ≤ (1-d/8)*(1+49/100*d)-d/8 := by
  nlinarith [mul_nonneg hd (sub_nonneg.mpr hd')]

theorem positive_slack (d k D : ℝ) (hk : 0 ≤ k) (hd : 8*k ≤ d*D) :
    d*k*D/16 ≤ k*(D+1)-k*(k-1)/2-(1-d/8)*D*k := by
  nlinarith [mul_le_mul_of_nonneg_left hd hk]

theorem negative_slack (d k D A R : ℝ) (hk : 0 ≤ k)
    (hd : 8*k ≤ d*D) (hr : k*R ≤ A-d*k*D/4) :
    3*d*k*D/16 ≤ A-(k*R+k^2/2) := by
  nlinarith [mul_le_mul_of_nonneg_left hd hk]

theorem deficit (A Z R D d k : ℝ)
    (ha : D*d-k ≤ A-Z) (hr : A-d*D/4-1 ≤ R)
    (hk : 2 ≤ k) (hd : 8*k ≤ D*d) : d*D/2 ≤ R-Z := by
  linarith

theorem final_bound (V E t : ℝ)
    (hv : V ≤ ((34+2/34)^2+34^2)*t^2)
    (he : E ≤ 1+V+4*t^2) :
    V ≤ 2400*t^2 ∧ E ≤ 1+2400*t^2 := by
  constructor <;> nlinarith [sq_nonneg t]

#print axioms pole_identity
#print axioms pole_clear
#print axioms clear_gcd
#print axioms reward
#print axioms positive_slack
#print axioms negative_slack
#print axioms deficit
#print axioms final_bound
end Erdos686.GridVariance
