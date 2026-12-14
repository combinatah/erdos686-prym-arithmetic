import Mathlib.Basic.Real.Basic
import Mathlib.Data.Rat.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.Algebra.Polynomial.Derivative

namespace Erdos686.Overlap
open Polynomial

def quad (k y : ℤ) : ℤ := 3*y^2 + (9-2*k)*y + (6-3*k-k^2)
def B (k : ℤ) : ℤ := 2*k-9
def C0 (k : ℤ) : ℤ := 3*(6-3*k-k^2)
def disc (k : ℤ) : ℤ := 16*k^2+9

theorem shift_identity (k y : ℤ) :
    (y+k+1)*(y+k+2)-4*(y+1)*(y+2) = -quad k y := by
  unfold quad
  ring

theorem discriminant (k : ℤ) : (B k)^2 - 4*C0 k = disc k := by
  unfold B C0 disc
  ring

theorem nonsquare (k : ℤ) (hk : 2 ≤ k) : ¬ IsSquare (disc k) := by
  rintro ⟨a,h⟩
  have e : |a|^2 = 16*k^2+9 := by rw [sq_abs, sq, ← h]; rfl
  rcases le_or_gt |a| (4*k) with h0 | h0
  · nlinarith [abs_nonneg a]
  · have h1 : 4*k+1 ≤ |a| := by omega
    nlinarith

theorem no_integer_root (k y : ℤ) (hk : 2 ≤ k) : quad k y ≠ 0 := by
  intro hy
  apply nonsquare k hk
  refine ⟨6*y-(2*k-9), ?_⟩
  unfold quad at hy
  unfold disc
  linarith

-- Pairs represent a + b*r, with r^2 = B*r-C0.
abbrev Pair := ℤ × ℤ
def normQ (k : ℤ) (v : Pair) : ℤ :=
  v.1^2 + B k*v.1*v.2 + C0 k*v.2^2

def step (k z : ℤ) (v : Pair) : Pair :=
  (z*v.1-C0 k*v.2, v.1+(z+B k)*v.2)

def steps (k z : ℤ) (v : Pair) : ℕ → Pair
| 0 => v
| t+1 => step k z (steps k z v t)

theorem norm_step (k j : ℤ) (v : Pair) :
    normQ k (step k (3*j) v) = 3*quad k (-j)*normQ k v := by
  simp only [normQ, step, B, C0, quad]
  ring

theorem norm_steps (k j : ℤ) (v : Pair) (t : ℕ) :
    normQ k (steps k (3*j) v t) = (3*quad k (-j))^t * normQ k v := by
  induction t with
  | zero => simp [steps]
  | succ t ih => rw [steps, norm_step, ih, pow_succ]; ring

theorem norm_anisotropic (k : ℤ) (hk : 2 ≤ k) (v : Pair)
    (h : normQ k v = 0) : v = (0,0) := by
  rcases v with ⟨a,b⟩
  simp only [normQ] at h
  by_cases hb : b = 0
  · subst b
    simp at h
    simp [h]
  have he : (2*a+B k*b)^2 = disc k*b^2 := by
    rw [← discriminant]
    linarith
  exfalso
  apply nonsquare k hk
  apply Rat.isSquare_intCast_iff.mp
  refine ⟨((2*a+B k*b : ℤ) : ℚ)/(b : ℚ), ?_⟩
  have hbq : (b : ℚ) ≠ 0 := by exact_mod_cast hb
  have heq : ((↑(2*a+B k*b : ℤ) : ℚ))^2 = (disc k : ℚ)*(b : ℚ)^2 := by
    exact_mod_cast he
  rw [← sq, div_pow, heq]
  field_simp

theorem norm_dvd (k j p u : ℤ) (v w : Pair) (t : ℕ)
    (hp : p ∣ quad k (-j)) (hu : IsCoprime p u)
    (hloc : (u*v.1,u*v.2) = steps k (3*j) w t) :
    p^t ∣ normQ k v := by
  have hn : u^2 * normQ k v = (3*quad k (-j))^t * normQ k w := by
    rw [← norm_steps, ← hloc]
    simp only [normQ]
    ring
  have hc : IsCoprime (p^t) (u^2) := hu.pow
  apply hc.dvd_of_dvd_mul_left
  rw [hn]
  exact dvd_mul_of_dvd_left (pow_dvd_pow_of_dvd (dvd_mul_of_dvd_right hp 3) t) _

theorem force_zero (k j p u : ℤ) (v w : Pair) (t : ℕ) (hk : 2 ≤ k)
    (hp : p ∣ quad k (-j)) (hu : IsCoprime p u)
    (hloc : (u*v.1,u*v.2) = steps k (3*j) w t)
    (hsmall : |normQ k v| < p^t) : v = (0,0) := by
  apply norm_anisotropic k hk
  have hd := norm_dvd k j p u v w t hp hu hloc
  by_contra h
  have ha : p^t ∣ |normQ k v| := by
    rcases le_total 0 (normQ k v) with h0 | h0
    · rwa [abs_of_nonneg h0]
    · rw [abs_of_nonpos h0]
      exact dvd_neg.mpr hd
  exact (not_le.mpr hsmall) (Int.le_of_dvd (abs_pos.mpr h) ha)

theorem mass_fraction (W m h r s : ℝ) (_hh : 0 < h)
    (l : 2*m*h-s ≤ W) (u : W ≤ 9/8*m*h+2*r*h+s) :
    7*m*h ≤ 16*r*h + 16*s := by
  linarith

theorem derivative_survivor (f q : ℚ[X]) (a : ℕ) (h : f^(a+1) ∣ q) :
    f^a ∣ derivative q := by
  obtain ⟨v,rfl⟩ := h
  rw [derivative_mul, derivative_pow_succ, pow_succ]
  apply dvd_add
  · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_left _ _) _) _
  · exact dvd_mul_of_dvd_left (dvd_mul_right _ _) _

theorem persists (f q : ℚ[X]) (a : ℕ) (h : f^(a+1) ∣ q) (j : ℕ) (hj : j ≤ a) :
    f ∣ (derivative^[j]) q := by
  induction j generalizing a q with
  | zero => exact (dvd_pow_self _ (Nat.succ_ne_zero a)).trans h
  | succ j ih =>
    cases a with
    | zero => omega
    | succ a =>
      rw [Function.iterate_succ_apply]
      exact ih (derivative q) a (derivative_survivor _ _ _ h) (by omega)

#print axioms shift_identity
#print axioms discriminant
#print axioms nonsquare
#print axioms no_integer_root
#print axioms norm_step
#print axioms norm_steps
#print axioms norm_anisotropic
#print axioms norm_dvd
#print axioms force_zero
#print axioms mass_fraction
#print axioms derivative_survivor
#print axioms persists
end Erdos686.Overlap
