import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp

/- Selected arithmetic and growth steps. No sheaf theory is assumed to be formalized. -/
namespace Erdos686.LastMinimum

theorem degree_room (k q t : ℤ) (hk : 0 ≤ k) (hq : 3*q ≤ k^2)
    (ht : 40*t ≥ 69*k-120) :
    20*(k*t-(k^2-3*k+2*q)) ≥ k^2 := by
  nlinarith only [hq,mul_le_mul_of_nonneg_left ht hk,sq_nonneg k]

theorem many_lines (k v b : ℤ) (hk : 100 ≤ k) (hv : 200*v ≤ k)
    (hb : 200*b ≤ k) :
    25*(k*(v+1)+b) ≤ k^2 := by
  have hk0 : 0 ≤ k := by omega
  nlinarith only [mul_le_mul_of_nonneg_left hv hk0,
    mul_le_mul_of_nonneg_left hk hk0,hb,hk0]

theorem growth_steps (k u b : ℕ) (hu : 200*u ≤ k) :
    u-b ≤ k/40 := by omega

theorem degree_after_product (k a b : ℕ) (h : a+b ≤ 7*k/4)
    (hk : 0 < k) (ha : k ≤ a) : b < k := by omega

theorem no_infinity (k b r : ℕ) (hk : 0 < k) (hb : 200*b ≤ k)
    (hr : k ≤ 2*r) : b < r := by omega

theorem growth_once (n r k z : ℕ) (h : r ≤ n) (hz : z ≥ r+k+1) :
    n+k-z ≤ (n-r)-1 := by omega

theorem growth_iterated (v : ℕ → ℕ) (h : ∀ i, v (i+1) ≤ v i - 1)
    (n : ℕ) : v n ≤ v 0 - n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hs := h n
    omega

theorem quotient_exact (n q u b : ℕ) (h : 2*q+u ≤ n) (hb : b ≤ u) :
    (n-2*q-b) - (n-2*q-u) = u-b := by omega

theorem span_steps (b i : ℕ) (hi : 1+i ≤ b) : i ≤ b-1 := by omega

theorem strict_mass (k H d J error R : ℤ)
    (hh : 0 ≤ H) (hd : 4*d ≤ 7*k)
    (hsize : 2*R ≤ J+d*H+error) (hr : 32*R ≥ 31*k*H)
    (he : 16*error ≤ k*H) : 8*J ≥ k*H := by
  nlinarith only [mul_le_mul_of_nonneg_right hd hh,hsize,hr,he]

theorem omitted_slack (k a h t : ℤ) (hk : 0 ≤ k) (hs : 3*a*h ≥ 4*k^2)
    (ht : 40*t ≥ (40*a-11)*k-120) :
    20*(k*t-(k^2-3*k+a*(k^2-h))) ≥ k^2 := by
  nlinarith only [hs,mul_le_mul_of_nonneg_left ht hk,sq_nonneg k]

theorem two_top_layers (k i j v a t : ℕ) (hi : i < k) (hj : j < k)
    (ht : (a-1)*k ≤ t) (htop : t < i+j+v*k) : a ≤ v+2 := by
  by_contra! bad
  have hv : v+2 ≤ a-1 := by omega
  have hmul := Nat.mul_le_mul_right k hv
  rw [Nat.add_mul] at hmul
  omega

theorem truncation_defect (a k h r : ℕ) (hr : r ≤ 2*k^2)
    (hf : r ≤ a*h) : a*h ≤ (a*h-r) + 2*k^2 := by omega

theorem higher_mass (a k H d R T e : ℤ) (hh : 0 ≤ H)
    (hd : 4*d ≤ (4*a-1)*k) (hc : 16*(a*k*H-a*R) ≤ k*H)
    (he : 16*e ≤ k*H) (ht : 16*T ≤ k*H) (hpos : 0 < k*H) :
    T+d*H+e < a*R := by
  nlinarith only [mul_le_mul_of_nonneg_right hd hh,hc,he,ht,hpos]

variable {R : Type*} [Field R]

theorem two_jets (x u a b : R) (hb : b ≠ 0) :
    x*a + ((u-x*a)/b)*b = u := by
  field_simp
  ring

theorem rank_one_correction (x y a b : R) (hb : b ≠ 0) :
    x-(x*a/b)*y + (x*a)*(y/b) = x := by
  field_simp
  ring

#print axioms degree_room
#print axioms many_lines
#print axioms growth_steps
#print axioms degree_after_product
#print axioms no_infinity
#print axioms growth_once
#print axioms growth_iterated
#print axioms quotient_exact
#print axioms span_steps
#print axioms strict_mass
#print axioms omitted_slack
#print axioms two_top_layers
#print axioms truncation_defect
#print axioms higher_mass
#print axioms two_jets
#print axioms rank_one_correction
end Erdos686.LastMinimum
