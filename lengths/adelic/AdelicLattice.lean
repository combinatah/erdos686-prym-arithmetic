import Mathlib

/-! Candidate formalization. Not kernel-checked in the present environment. -/
namespace Erdos686.AdelicLattice

def disp (d i j : ℤ) : ℤ := d+i-j

theorem disp_minor (d i j r s : ℤ) :
    disp d i j * disp d r s - disp d i s * disp d r j =
      (r-i)*(s-j) := by
  unfold disp
  ring

theorem unit_minor (d i j : ℤ) :
    disp d i j * disp d (i+1) (j+1) -
      disp d i (j+1) * disp d (i+1) j = 1 := by
  unfold disp
  ring

def shiftProd : List ℤ → ℤ → ℤ
  | [], _ => 1
  | a :: xs, x => (x+a) * shiftProd xs x

theorem shiftProd_linear (xs : List ℤ) (x : ℤ) :
    ∃ w : ℤ, shiftProd xs x = shiftProd xs 0 + x*w := by
  induction xs with
  | nil => exact ⟨0, by simp [shiftProd]⟩
  | cons a xs ih =>
    obtain ⟨w, hw⟩ := ih
    refine ⟨shiftProd xs 0 + (x+a)*w, ?_⟩
    simp only [shiftProd, hw, zero_add]
    ring

theorem tangent_dvd (xs ys : List ℤ) (x y q : ℤ)
    (hx : q ∣ x) (hy : q ∣ y)
    (he : x * shiftProd xs x = 4 * (y * shiftProd ys y)) :
    q^2 ∣ shiftProd xs 0 * x - 4 * shiftProd ys 0 * y := by
  obtain ⟨a, ha⟩ := shiftProd_linear xs x
  obtain ⟨b, hb⟩ := shiftProd_linear ys y
  obtain ⟨u, hu⟩ := hx
  obtain ⟨v, hv⟩ := hy
  refine ⟨4*v^2*b-u^2*a, ?_⟩
  rw [ha, hb, hu, hv] at he
  rw [hu, hv]
  linear_combination he

theorem transport_dvd (q x y : ℤ) (hx : q ∣ x) (hy : q ∣ y) :
    q ∣ x-y := by
  obtain ⟨a, ha⟩ := hx
  obtain ⟨b, hb⟩ := hy
  exact ⟨a-b, by rw [ha,hb]; ring⟩

theorem local_normal (q U V C E r s t : ℤ)
    (hunit : s*C+t*q=1) (hr : q ∣ C*r+E) :
    (q ∣ U ∧ q ∣ V ∧ q^2 ∣ C*V+E*U) ↔
      (q ∣ U ∧ q^2 ∣ V-r*U) := by
  obtain ⟨a, ha⟩ := hr
  constructor
  · rintro ⟨hU,hV,hW⟩
    obtain ⟨u, hu⟩ := hU
    obtain ⟨v, hv⟩ := hV
    obtain ⟨w, hw⟩ := hW
    refine ⟨⟨u,hu⟩, ⟨s*(w-a*u)+t*(v-r*u), ?_⟩⟩
    rw [hu,hv] at hw ⊢
    linear_combination -(q*(v-r*u))*hunit + s*hw - s*q*u*ha
  · rintro ⟨hU,hW⟩
    obtain ⟨u, hu⟩ := hU
    obtain ⟨w, hw⟩ := hW
    refine ⟨⟨u,hu⟩, ⟨r*u+q*w, ?_⟩, ⟨C*w+a*u, ?_⟩⟩
    · linear_combination hw + r*hu
    · linear_combination C*hw + q*u*ha + (C*r+E)*hu

theorem affine_shift (n d h j delta r : ℤ) :
    (d+delta*h)-r*(n+j*h) = d-r*n+(delta-r*j)*h := by ring

theorem basis_det (q r : ℤ) :
    q*(q^2*1-0*0)-0*(q*r*1-0*0)+0*(q*r*0-q^2*0) = q^3 := by ring

theorem small_multiple_zero (q z : ℤ) (hq : 0 < q) (hz : q ∣ z)
    (hlo : -q < z) (hhi : z < q) : z = 0 := by
  obtain ⟨w, hw⟩ := hz
  by_cases h : w = 0
  · simpa [h] using hw
  · have hs : w ≤ -1 ∨ 1 ≤ w := by omega
    rcases hs with hs | hs
    · have hb := mul_le_mul_of_nonneg_left hs (le_of_lt hq)
      exfalso
      nlinarith only [hw,hlo,hb]
    · have hb := mul_le_mul_of_nonneg_left hs (le_of_lt hq)
      exfalso
      nlinarith only [hw,hhi,hb]

#print axioms disp_minor
#print axioms unit_minor
#print axioms shiftProd_linear
#print axioms tangent_dvd
#print axioms transport_dvd
#print axioms local_normal
#print axioms affine_shift
#print axioms basis_det
#print axioms small_multiple_zero
end Erdos686.AdelicLattice
