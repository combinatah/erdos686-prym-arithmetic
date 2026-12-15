import Mathlib

/- Candidate supporting proofs. No Lean compiler was available in this session. -/
namespace Erdos686.PositiveCertificates

theorem deletion_identity (a A b B : ℤ) (h : a*A=4*b*B) :
    (4*b-a)*A=4*b*(A-B) := by
  linear_combination -h

theorem deletion_positive (a A b B : ℝ)
    (hb : 0 < b) (hA : 0 < A) (hB : 0 < B) (hBA : B < A)
    (h : a*A=4*b*B) : 0 < 4*b-a := by
  have h1 : 0 < 4*b := by positivity
  have h2 := mul_lt_mul_of_pos_left hBA h1
  by_contra hn
  have ha : 4*b ≤ a := by linarith
  have h3 := mul_le_mul_of_nonneg_right ha (le_of_lt hA)
  nlinarith only [h,h2,h3]

theorem positive_combination (a b u v : ℝ)
    (ha : 0 < a) (hb : 0 < b) (hu : 0 < u) (hv : 0 ≤ v) :
    0 < u*a+v*b := by positivity

theorem tangent_transfer (q C D A B x y s t : ℤ)
    (hunit : s*C+t*q^2=1) (ht : C*B+4*D*A=0)
    (h : q^2 ∣ C*x-4*D*y) : q^2 ∣ A*x+B*y := by
  obtain ⟨w,hw⟩ := h
  refine ⟨s*A*w+t*(A*x+B*y), ?_⟩
  linear_combination -(A*x+B*y)*hunit+s*A*hw+s*y*ht

theorem centered_example (x : ℤ) :
    16*(x*(x^2-16)*(x^2-6)) =
      x*(x^2-16)*(x^2-36) + 15*(x*(x^2-16)*(x^2-4)) := by ring

theorem derivative_example (x : ℤ) (h : x=0 ∨ x=4 ∨ x= -4) :
    (x^2-4)*(x^2-36) = -24*(x^2-6) := by
  rcases h with h|h|h <;> rw [h] <;> norm_num

#print axioms deletion_identity
#print axioms deletion_positive
#print axioms positive_combination
#print axioms tangent_transfer
#print axioms centered_example
#print axioms derivative_example
end Erdos686.PositiveCertificates
