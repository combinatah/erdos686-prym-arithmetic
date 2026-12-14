import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

namespace Erdos686.Isolation

theorem tangent (p q u v w : ℤ) :
    q^2*u-2*p*q*v+p^2*w = q*(q*u-p*v)-p*(q*v-p*w) := by ring

theorem small_remainder (p q t b a g : ℤ) (h : b*q=p*t+2*a) :
    ((b-a*g^2)*p^2-b*q^2)+2*a*q = p*((b-a*g^2)*p-t*q) := by
  linear_combination -q*h

theorem determinant (p q b B d : ℤ) :
    q^2*(b*B-d^2) = -B*(B*p^2-b*q^2) +
      2*(B*p-d*q)*B*p-(B*p-d*q)^2 := by ring

theorem denominator (h i j p q : ℤ) :
    j ∣ h*j^2*p-h*i*j*q := by
  exact ⟨h*(j*p-i*q), by ring⟩

theorem slope (p q t a b g : ℝ) (h : b*q=p*t+2*a) :
    q*((b-a*g^2)*p^2-b*q^2) =
      p*t*(p^2-q^2)-a*g^2*p^2*q+2*a*(p^2-q^2) := by
  linear_combination (p^2-q^2)*h

#print axioms tangent
#print axioms small_remainder
#print axioms determinant
#print axioms denominator
#print axioms slope
end Erdos686.Isolation
