import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/- Dimension counts and the final arithmetic implication in the incidence note. -/
namespace Erdos686.Incidence

theorem one_block (s : ℤ) (hs : 1 ≤ s) :
    (s^2-1)*s^2*(s^2+1) < (s*s^2)*(s*s^2+3) := by
  have h : 0 < s^2*(3*s+1) :=
    mul_pos (by nlinarith) (by linarith)
  linarith only [h]

def v (s : ℤ) := s^2+1
def u (s M : ℤ) := (M+1)*v s
def D (s M : ℤ) := s*u s M + v s - 1

theorem slack (s M : ℤ) :
    (D s M+1)*(D s M+2) -
    (s^2*u s M*(u s M+1)+M*v s*(v s+1)+2*(s-1)*u s M*v s) =
    v s*(2*s^2+s*(M+1)+4) := by
  unfold D u v
  ring

theorem strict_budget (s M : ℤ) (hs : 1 ≤ s) (hm : 1 ≤ M) :
    s^2*u s M*(u s M+1)+M*v s*(v s+1)+2*(s-1)*u s M*v s <
    (D s M+1)*(D s M+2) := by
  have hv : 0 < v s := by unfold v; nlinarith
  have hp : 0 < s*(M+1) := mul_pos (by linarith) (by linarith)
  have hf : 0 < 2*s^2+s*(M+1)+4 := by nlinarith
  exact sub_pos.mp ((slack s M).symm ▸ (mul_pos hv hf) :
      0 < (D s M+1)*(D s M+2) -
        (s^2*u s M*(u s M+1)+M*v s*(v s+1)+2*(s-1)*u s M*v s))

theorem threshold (t : ℤ) (ht : 2 ≤ t) : (t+1)^3 ≤ D t t := by
  have h₁ : 0 ≤ t-2 := by linarith
  have h₂ : 0 ≤ (t-2)^2 := sq_nonneg _
  have h₃ : 0 ≤ (t-2)^2*(t-2) := mul_nonneg h₂ h₁
  have h₄ : 0 ≤ ((t-2)^2)^2 := sq_nonneg _
  unfold D u v
  linarith only [h₁,h₂,h₃,h₄]

theorem final_count (s r a b : ℤ) (ha : s^2 ≤ a) (hb : r^2 ≤ b)
    (hne : ¬ (a = s^2 ∧ b = r^2)) : s^2+r^2+1 ≤ a+b := by
  omega

#print axioms one_block
#print axioms slack
#print axioms strict_budget
#print axioms threshold
#print axioms final_count
end Erdos686.Incidence
