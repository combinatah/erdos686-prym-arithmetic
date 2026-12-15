import Mathlib.Tactic.LinearCombination
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/- Selected exact implications of Part LXV. No analytic bounds are assumed here. -/
namespace Erdos686.TwoCovers

theorem same_block (a a' b₁ b₂ d₁ d₂ c : ℤ)
    (ha : a ∣ c*b₁*b₂) (ha' : a' ∣ c*d₁*d₂) :
    ∃ z : ℤ, c*(a'*b₁-a*d₁)*(a'*b₂-a*d₂) = z*a*a' := by
  obtain ⟨v, hv⟩ := ha
  obtain ⟨w, hw⟩ := ha'
  refine ⟨a'*v+a*w-c*(b₁*d₂+b₂*d₁), ?_⟩
  linear_combination a'^2 * hv + a^2 * hw

theorem opposite_blocks (a b a₁ a₂ b₁ b₂ c : ℤ)
    (ha : a ∣ c*b₁*b₂) (hb : b ∣ c*a₁*a₂) :
    ∃ z : ℤ, c^2*(a₁*b₁-a*b)*(a₂*b₂-a*b) = z*a*b := by
  obtain ⟨v, hv⟩ := ha
  obtain ⟨w, hw⟩ := hb
  refine ⟨v*w-c^2*(a₁*b₁+a₂*b₂-a*b), ?_⟩
  linear_combination c*a₁*a₂*hv + a*v*hw

def Q (x y i h b₁ b₂ d₁ d₂ c z : ℤ) : ℤ :=
  c*((x+h)*(y+b₁)-(x+i)*(y+d₁))*((x+h)*(y+b₂)-(x+i)*(y+d₂))
    - z*(x+i)*(x+h)

theorem second_difference (x y i h b₁ b₂ d₁ d₂ c z : ℤ) :
    Q x (y+2) i h b₁ b₂ d₁ d₂ c z - 2*Q x (y+1) i h b₁ b₂ d₁ d₂ c z
      + Q x y i h b₁ b₂ d₁ d₂ c z = 2*c*(h-i)^2 := by
  unfold Q
  ring

theorem nonzero (x i h b₁ b₂ d₁ d₂ c z : ℤ) (hi : h ≠ i) (hc : c ≠ 0) :
    ¬ ∀ y, Q x y i h b₁ b₂ d₁ d₂ c z = 0 := by
  intro hz
  have hh := second_difference x 0 i h b₁ b₂ d₁ d₂ c z
  rw [hz, hz, hz] at hh
  have hn : 2*c*(h-i)^2 ≠ 0 :=
    mul_ne_zero (mul_ne_zero (by decide) hc) (pow_ne_zero _ (sub_ne_zero.mpr hi))
  apply hn
  linarith

theorem jet_slack (t : ℤ) (ht : 3 ≤ t) :
    (t+1)*t*(t-2)*((t-2)+1) < ((t+1)*(t-2))*((t+1)*(t-2)+3) := by
  have hu : 0 < (t+1)*(t-2) := mul_pos (by linarith) (by linarith)
  linarith only [hu]

theorem rank_two_slack : (2:ℤ)*2*1*(1+1) < 2*(2+3) := by decide

theorem pairs (a b u v : ℕ) :
    min (u*a) (v*b) ≤ max u v * min a b := by
  rcases le_total a b with h|h
  · rw [min_eq_left h]
    exact le_trans (min_le_left _ _) (Nat.mul_le_mul_right _ (le_max_left _ _))
  · rw [min_eq_right h]
    exact le_trans (min_le_right _ _) (Nat.mul_le_mul_right _ (le_max_right _ _))

#print axioms same_block
#print axioms opposite_blocks
#print axioms second_difference
#print axioms nonzero
#print axioms jet_slack
#print axioms rank_two_slack
#print axioms pairs
end Erdos686.TwoCovers
