import Mathlib

/-!
# Elementary formalization of Erdős 686 (ratio four)

Proof source for Parts V–IX. Compilation status is recorded separately.
No external transcendence, height, Runge or rational-point theorem is assumed.
-/

set_option autoImplicit false
open scoped BigOperators

namespace Erdos686

/-- Product of the consecutive integers x+1,...,x+k. -/
def block : ℕ → ℤ → ℤ
  | 0, _ => 1
  | k + 1, x => block k x * (x + (k : ℤ) + 1)

/-- The precise disjoint positive-block ratio-four problem. -/
def RatioFour (k : ℕ) (m n : ℤ) : Prop :=
  2 ≤ k ∧ 0 ≤ n ∧ n + (k : ℤ) ≤ m ∧ block k m = 4 * block k n

/-- The recursive product agrees with the ordinary finite product. -/
theorem block_eq_prod (k : ℕ) (x : ℤ) :
    block k x = ∏ j ∈ Finset.range k, (x + (j : ℤ) + 1) := by
  induction k with
  | zero => simp [block]
  | succ k ih =>
    simp only [block, Finset.prod_range_succ, ih]

/-- Integer-polynomial congruence, here proved directly for the block product. -/
theorem block_sub_dvd (k : ℕ) {a x y : ℤ} (h : a ∣ x - y) :
    a ∣ block k x - block k y := by
  induction k with
  | zero => simp [block]
  | succ k ih =>
    obtain ⟨u, hu⟩ := ih
    obtain ⟨v, hv⟩ := h
    refine ⟨u * (x + (k : ℤ) + 1) + block k y * v, ?_⟩
    change block k x * (x + (k : ℤ) + 1) -
      block k y * (y + (k : ℤ) + 1) = _
    calc
      _ = (block k x - block k y) * (x + (k : ℤ) + 1) +
          block k y * (x - y) := by ring
      _ = _ := by rw [hu, hv]; ring

/-- Part V: all diagonal congruences, even without a restriction on u. -/
theorem diagonal_congruence {k : ℕ} {m n : ℤ}
    (h : block k m = 4 * block k n) (u : ℤ) :
    m - n + u ∣ 4 * block k n - block k (n - u) := by
  have he : m - (n - u) = m - n + u := by ring
  have hd : m - n + u ∣ m - (n - u) := by rw [he]
  rw [← h]
  exact block_sub_dvd k hd

theorem main_diagonal {k : ℕ} {m n : ℤ}
    (h : block k m = 4 * block k n) :
    m - n ∣ 3 * block k n := by
  have h0 := diagonal_congruence h 0
  rw [add_zero, sub_zero] at h0
  have he : 4 * block k n - block k n = 3 * block k n := by ring
  rwa [he] at h0

/-- Matching prime powers divide their diagonal difference.
The hypotheses explicitly supply divisibility on both sides. -/
theorem matching_power_dvd_difference {m n i j p : ℤ} {e : ℕ}
    (hx : p ^ e ∣ m + i) (hy : p ^ e ∣ n + j) :
    p ^ e ∣ m - n + i - j := by
  have he : (m + i) - (n + j) = m - n + i - j := by ring
  rw [← he]
  exact dvd_sub hx hy

def residualPlusTwo (k t : ℤ) : ℤ :=
  4 * (t + k - 1) * (t + k) - (t - 1) * t

def residualMinusTwo (k t : ℤ) : ℤ :=
  4 * (t + 1) * (t + 2) - (t + k + 1) * (t + k + 2)

/-- Part V: exact completion of the square on the +2 diagonal. -/
theorem residual_plus_square (k t : ℤ) :
    12 * residualPlusTwo k t = (6 * t + 8 * k - 3)^2 - (16 * k^2 + 9) := by
  unfold residualPlusTwo
  ring

/-- Part V: the -2 diagonal has the same discriminant. -/
theorem residual_minus_square (k t : ℤ) :
    12 * residualMinusTwo k t = (6 * t + 9 - 2 * k)^2 - (16 * k^2 + 9) := by
  unfold residualMinusTwo
  ring

/-- If the discriminant has no square root modulo p, neither
quadratic residual can vanish modulo p. No primality assumption is needed. -/
theorem residual_plus_nonroot {p k t : ℤ}
    (h : ∀ z : ℤ, ¬ p ∣ z^2 - (16 * k^2 + 9)) :
    ¬ p ∣ residualPlusTwo k t := by
  intro hd
  apply h (6 * t + 8 * k - 3)
  rw [← residual_plus_square]
  obtain ⟨q, hq⟩ := hd
  exact ⟨12 * q, by rw [hq]; ring⟩

theorem residual_minus_nonroot {p k t : ℤ}
    (h : ∀ z : ℤ, ¬ p ∣ z^2 - (16 * k^2 + 9)) :
    ¬ p ∣ residualMinusTwo k t := by
  intro hd
  apply h (6 * t + 9 - 2 * k)
  rw [← residual_minus_square]
  obtain ⟨q, hq⟩ := hd
  exact ⟨12 * q, by rw [hq]; ring⟩

/-- Part VI: an integral Taylor monomial of total order at least a
is divisible by r^a if both local coordinates are divisible by r. -/
theorem taylor_monomial_dvd {r x y c : ℤ} {a i j : ℕ}
    (hx : r ∣ x) (hy : r ∣ y) (hdeg : a ≤ i + j) :
    r^a ∣ c * x^i * y^j := by
  obtain ⟨u, rfl⟩ := hx
  obtain ⟨v, rfl⟩ := hy
  let b := i + j - a
  have hb : i + j = a + b := by dsimp [b]; omega
  refine ⟨r^b * (c * u^i * v^j), ?_⟩
  calc
    c * (r * u)^i * (r * v)^j =
        r^(i+j) * (c * u^i * v^j) := by
          rw [mul_pow, mul_pow, pow_add]
          ring
    _ = _ := by rw [hb, pow_add]; ring

/-- Summing Taylor monomials preserves the divisibility. -/
theorem taylor_sum_dvd {ι : Type*} (I : Finset ι)
    (c : ι → ℤ) (i j : ι → ℕ) {r x y : ℤ} {a : ℕ}
    (hx : r ∣ x) (hy : r ∣ y) (hdeg : ∀ t ∈ I, a ≤ i t + j t) :
    r^a ∣ ∑ t ∈ I, c t * x^(i t) * y^(j t) := by
  apply Finset.dvd_sum
  intro t ht
  exact taylor_monomial_dvd hx hy (hdeg t ht)

/-- Parts V–VIII: the finite Cauchy–Schwarz energy inequality. -/
theorem energy_cauchy {ι : Type*} (I : Finset ι) (w : ι → ℝ) :
    (∑ t ∈ I, w t)^2 ≤ (I.card : ℝ) * ∑ t ∈ I, (w t)^2 := by
  simpa using
    (Finset.sum_mul_sq_le_sq_mul_sq I (fun _ => (1 : ℝ)) w)

/-- The light-edge estimate used in Parts VII and VIII. -/
theorem light_energy {ι : Type*} (I : Finset ι) (w : ι → ℝ) (M : ℝ)
    (hn : ∀ t ∈ I, 0 ≤ w t) (hm : ∀ t ∈ I, w t ≤ M) :
    (∑ t ∈ I, (w t)^2) ≤ M * ∑ t ∈ I, w t := by
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro t ht
  nlinarith only [mul_nonneg (hn t ht) (sub_nonneg.mpr (hm t ht))]

/-- A finite, explicitly conditional energy contradiction.

a is the lower mass fraction, b is the upper edge-density fraction, B
is the energy constant. The open problem is proving these bounds on
the actual rough-prime matrix, not the algebra of this implication. -/
theorem energy_gap_contradiction {k L S T E a b B : ℝ}
    (hk : 0 < k) (hL : 0 < L) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hE0 : 0 ≤ E)
    (hS : a * k * L ≤ S)
    (hT : T ≤ b * k^2)
    (hE : E ≤ B * L^2)
    (hCS : S^2 ≤ T * E)
    (hgap : b * B < a^2) : False := by
  have hbase : 0 ≤ a * k * L := by positivity
  have hSn : 0 ≤ S := hbase.trans hS
  have hs : (a * k * L)^2 ≤ S^2 := by
    nlinarith only [mul_nonneg (sub_nonneg.mpr hS) (add_nonneg hSn hbase)]
  have hte : T * E ≤ (b * k^2) * (B * L^2) :=
    mul_le_mul hT hE hE0 (by positivity)
  have hpos : 0 < (a^2 - b * B) * (k * L)^2 := by
    exact mul_pos (sub_pos.mpr hgap) (by positivity)
  nlinarith only [hs.trans (hCS.trans hte), hpos]

/-- A concrete finite margin consistent with the proposed asymptotic target.
These numerical mass and density hypotheses are NOT asserted for solutions. -/
theorem energy_gap_example {k L S T E : ℝ}
    (hk : 0 < k) (hL : 0 < L) (hE0 : 0 ≤ E)
    (hS : (99 / 100 : ℝ) * k * L ≤ S)
    (hT : T ≤ (13 / 100 : ℝ) * k^2)
    (hE : E ≤ (15 / 2 : ℝ) * L^2)
    (hCS : S^2 ≤ T * E) : False := by
  exact energy_gap_contradiction hk hL (by norm_num) (by norm_num)
    hE0 hS hT hE hCS (by norm_num)

/-- The original conjecture, expressed as a proposition, NOT asserted as a theorem. -/
def RatioFourImpossible : Prop := ∀ (k : ℕ) (m n : ℤ), ¬ RatioFour k m n


/-- The formal derivative, evaluated recursively. -/
def blockDeriv : ℕ → ℤ → ℤ
  | 0, _ => 0
  | k + 1, x => blockDeriv k x * (x + (k : ℤ) + 1) + block k x

/-- Integral Taylor expansion through the linear term. -/
theorem block_taylor_two (k : ℕ) (x t : ℤ) :
    ∃ b : ℤ, block k (x+t) = block k x + blockDeriv k x * t + t^2*b := by
  induction k with
  | zero => exact ⟨0, by simp [block, blockDeriv]⟩
  | succ k ih =>
    obtain ⟨b,hb⟩ := ih
    refine ⟨blockDeriv k x + (x+t+(k:ℤ)+1)*b, ?_⟩
    simp only [block, blockDeriv]
    rw [hb]
    ring

theorem tangent_square_dvd {r x y a b u v : ℤ}
    (hx : r ∣ x) (hy : r ∣ y)
    (h : a*x + x^2*u = 4*(b*y+y^2*v)) :
    r^2 ∣ a*x-4*b*y := by
  obtain ⟨X,hX⟩ := hx
  obtain ⟨Y,hY⟩ := hy
  refine ⟨4*Y^2*v-X^2*u, ?_⟩
  rw [hX,hY] at h ⊢
  linear_combination h

theorem block_zero_at_neg {k i : ℕ} (hi : 1 ≤ i) (hk : i ≤ k) :
    block k (-(i : ℤ))=0 := by
  induction k with
  | zero => omega
  | succ k ih =>
    by_cases h : i = k+1
    · subst i
      simp only [block, Nat.cast_add, Nat.cast_one]
      have he : -((k:ℤ)+1)+(k:ℤ)+1=0 := by ring
      rw [he,mul_zero]
    · have h' : i ≤ k := by omega
      rw [block, ih h', zero_mul]

/-- Second-order matching congruence, Part IX. -/
theorem grid_tangent_square_dvd {k : ℕ} {m n i j r : ℤ}
    (h : block k m = 4 * block k n)
    (hi : block k (-i)=0) (hj : block k (-j)=0)
    (hx : r ∣ m+i) (hy : r ∣ n+j) :
    r^2 ∣ blockDeriv k (-i)*(m+i)-4*blockDeriv k (-j)*(n+j) := by
  obtain ⟨a,ha⟩ := block_taylor_two k (-i) (m+i)
  obtain ⟨b,hb⟩ := block_taylor_two k (-j) (n+j)
  have hm : -i+(m+i)=m := by ring
  have hn : -j+(n+j)=n := by ring
  rw [hm,hi,zero_add] at ha
  rw [hn,hj,zero_add] at hb
  rw [ha,hb] at h
  exact tangent_square_dvd hx hy h

theorem matching_grid_tangent {k i j : ℕ} {m n r : ℤ}
    (h : block k m = 4 * block k n)
    (hi : 1 ≤ i) (hik : i ≤ k) (hj : 1 ≤ j) (hjk : j ≤ k)
    (hx : r ∣ m+(i:ℤ)) (hy : r ∣ n+(j:ℤ)) :
    r^2 ∣ blockDeriv k (-(i:ℤ))*(m+(i:ℤ))-
      4*blockDeriv k (-(j:ℤ))*(n+(j:ℤ)) := by
  exact grid_tangent_square_dvd h (block_zero_at_neg hi hik)
    (block_zero_at_neg hj hjk) hx hy

/-- The elementary integer gap step, conditional on positive decreasing tails. -/
theorem runge_positive_integer_gap {s D ex ey : ℝ}
    (hs : 1<s) (hD : 0<D) (hex : 0<ex) (hle : ex≤ey)
    (hgap : ∃ q : ℤ, (q:ℝ)= D*(s*ey-ex)) :
    1 < s*D*ey := by
  obtain ⟨q,hq⟩ := hgap
  have hey : 0<ey := hex.trans_le hle
  have hpos : 0 < D*(s*ey-ex) :=
    mul_pos hD (by nlinarith only [mul_pos (sub_pos.mpr hs) hey,hle])
  have hqpos : 0 < q := by exact_mod_cast (show 0 < (q:ℝ) by rwa [hq])
  have hq1 : (1:ℝ) ≤ (q:ℝ) := by exact_mod_cast (show (1:ℤ)≤q by omega)
  rw [hq] at hq1
  nlinarith only [hq1,mul_pos hD hex]

end Erdos686

#print axioms Erdos686.diagonal_congruence
#print axioms Erdos686.residual_plus_nonroot
#print axioms Erdos686.taylor_sum_dvd
#print axioms Erdos686.energy_cauchy
#print axioms Erdos686.energy_gap_example

#print axioms Erdos686.matching_grid_tangent
#print axioms Erdos686.runge_positive_integer_gap
