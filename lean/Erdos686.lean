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


/-! ## Parts X–XI: elementary local contact transport and private matching -/

/-- Cancellation modulo a power when the multiplier is one modulo the base.
This proof works over the integers, with no primality hypothesis. -/
theorem contact_cancel_unit {r x c : ℤ} (a : ℕ)
    (h : r^a ∣ x*(1+r*c)) : r^a ∣ x := by
  induction a with
  | zero => simp
  | succ a ih =>
    have hd : r^a ∣ r^(a+1) := ⟨r, by rw [pow_succ]⟩
    obtain ⟨b,hb⟩ := ih (dvd_trans hd h)
    obtain ⟨q,hq⟩ := h
    refine ⟨q-b*c, ?_⟩
    rw [hb, pow_succ] at hq
    rw [hb, pow_succ]
    linear_combination hq

/-- Local contact transport, with the polynomial identities supplied explicitly.
The actual 25 coefficient certificates and denominator clearing remain external. -/
theorem contact_transport {r U W F Fjet B Bjet c K : ℤ} {a : ℕ}
    (hF : F = 0) (hFjet : r^a ∣ Fjet)
    (hDiff : F-Fjet = (U-W)*(1+r*c))
    (hBdiff : B-Bjet = (U-W)*K)
    (hBjet : r^a ∣ Bjet) : r^a ∣ B := by
  have hprod : r^a ∣ (U-W)*(1+r*c) := by
    rw [← hDiff, hF]
    simpa using dvd_neg.mpr hFjet
  obtain ⟨q,hq⟩ := contact_cancel_unit a hprod
  obtain ⟨b,hb⟩ := hBjet
  refine ⟨q*K+b, ?_⟩
  rw [hq,hb] at hBdiff
  linear_combination hBdiff

/-- A common divisor exceeding the diameter of a block cannot divide
two distinct terms of that block. -/
theorem large_divisor_unique_index {r z i j : ℤ}
    (hr : 4 < r) (hi : 1 ≤ i) (hi' : i ≤ 5)
    (hj : 1 ≤ j) (hj' : j ≤ 5)
    (hdi : r ∣ z+i) (hdj : r ∣ z+j) : i=j := by
  have hd : r ∣ i-j := by
    have he : (z+i)-(z+j)=i-j := by ring
    rw [← he]
    exact dvd_sub hdi hdj
  obtain ⟨q,hq⟩ := hd
  by_cases hz : q=0
  · rw [hz,mul_zero] at hq
    omega
  · by_cases hp : 0<q
    · have hle : r ≤ r*q := by
        nlinarith only [mul_nonneg (show 0≤r by omega) (show 0≤q-1 by omega)]
      omega
    · have hle : r*q ≤ -r := by
        nlinarith only [mul_nonneg (show 0≤r by omega) (show 0≤ -q-1 by omega)]
      omega

/-- Powers of one base greater than four cannot label two different cells.
Primality is unnecessary for the uniqueness implication. -/
theorem private_prime_unique {m n i j i' j' p : ℤ} {a b : ℕ}
    (hi : 1 ≤ i) (hi5 : i ≤ 5) (hj : 1 ≤ j) (hj5 : j ≤ 5)
    (hi' : 1 ≤ i') (hi'5 : i' ≤ 5) (hj' : 1 ≤ j') (hj'5 : j' ≤ 5)
    (ha : 4 < p^a) (hb : 4 < p^b)
    (hmi : p^a ∣ m+i) (hnj : p^a ∣ n+j)
    (hmi' : p^b ∣ m+i') (hnj' : p^b ∣ n+j') : i=i' ∧ j=j' := by
  rcases le_total a b with hab | hba
  · have he : b=a+(b-a) := by omega
    have hd : p^a∣p^b := ⟨p^(b-a), by calc
      p^b = p^(a+(b-a)) := congrArg (fun e : ℕ => p^e) he
      _ = _ := pow_add p a (b-a)⟩
    exact ⟨large_divisor_unique_index ha hi hi5 hi' hi'5 hmi (dvd_trans hd hmi'),
      large_divisor_unique_index ha hj hj5 hj' hj'5 hnj (dvd_trans hd hnj')⟩
  · have he : a=b+(a-b) := by omega
    have hd : p^b∣p^a := ⟨p^(a-b), by calc
      p^a = p^(b+(a-b)) := congrArg (fun e : ℕ => p^e) he
      _ = _ := pow_add p b (a-b)⟩
    exact ⟨large_divisor_unique_index hb hi hi5 hi' hi'5 (dvd_trans hd hmi) hmi',
      large_divisor_unique_index hb hj hj5 hj' hj'5 (dvd_trans hd hnj) hnj'⟩

def centeredFive (x : ℤ) : ℤ := x^5-5*x^3+4*x

theorem centered_five_eq_block (x : ℤ) : centeredFive x = block 5 (x-3) := by
  norm_num [centeredFive, block]
  <;> ring

/-- The odd central Taylor expansion improves the tangent modulus to a cube. -/
theorem centered_cube_dvd {x y r : ℤ}
    (h : centeredFive x = 4*centeredFive y)
    (hx : r∣x) (hy : r∣y) : r^3∣4*(x-4*y) := by
  obtain ⟨a,ha⟩ := hx
  obtain ⟨b,hb⟩ := hy
  refine ⟨5*(a^3-4*b^3)-r^2*(a^5-4*b^5), ?_⟩
  unfold centeredFive at h
  rw [ha,hb] at h ⊢
  linear_combination h

theorem centered_fifth_dvd {x y r : ℤ}
    (h : centeredFive x = 4*centeredFive y)
    (hx : r∣x) (hy : r∣y) : r^5∣4*(x-4*y)-5*(x^3-4*y^3) := by
  obtain ⟨a,ha⟩ := hx
  obtain ⟨b,hb⟩ := hy
  refine ⟨4*b^5-a^5, ?_⟩
  unfold centeredFive at h
  rw [ha,hb] at h ⊢
  linear_combination h

/-- Shared monotone-power step for Parts X and XI. The large integer
constant comparison is a separate explicit hypothesis, checked by Python. -/
theorem power_threshold {N g C M T : ℤ} {a b : ℕ}
    (hg : 0 ≤ g) (hC : 0 ≤ C) (hM : 0 ≤ M)
    (hN : M ≤ N) (hpow : N^b < C*g^a)
    (hconst : C*T^a ≤ M^b) : T < g := by
  by_contra! ht
  have hp : g^a ≤ T^a := by gcongr
  have hm := mul_le_mul_of_nonneg_left hp hC
  have hn : M^b ≤ N^b := by gcongr
  exact (not_lt_of_ge ((hm.trans hconst).trans hn)) hpow

/-- The integer determinant of two pairs with respective common divisors
is divisible by their product. -/
theorem center_determinant_dvd {x1 y1 x2 y2 g1 g2 : ℤ}
    (hx1 : g1 ∣ x1) (hy1 : g1 ∣ y1) (hx2 : g2 ∣ x2) (hy2 : g2 ∣ y2) :
    g1*g2 ∣ x2*y1-x1*y2 := by
  obtain ⟨a,ha⟩ := hx1
  obtain ⟨b,hb⟩ := hy1
  obtain ⟨c,hc⟩ := hx2
  obtain ⟨d,hd⟩ := hy2
  refine ⟨c*b-a*d, ?_⟩
  rw [ha,hb,hc,hd]
  ring

/-- The gap step given a positive determinant and its archimedean bound. -/
theorem center_gap_integer {x1 y1 x2 y2 g1 g2 : ℤ}
    (hg1 : 0 < g1) (hg2 : 0 < g2)
    (hx1 : g1 ∣ x1) (hy1 : g1 ∣ y1)
    (hx2 : g2 ∣ x2) (hy2 : g2 ∣ y2)
    (hdet : 0 < x2*y1-x1*y2)
    (hupper : (x2*y1-x1*y2)*y1 < y2)
    (hy1pos : 0 < y1) : g1*g2*y1 < y2 := by
  obtain ⟨b,hb⟩ := center_determinant_dvd hx1 hy1 hx2 hy2
  have hbase : 0 < g1*g2 := mul_pos hg1 hg2
  have hprod : 0 < (g1*g2)*b := by rwa [← hb]
  have hbpos : 0 < b := by
    by_contra! hbneg
    exact (not_lt_of_ge (mul_nonpos_of_nonneg_of_nonpos hbase.le hbneg)) hprod
  have hle : g1*g2 ≤ (g1*g2)*b := by
    nlinarith only [mul_nonneg hbase.le (show 0 ≤ b-1 by omega)]
  have hle' : g1*g2 ≤ x2*y1-x1*y2 := by rwa [hb]
  exact (mul_le_mul_of_nonneg_right hle' hy1pos.le).trans_lt hupper

/-- Primitive central equation: divide out the common nonzero factor. -/
theorem center_primitive_identity {g p q : ℤ} (hg : g ≠ 0)
    (h : centeredFive (g*p) = 4*centeredFive (g*q)) :
    g^4*(4*q^5-p^5) = 5*g^2*(4*q^3-p^3)-4*(4*q-p) := by
  have he : g * (g^4*(4*q^5-p^5)-5*g^2*(4*q^3-p^3)+4*(4*q-p)) = 0 := by
    unfold centeredFive at h
    linear_combination -h
  have hz := (mul_eq_zero.mp he).resolve_left hg
  linear_combination hz

/-- Exact square divisor of the primitive linear form (without prime claims). -/
theorem center_primitive_square_dvd {g p q : ℤ} (hg : g ≠ 0)
    (h : centeredFive (g*p) = 4*centeredFive (g*q)) :
    g^2 ∣ 4*(4*q-p) := by
  refine ⟨5*(4*q^3-p^3)-g^2*(4*q^5-p^5), ?_⟩
  have hh := center_primitive_identity hg h
  linear_combination hh


/-! ## Part XII: an explicit integral contact certificate -/

def centerContact (x y : ℤ) : ℤ :=
  313469*x^3 + 394372*x^2*y - 513988*x*y^2 - 312500*x -
  878516*y^3 + 1250000*y

def centerContactQ (x y : ℤ) : ℤ :=
  1060*x^8 - 1375*x^7*y - 271125*x^6*y^2 - 57776*x^6 +
  262760*x^5*y^3 + 104004*x^5*y - 301500*x^4*y^4 -
  462500*x^4*y^2 - 293120*x^4 + 1582760*x^3*y^5 +
  1081200*x^3*y^3 + 542480*x^3*y - 1068000*x^2*y^6 -
  1100000*x^2*y^4 - 1250000*x^2*y^2 - 1234496*x^2 -
  22000*x*y^7 + 615504*x*y^5 + 1172480*x*y^3 + 1371968*x*y -
  1993040*y^8 - 2028416*y^6 - 2169920*y^4 - 2735936*y^2 - 5000000

def centerContactR11 (x y : ℤ) : ℤ :=
  63076*x^11 - 110879*x^10*y - 893125*x^9*y^2 + 211400*x^8*y^3 -
  380000*x^7*y^4 + 12489692*x^6*y^5 - 8150768*x^5*y^6 +
  4070000*x^4*y^7 - 37295600*x^3*y^8 + 16960000*x^2*y^9 +
  2902016*x*y^10 + 31747136*y^11

def centerContactR13 (x y : ℤ) : ℤ :=
  -1060*x^13 + 1375*x^12*y + 271125*x^11*y^2 - 262760*x^10*y^3 +
  301500*x^9*y^4 - 1578520*x^8*y^5 + 1062500*x^7*y^6 -
  1062500*x^6*y^7 + 3044080*x^5*y^8 - 1206000*x^4*y^9 +
  6331040*x^3*y^10 - 4272000*x^2*y^11 - 88000*x*y^12 -
  7972160*y^13

theorem center_contact_identity (x y : ℤ) :
    64*centerContact x y =
      centerContactQ x y*(centeredFive x-4*centeredFive y) +
      centerContactR11 x y + centerContactR13 x y := by
  unfold centerContact centerContactQ centeredFive centerContactR11 centerContactR13
  ring

/-- An unconditional polynomial divisibility theorem on the length-five curve.
No formal power series or valuation hypothesis is required. -/
theorem center_contact_eleven_dvd {x y r : ℤ}
    (h : centeredFive x = 4*centeredFive y) (hx : r ∣ x) (hy : r ∣ y) :
    r^11 ∣ 64*centerContact x y := by
  obtain ⟨a,ha⟩ := hx
  obtain ⟨b,hb⟩ := hy
  refine ⟨centerContactR11 a b+r^2*centerContactR13 a b, ?_⟩
  rw [center_contact_identity, h, sub_self, mul_zero, zero_add, ha, hb]
  unfold centerContactR11 centerContactR13
  ring

/-- The finite arithmetic part of the infinity-divisor torsion certificate.
The geometric reduction-injection theorem and point counts are external. -/
theorem split_field_torsion_prime_excluded {l : ℕ} (hp : Nat.Prime l)
    (h7 : l ≠ 7 → l ∣ 5888025)
    (h11 : l ≠ 11 → l ∣ 25792976752)
    (h13 : l ≠ 13 → l ∣ 818380800) : False := by
  by_cases e7 : l = 7
  · subst l
    exact (by decide : ¬ (7 : ℕ) ∣ 25792976752) (h11 (by decide))
  by_cases e11 : l = 11
  · subst l
    exact (by decide : ¬ (11 : ℕ) ∣ 818380800) (h13 (by decide))
  have hd := Nat.dvd_gcd (h7 e7) (h11 e11)
  have hg : Nat.gcd 5888025 25792976752 = 1 := by decide
  rw [hg] at hd
  exact hp.ne_one (Nat.dvd_one.mp hd)


/-! ## Full gcd coverage and explicit central bound -/

/-- Every term in the consecutive block divides the block product.
Indices are zero-based here. -/
theorem block_term_dvd (k j : ℕ) (n : ℤ) (hj : j < k) :
    n+(j:ℤ)+1 ∣ block k n := by
  rw [block_eq_prod]
  exact Finset.dvd_prod_of_mem (fun i : ℕ => n+(i:ℤ)+1)
    (Finset.mem_range.mpr hj)

/-- The gcd of a fixed integer and a block divides the product of
the individual gcds, without coprimality assumptions. -/
theorem gcd_block_dvd_prod (k : ℕ) (b m : ℤ) :
    GCDMonoid.gcd b (block k m) ∣
      ∏ i ∈ Finset.range k, GCDMonoid.gcd b (m+(i:ℤ)+1) := by
  induction k with
  | zero => simp [block]
  | succ k ih =>
    rw [block, Finset.prod_range_succ]
    exact (gcd_mul_dvd_mul_gcd b (block k m) (m+(k:ℤ)+1)).trans
      (mul_dvd_mul ih dvd_rfl)

/-- Unconditional column coverage on the actual ratio-four equation.
In particular, it is not necessary to discard the small primes. -/
theorem ratio_four_column_coverage {k j : ℕ} {m n : ℤ}
    (h : block k m = 4*block k n) (hj : j < k) :
    n+(j:ℤ)+1 ∣
      ∏ i ∈ Finset.range k, GCDMonoid.gcd (n+(j:ℤ)+1) (m+(i:ℤ)+1) := by
  have ht := block_term_dvd k j n hj
  have hm : n+(j:ℤ)+1 ∣ block k m := by
    rw [h]
    exact dvd_mul_of_dvd_right ht 4
  exact (dvd_gcd dvd_rfl hm).trans (gcd_block_dvd_prod k (n+(j:ℤ)+1) m)

/-- A degree-free consequence of the gcd divisibility: the fifth-degree
curve really does come from the block equation, not an extra hypothesis. -/
theorem ratio_four_centered {m n : ℤ} (h : RatioFour 5 m n) :
    centeredFive (m+3) = 4*centeredFive (n+3) := by
  rw [centered_five_eq_block, centered_five_eq_block]
  have hm : m+3-3=m := by ring
  have hn : n+3-3=n := by ring
  rw [hm, hn]
  exact h.2.2.2

theorem centered_factor (x : ℤ) :
    centeredFive x = x*(x^2-1)*(x^2-4) := by
  unfold centeredFive
  ring

/-- Upper ratio bound for positive integer centers: 3x < 4y.
Uses only factor inequalities, not real roots or calculus. -/
theorem centered_ratio_lt_four_thirds {x y : ℤ} (hy : 3 ≤ y)
    (hxy : y < x) (h : centeredFive x = 4*centeredFive y) :
    3*x < 4*y := by
  by_contra! hh
  have hpos : 0 < 4*y := by omega
  have h1 : 16*(y^2-1) ≤ 9*(x^2-1) := by
    nlinarith only [mul_nonneg (sub_nonneg.mpr hh)
      (show 0 ≤ 3*x+4*y by omega)]
  have h2 : 16*(y^2-4) ≤ 9*(x^2-4) := by
    nlinarith only [mul_nonneg (sub_nonneg.mpr hh)
      (show 0 ≤ 3*x+4*y by omega)]
  have hy2 : 9 ≤ y^2 := by
    nlinarith only [mul_nonneg (show 0 ≤ y-3 by omega) (show 0 ≤ y+3 by omega)]
  have hx2 : 9 ≤ x^2 := by
    nlinarith only [mul_nonneg (show 0 ≤ x-3 by omega) (show 0 ≤ x+3 by omega)]
  have h12 := mul_le_mul hh h1 (show 0 ≤ 16*(y^2-1) by linarith)
    (show 0 ≤ 3*x by omega)
  have h123 := mul_le_mul h12 h2 (show 0 ≤ 16*(y^2-4) by linarith)
    (mul_nonneg (by omega) (by linarith))
  have hP : 0 < centeredFive y := by
    rw [centered_factor]
    exact mul_pos (mul_pos (by omega) (by linarith)) (by linarith)
  have hscale : 1024*centeredFive y ≤ 243*centeredFive x := by
    rw [centered_factor, centered_factor]
    nlinarith only [h123]
  rw [h] at hscale
  linarith

def centerCubic (x y : ℤ) : ℤ :=
  313469*x^3+394372*x^2*y-513988*x*y^2-878516*y^3

/-- Exact polynomial cone bounds on the cubic part of the contact polynomial.
The substitutions t=x-y and u=4y-3x give nonnegative coefficients. -/
theorem center_cubic_bounds {x y : ℤ} (hxy : y ≤ x) (hr : 3*x ≤ 4*y) :
    -684663*y^3 ≤ centerCubic x y ∧ centerCubic x y ≤ -119000*y^3 := by
  let t : ℤ := x-y
  let u : ℤ := 4*y-3*x
  have ht : 0 ≤ t := by dsimp [t]; omega
  have hu : 0 ≤ u := by dsimp [u]; omega
  have hx : x=4*t+u := by dsimp [t,u]; ring
  have hy : y=3*t+u := by dsimp [t,u]; ring
  have hA : 0 ≤ t^3 := by positivity
  have hB : 0 ≤ t^2*u := by positivity
  have hC : 0 ≤ t*u^2 := by positivity
  have hD : 0 ≤ u^3 := by positivity
  constructor
  · rw [hx,hy]
    unfold centerCubic
    nlinarith only [hA,hB,hC]
  · rw [hx,hy]
    unfold centerCubic
    nlinarith only [hA,hB,hC,hD]

/-- The central contact polynomial is negative and has the claimed
absolute upper bound on every positive length-five solution. -/
theorem center_contact_sign_bound {x y : ℤ} (hy : 3 ≤ y)
    (hxy : y < x) (h : centeredFive x = 4*centeredFive y) :
    -684663*y^3 < centerContact x y ∧ centerContact x y < 0 := by
  have hr := centered_ratio_lt_four_thirds hy hxy h
  obtain ⟨hlo,hhi⟩ := center_cubic_bounds hxy.le hr.le
  have he : centerContact x y = centerCubic x y+312500*(4*y-x) := by
    unfold centerContact centerCubic
    ring
  have hpos : 0 < 312500*(4*y-x) := by omega
  have hlin : 312500*(4*y-x) < 937500*y := by omega
  have hy2 : 9 ≤ y^2 := by
    nlinarith only [mul_nonneg (show 0 ≤ y-3 by omega) (show 0 ≤ y+3 by omega)]
  have hy3 : 9*y ≤ y^3 := by
    nlinarith only [mul_nonneg (show 0 ≤ y by omega) (sub_nonneg.mpr hy2)]
  rw [he]
  constructor <;> linarith

/-- Full Part XIII central upper bound for an arbitrary positive common divisor.
All hypotheses are stated on the actual integer curve; no contact, sign,
analytic, or numerical bound is assumed. -/
theorem center_contact_upper_bound {x y r : ℤ}
    (hy : 3 ≤ y) (hxy : y < x) (hr : 0 < r)
    (h : centeredFive x = 4*centeredFive y) (hx : r ∣ x) (hry : r ∣ y) :
    r^11 < 43818432*y^3 := by
  obtain ⟨hlo,hhi⟩ := center_contact_sign_bound hy hxy h
  obtain ⟨a,ha⟩ := center_contact_eleven_dvd h hx hry
  have hp : 0 < r^11 := by positivity
  have han : a < 0 := by
    by_contra! ha0
    have hnon := mul_nonneg hp.le ha0
    linarith
  have ha1 : 1 ≤ -a := by omega
  have hle : r^11 ≤ -(64*centerContact x y) := by
    rw [ha]
    nlinarith only [mul_nonneg hp.le (show 0 ≤ -a-1 by omega)]
  linarith

/-- Direct corollary on disjoint blocks, for all positive common divisors. -/
theorem ratio_four_center_upper_bound {m n r : ℤ} (h : RatioFour 5 m n)
    (hr : 0 < r) (hm : r ∣ m+3) (hn : r ∣ n+3) :
    r^11 < 43818432*(n+3)^3 := by
  have hn0 := h.2.1
  have hgap := h.2.2.1
  exact center_contact_upper_bound (by omega) (by omega) hr
    (ratio_four_centered h) hm hn


/-! ## Prime-power existence and the full matching grid -/

/-- A natural number greater than twelve has a prime-power divisor
greater than four. This proves the existence step used in Part X. -/
theorem large_number_prime_power {g : ℕ} (hg : 12 < g) :
    ∃ p e : ℕ, p.Prime ∧ 4 < p^e ∧ p^e ∣ g := by
  by_contra! h
  have hg0 : g ≠ 0 := by omega
  have hd : g ∣ 12 := by
    apply (Nat.factorization_prime_le_iff_dvd hg0 (by decide : (12:ℕ) ≠ 0)).mp
    intro p hp
    have hpow : p^g.factorization p ≤ 4 :=
      by
        by_contra! hgt
        exact h p (g.factorization p) hp hgt (Nat.ordProj_dvd g p)
    by_cases h2 : p = 2
    · subst p
      have he : g.factorization 2 ≤ 2 := by
        apply (Nat.pow_le_pow_iff_right (by decide : 1 < (2:ℕ))).mp
        exact hpow
      have hd2 : (2:ℕ)^2 ∣ 12 := by decide
      have hh := (Nat.factorization_le_iff_dvd (by decide : (2:ℕ)^2 ≠ 0)
        (by decide : (12:ℕ) ≠ 0)).2 hd2 2
      rw [Nat.Prime.factorization_pow (by decide : Nat.Prime 2)] at hh
      simp at hh
      exact he.trans hh
    by_cases h3 : p = 3
    · subst p
      have he : g.factorization 3 ≤ 1 := by
        by_contra! hn
        have hh : 3^2 ≤ 3^g.factorization 3 :=
          (Nat.pow_le_pow_iff_right (by decide : 1 < (3:ℕ))).mpr
            (show 2 ≤ g.factorization 3 by omega)
        omega
      have hd3 : (3:ℕ) ∣ 12 := by decide
      have hh := (Nat.factorization_le_iff_dvd (by decide : (3:ℕ) ≠ 0)
        (by decide : (12:ℕ) ≠ 0)).2 hd3 3
      rw [Nat.Prime.factorization (by decide : Nat.Prime 3)] at hh
      simp at hh
      exact he.trans hh
    have hp4 : p ≠ 4 := by
      intro he
      subst p
      exact (by decide : ¬ Nat.Prime 4) hp
    have hp5 : 5 ≤ p := by
      have ht := hp.two_le
      omega
    have he : g.factorization p = 0 := by
      by_contra hn
      have hh : p^1 ≤ p^g.factorization p :=
        (Nat.pow_le_pow_iff_right hp.one_lt).mpr
          (show 1 ≤ g.factorization p by omega)
      rw [pow_one] at hh
      omega
    rw [he]
    exact Nat.zero_le _
  have hle := Nat.le_of_dvd (by decide : 0 < (12:ℕ)) hd
  omega

/-- Prime-power existence for an actual integer gcd. -/
theorem large_int_gcd_prime_power {x y : ℤ} (h : 12 < Int.gcd x y) :
    ∃ p e : ℕ, p.Prime ∧ 4 < (p:ℤ)^e ∧
      (p:ℤ)^e ∣ x ∧ (p:ℤ)^e ∣ y := by
  obtain ⟨p,e,hp,hlarge,hd⟩ := large_number_prime_power h
  have hdi : (p:ℤ)^e ∣ (Int.gcd x y : ℤ) := by exact_mod_cast hd
  exact ⟨p,e,hp,by exact_mod_cast hlarge,
    hdi.trans Int.gcd_dvd_left, hdi.trans Int.gcd_dvd_right⟩

abbrev GridCell := Fin 5 × Fin 5

def rowIndex (a : GridCell) : ℤ := (a.1.val : ℤ)+1
def colIndex (a : GridCell) : ℤ := (a.2.val : ℤ)+1

theorem rowIndex_bounds (a : GridCell) : 1 ≤ rowIndex a ∧ rowIndex a ≤ 5 := by
  unfold rowIndex
  have h := a.1.isLt
  omega

theorem colIndex_bounds (a : GridCell) : 1 ≤ colIndex a ∧ colIndex a ≤ 5 := by
  unfold colIndex
  have h := a.2.isLt
  omega

/-- The entire private-prime selection theorem, conditional only on
the actual 25 gcds exceeding 12. No distinctness hypothesis is supplied. -/
theorem private_prime_grid {m n : ℤ}
    (h : ∀ a : GridCell, 12 < Int.gcd (m+rowIndex a) (n+colIndex a)) :
    ∃ p e : GridCell → ℕ, Function.Injective p ∧
      ∀ a, (p a).Prime ∧ 4 < (p a:ℤ)^e a ∧
        (p a:ℤ)^e a ∣ m+rowIndex a ∧ (p a:ℤ)^e a ∣ n+colIndex a := by
  classical
  have hc : ∀ a : GridCell, ∃ p e : ℕ, p.Prime ∧ 4 < (p:ℤ)^e ∧
      (p:ℤ)^e ∣ m+rowIndex a ∧ (p:ℤ)^e ∣ n+colIndex a :=
    fun a => large_int_gcd_prime_power (h a)
  choose p e hp using hc
  refine ⟨p,e,?_,hp⟩
  intro a b hab
  have ha := hp a
  have hb := hp b
  rw [← hab] at hb
  have hia := rowIndex_bounds a
  have hib := rowIndex_bounds b
  have hja := colIndex_bounds a
  have hjb := colIndex_bounds b
  obtain ⟨hr,hc⟩ := private_prime_unique
    hia.1 hia.2 hja.1 hja.2 hib.1 hib.2 hjb.1 hjb.2
    ha.2.1 hb.2.1 ha.2.2.1 ha.2.2.2 hb.2.2.1 hb.2.2.2
  apply Prod.ext
  · apply Fin.ext
    unfold rowIndex at hr
    omega
  · apply Fin.ext
    unfold colIndex at hc
    omega

/-- Actual 25-element finite set of matching primes. -/
theorem private_prime_cardinality {m n : ℤ}
    (h : ∀ a : GridCell, 12 < Int.gcd (m+rowIndex a) (n+colIndex a)) :
    ∃ S : Finset ℕ, S.card = 25 ∧ ∀ p ∈ S, p.Prime := by
  classical
  obtain ⟨p,e,hinj,hp⟩ := private_prime_grid h
  refine ⟨Finset.univ.image p, ?_, ?_⟩
  · rw [Finset.card_image_of_injective _ hinj]
    decide
  · intro q hq
    obtain ⟨a,_,rfl⟩ := Finset.mem_image.mp hq
    exact (hp a).1


/-! ## Part XV: integral truncated-polynomial certificates

Lists contain coefficients in ascending degree. The coefficient checker
is executable; its soundness is proved separately in the kernel.
-/

def jetEval : List ℤ → ℤ → ℤ
  | [], _ => 0
  | c::cs, v => c + v * jetEval cs v

def jetAdd : List ℤ → List ℤ → List ℤ
  | [], bs => bs
  | as, [] => as
  | a::as,b::bs => (a+b)::jetAdd as bs

def jetScale (c : ℤ) (as : List ℤ) : List ℤ := as.map (fun a => c*a)

def jetMul : List ℤ → List ℤ → List ℤ
  | [], _ => []
  | a::as, bs => jetAdd (jetScale a bs) (0::jetMul as bs)

theorem jet_eval_add (as bs : List ℤ) (v : ℤ) :
    jetEval (jetAdd as bs) v = jetEval as v + jetEval bs v := by
  induction as generalizing bs with
  | nil => simp [jetAdd, jetEval]
  | cons a as ih =>
    cases bs with
    | nil => simp [jetAdd, jetEval]
    | cons b bs =>
      simp only [jetAdd, jetEval, ih]
      ring

theorem jet_eval_scale (c : ℤ) (as : List ℤ) (v : ℤ) :
    jetEval (jetScale c as) v = c*jetEval as v := by
  induction as with
  | nil => simp [jetScale, jetEval]
  | cons a as ih =>
    simp only [jetScale, List.map_cons, jetEval] at *
    rw [ih]
    ring

theorem jet_eval_mul (as bs : List ℤ) (v : ℤ) :
    jetEval (jetMul as bs) v = jetEval as v * jetEval bs v := by
  induction as with
  | nil => simp [jetMul, jetEval]
  | cons a as ih =>
    simp only [jetMul, jet_eval_add, jet_eval_scale, jetEval, ih, zero_add]
    ring

/-- Dropping all coefficients of degree at least a changes the evaluation
by a multiple of r^a whenever r divides the argument. -/
theorem jet_eval_take_dvd (a : ℕ) (as : List ℤ) {r v : ℤ} (hv : r ∣ v) :
    r^a ∣ jetEval as v-jetEval (as.take a) v := by
  induction a generalizing as with
  | zero => simp
  | succ a ih =>
    cases as with
    | nil => simp [jetEval]
    | cons c cs =>
      obtain ⟨q,hq⟩ := ih cs
      obtain ⟨b,hb⟩ := hv
      refine ⟨b*q, ?_⟩
      simp only [List.take_succ_cons, jetEval, pow_succ]
      calc
        _ = v*(jetEval cs v-jetEval (cs.take a) v) := by ring
        _ = _ := by rw [hq,hb]; ring

theorem jet_eval_take_mod (a : ℕ) (as : List ℤ) {r v : ℤ} (hv : r ∣ v) :
    jetEval (as.take a) v ≡ jetEval as v [ZMOD r^a] :=
  Int.modEq_iff_dvd.mpr (jet_eval_take_dvd a as hv)

theorem jet_eval_zeroes (a : ℕ) (v : ℤ) :
    jetEval (List.replicate a 0) v = 0 := by
  induction a with
  | zero => rfl
  | succ a ih => simp [List.replicate_succ,jetEval,ih]

/-- An expression language for exact two-variable coefficient checks. -/
inductive ContactExpr where
  | constant : ℤ → ContactExpr
  | u : ContactExpr
  | v : ContactExpr
  | add : ContactExpr → ContactExpr → ContactExpr
  | mul : ContactExpr → ContactExpr → ContactExpr
  | pow : ContactExpr → ℕ → ContactExpr
  deriving Repr

def contactEval : ContactExpr → ℤ → ℤ → ℤ
  | .constant c, _, _ => c
  | .u, u, _ => u
  | .v, _, v => v
  | .add f g, u, v => contactEval f u v + contactEval g u v
  | .mul f g, u, v => contactEval f u v * contactEval g u v
  | .pow f n, u, v => (contactEval f u v)^n

def jetPow (a : ℕ) (f : List ℤ) : ℕ → List ℤ
  | 0 => [1].take a
  | n+1 => (jetMul (jetPow a f n) f).take a

theorem jet_pow_sound (a n : ℕ) (f : List ℤ) {r v : ℤ} (hv : r ∣ v) :
    jetEval (jetPow a f n) v ≡ (jetEval f v)^n [ZMOD r^a] := by
  induction n with
  | zero =>
    simpa [jetPow,jetEval] using jet_eval_take_mod a [1] hv
  | succ n ih =>
    have ht := jet_eval_take_mod a (jetMul (jetPow a f n) f) hv
    rw [jet_eval_mul] at ht
    exact ht.trans (by simpa [pow_succ] using ih.mul_right (jetEval f v))

def contactJet (a : ℕ) (U : List ℤ) : ContactExpr → List ℤ
  | .constant c => [c].take a
  | .u => U.take a
  | .v => [0,1].take a
  | .add f g => (jetAdd (contactJet a U f) (contactJet a U g)).take a
  | .mul f g => (jetMul (contactJet a U f) (contactJet a U g)).take a
  | .pow f n => jetPow a (contactJet a U f) n

/-- Every truncated computation agrees with expression evaluation
modulo r^a. No coefficient or matrix computation is assumed correct. -/
theorem contact_jet_sound (a : ℕ) (U : List ℤ) (f : ContactExpr)
    {r v : ℤ} (hv : r ∣ v) :
    jetEval (contactJet a U f) v ≡ contactEval f (jetEval U v) v [ZMOD r^a] := by
  induction f with
  | constant c =>
    simpa [contactJet,contactEval,jetEval] using jet_eval_take_mod a [c] hv
  | u => exact jet_eval_take_mod a U hv
  | v =>
    simpa [contactJet,contactEval,jetEval] using jet_eval_take_mod a [0,1] hv
  | add f g hf hg =>
    have ht := jet_eval_take_mod a (jetAdd (contactJet a U f) (contactJet a U g)) hv
    rw [jet_eval_add] at ht
    exact ht.trans (hf.add hg)
  | mul f g hf hg =>
    have ht := jet_eval_take_mod a (jetMul (contactJet a U f) (contactJet a U g)) hv
    rw [jet_eval_mul] at ht
    exact ht.trans (hf.mul hg)
  | pow f n hf =>
    exact (jet_pow_sound a n (contactJet a U f) hv).trans (hf.pow n)

theorem contact_eval_congr (f : ContactExpr) {M u w v z : ℤ}
    (hu : u ≡ w [ZMOD M]) (hv : v ≡ z [ZMOD M]) :
    contactEval f u v ≡ contactEval f w z [ZMOD M] := by
  induction f with
  | constant c => exact Int.ModEq.refl c
  | u => exact hu
  | v => exact hv
  | add f g hf hg => exact hf.add hg
  | mul f g hf hg => exact hf.mul hg
  | pow f n hf => exact hf.pow n

/-- A zero coefficient certificate gives actual divisibility at every
integer argument divisible by r. -/
theorem contact_jet_zero_dvd (a : ℕ) (U : List ℤ) (f : ContactExpr)
    {r v : ℤ} (hv : r ∣ v)
    (hcheck : contactJet a U f = List.replicate a 0) :
    r^a ∣ contactEval f (jetEval U v) v := by
  have hs := contact_jet_sound a U f hv
  rw [hcheck,jet_eval_zeroes] at hs
  exact Int.modEq_zero_iff_dvd.mp hs.symm

theorem jet_eval_diff_factor (as : List ℤ) (x w : ℤ) :
    ∃ k : ℤ, jetEval as x - jetEval as w = (x-w)*k := by
  induction as with
  | nil => exact ⟨0,by simp [jetEval]⟩
  | cons c cs ih =>
    obtain ⟨k,hk⟩ := ih
    refine ⟨jetEval cs x+w*k,?_⟩
    simp only [jetEval]
    linear_combination w*hk

/-- The scaled defining equation has linear coefficient one. For local
arguments divisible by r its divided difference is one modulo r. -/
theorem jet_unit_diff (as : List ℤ) {r x w : ℤ}
    (hx : r ∣ x) (hw : r ∣ w) :
    ∃ c : ℤ, (x+x^2*jetEval as x)-(w+w^2*jetEval as w)
      = (x-w)*(1+r*c) := by
  obtain ⟨k,hk⟩ := jet_eval_diff_factor as x w
  obtain ⟨b,hb⟩ := hx
  obtain ⟨d,hd⟩ := hw
  refine ⟨(b+d)*jetEval as x+r*d^2*k,?_⟩
  have h1 : (x+x^2*jetEval as x)-(w+w^2*jetEval as w)
      = (x-w)*(1+(x+w)*jetEval as x+w^2*k) := by
    linear_combination w^2*hk
  rw [h1,hb,hd]
  ring

/-- Local transport works with a congruence, not just an exact root.
This is the modular Hensel-uniqueness step needed for scaled certificates. -/
theorem jet_scaled_unique (a : ℕ) (as : List ℤ) {r x w T : ℤ}
    (hx : r ∣ x) (hw : r ∣ w)
    (hroot : x+x^2*jetEval as x ≡ T [ZMOD r^a])
    (hjet : w+w^2*jetEval as w ≡ T [ZMOD r^a]) :
    x ≡ w [ZMOD r^a] := by
  obtain ⟨c,hc⟩ := jet_unit_diff as hx hw
  have hd := Int.modEq_iff_dvd.mp (hjet.trans hroot.symm)
  rw [hc] at hd
  have h := contact_cancel_unit a hd
  exact (Int.modEq_iff_dvd.mpr h).symm

theorem jet_eval_zero_const_dvd (cs : List ℤ) {r v : ℤ} (hv : r ∣ v) :
    r ∣ jetEval (0::cs) v := by
  simp only [jetEval,zero_add]
  exact dvd_mul_of_dvd_left hv _

/-- Given an actual modular root and a checked local jet, every checked
contact expression vanishes modulo r^a at that root. -/
theorem contact_certificate_transport (a : ℕ) (cs U : List ℤ) (B : ContactExpr)
    {r x v T : ℤ} (hx : r ∣ x) (hv : r ∣ v)
    (hzero : ∃ us, U = 0::us)
    (hroot : x+x^2*jetEval cs x ≡ T [ZMOD r^a])
    (hjet : jetEval U v+(jetEval U v)^2*jetEval cs (jetEval U v)
      ≡ T [ZMOD r^a])
    (hB : contactJet a U B = List.replicate a 0) :
    r^a ∣ contactEval B x v := by
  have hW : r ∣ jetEval U v := by
    obtain ⟨us,rfl⟩ := hzero
    exact jet_eval_zero_const_dvd us hv
  have hu := jet_scaled_unique a cs hx hW hroot hjet
  have hcong := contact_eval_congr B hu (Int.ModEq.refl v)
  have hdiv := contact_jet_zero_dvd a U B hv hB
  exact Int.modEq_zero_iff_dvd.mp
    (hcong.trans (Int.modEq_zero_iff_dvd.mpr hdiv))


/-! ## Center-column lower-bound assembly

This is independent of the specific contact vectors. It isolates the
remaining archimedean obligations as the four strict upper bounds.
-/

theorem center_column_lower_assembly
    {N v g1 g2 g3 g4 g5 K1 K2 : ℤ}
    (hN : 0 < N) (hv : 0 < v) (hNv : N < 2*v)
    (hg1 : 0 < g1) (hg2 : 0 < g2) (hg3 : 0 < g3)
    (hg4 : 0 < g4) (hg5 : 0 < g5) (hK1 : 0 < K1) (hK2 : 0 < K2)
    (hcov : v ∣ g1*g2*g3*g4*g5)
    (h1 : g1^69 < K1*N^15) (h2 : g2^69 < K2*N^15)
    (h4 : g4^69 < K2*N^15) (h5 : g5^69 < K1*N^15) :
    N^9 < 2^69*K1^2*K2^2*g3^69 := by
  obtain ⟨q,hq⟩ := hcov
  have hqpos : 0 < q := by
    by_contra! hqneg
    have hh : v*q ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hv.le hqneg
    have hp : 0 < g1*g2*g3*g4*g5 := by positivity
    linarith
  have hcover : v ≤ g1*g2*g3*g4*g5 := by
    rw [hq]
    nlinarith only [mul_nonneg hv.le (show 0 ≤ q-1 by omega)]
  have hbase : N < 2*(g1*g2*g3*g4*g5) := by linarith
  have hpower : N^69 < (2*(g1*g2*g3*g4*g5))^69 := by
    gcongr
  have hp : N^69 < 2^69*(g1^69*g5^69)*(g2^69*g4^69)*g3^69 := by
    convert hpower using 1 <;> ring
  have h15 : g1^69*g5^69 < K1^2*N^30 := by
    calc
      _ < (K1*N^15)*g5^69 := mul_lt_mul_of_pos_right h1 (by positivity)
      _ < (K1*N^15)*(K1*N^15) := mul_lt_mul_of_pos_left h5 (by positivity)
      _ = _ := by ring
  have h24 : g2^69*g4^69 < K2^2*N^30 := by
    calc
      _ < (K2*N^15)*g4^69 := mul_lt_mul_of_pos_right h2 (by positivity)
      _ < (K2*N^15)*(K2*N^15) := mul_lt_mul_of_pos_left h4 (by positivity)
      _ = _ := by ring
  have hpair : (g1^69*g5^69)*(g2^69*g4^69) < (K1^2*N^30)*(K2^2*N^30) := by
    calc
      _ < (K1^2*N^30)*(g2^69*g4^69) := mul_lt_mul_of_pos_right h15 (by positivity)
      _ < _ := mul_lt_mul_of_pos_left h24 (by positivity)
  have hupper : N^69 < (2^69*K1^2*K2^2*g3^69)*N^60 := by
    calc
      _ < 2^69*(g1^69*g5^69)*(g2^69*g4^69)*g3^69 := hp
      _ = 2^69*((g1^69*g5^69)*(g2^69*g4^69))*g3^69 := by ring
      _ < 2^69*((K1^2*N^30)*(K2^2*N^30))*g3^69 :=
        mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left hpair (by positivity)) (by positivity)
      _ = _ := by ring
  by_contra! hh
  have hm := mul_le_mul_of_nonneg_right hh (show 0 ≤ N^60 by positivity)
  have hprod : N^9*N^60=N^69 := by rw [← pow_add]
  rw [hprod] at hm
  exact (not_lt_of_ge hm) hupper

def columnGcd (m n i : ℤ) : ℤ := GCDMonoid.gcd (n+3) (m+i)

theorem center_column_gcd_coverage {m n : ℤ} (h : RatioFour 5 m n) :
    n+3 ∣ columnGcd m n 1*columnGcd m n 2*columnGcd m n 3*
      columnGcd m n 4*columnGcd m n 5 := by
  have hc := ratio_four_column_coverage (k := 5) (j := 2) h.2.2.2 (by decide)
  norm_num [Finset.prod_range_succ, Finset.prod_range_zero, columnGcd, ← add_assoc] at hc ⊢
  -- The range expansion leaves some integer offsets left-associated.
  -- Normalize the offsets before comparing the gcd expressions.
  rw [show n+2+1=n+3 by ring,
      show m+1+1=m+2 by ring,
      show m+2+1=m+3 by ring,
      show m+3+1=m+4 by ring,
      show m+4+1=m+5 by ring] at hc
  exact hc

theorem center_column_gcd_pos {m n : ℤ} (h : RatioFour 5 m n) (i : ℤ) :
    0 < columnGcd m n i := by
  unfold columnGcd
  rw [← Int.coe_gcd]
  have hn : n+3 ≠ 0 := by have := h.2.1; omega
  exact_mod_cast Int.gcd_pos_of_ne_zero_left (m+i) hn

/-- The lower bound on the actual original curve, conditional only on
the four noncentral analytic upper estimates, with constants kept abstract
to avoid expanding thousands of decimal digits in symbolic proofs. -/
theorem ratio_four_center_lower_from_bounds {m n K1 K2 : ℤ} (h : RatioFour 5 m n)
    (hK1 : 0 < K1) (hK2 : 0 < K2)
    (h1 : (columnGcd m n 1)^69 < K1*(n+5)^15)
    (h2 : (columnGcd m n 2)^69 < K2*(n+5)^15)
    (h4 : (columnGcd m n 4)^69 < K2*(n+5)^15)
    (h5 : (columnGcd m n 5)^69 < K1*(n+5)^15) :
    (n+5)^9 < 2^69*K1^2*K2^2*(columnGcd m n 3)^69 := by
  have hn := h.2.1
  exact center_column_lower_assembly (v := n+3) (by omega) (by omega) (by omega)
    (center_column_gcd_pos h 1) (center_column_gcd_pos h 2)
    (center_column_gcd_pos h 3) (center_column_gcd_pos h 4)
    (center_column_gcd_pos h 5) hK1 hK2 (center_column_gcd_coverage h) h1 h2 h4 h5


/-! ## Part XVI: finite arithmetic in the Prym logarithm certificate

The local integration argument is external to Lean. These definitions
check the actual finite Hensel/Newton-sum arithmetic, not assumed rows.
-/

def prymP1 (x : ℤ) : ℤ := 5*x^4-15*x^2+4
def prymP2 (x : ℤ) : ℤ := 20*x^3-30*x
def inv7 (x : ℤ) : ℤ := x^5 % 7

def lineC0 (a b y : ℤ) : ℤ := centeredFive (a*y+b)-4*centeredFive y
def lineC1 (a b y : ℤ) : ℤ := a*prymP1 (a*y+b)-4*prymP1 y
def lineC2 (a b y : ℤ) : ℤ :=
  a^2*(10*(a*y+b)^3-15*(a*y+b))-4*(10*y^3-15*y)
def lineC3 (a b y : ℤ) : ℤ :=
  a^3*(10*(a*y+b)^2-5)-4*(10*y^2-5)

theorem line_taylor (a b y t : ℤ) :
    centeredFive (a*(y+t)+b)-4*centeredFive (y+t) =
      lineC0 a b y+lineC1 a b y*t+lineC2 a b y*t^2+lineC3 a b y*t^3+
        (5*a^4*(a*y+b)-20*y)*t^4+(a^5-4)*t^5 := by
  unfold lineC0 lineC1 lineC2 lineC3 prymP1 centeredFive
  ring

def logH (j : ℕ) (x y : ℤ) : ℤ :=
  match j with
  | 0 => 1
  | 1 => x^2
  | 2 => x*y
  | 3 => y^2
  | 4 => x
  | _ => y

def logHderiv (j : ℕ) (x y xp : ℤ) : ℤ :=
  match j with
  | 0 => 0
  | 1 => 2*x*xp
  | 2 => y*xp+x
  | 3 => 2*y
  | 4 => xp
  | _ => 1

def localLog7 (a b x y : ℤ) (e j : ℕ) : ℤ :=
  let d := inv7 (prymP1 x)
  let xp := (4*prymP1 y*d)%7
  let H := logH j x y
  let Hp := logHderiv j x y xp
  let A := H*d
  let B := Hp*d-H*prymP2 x*xp*d*d
  if e=1 then (A*(lineC0 a b y/7)*inv7 (lineC1 a b y))%7
  else
    let b0 := ((lineC0 a b y/7)*inv7 (lineC2 a b y))%7
    let b1 := ((lineC1 a b y/7-lineC3 a b y*b0)*inv7 (lineC2 a b y))%7
    (A*b1+B*b0)%7

abbrev LogPoint := ℤ × ℤ × ℕ
def lineLog7 (a b : ℤ) (pts : List LogPoint) : List ℤ :=
  (List.range 6).map fun j =>
    (pts.foldl (fun s pt => s+localLog7 a b pt.1 pt.2.1 pt.2.2 j) 0)%7

def logPts1 : List LogPoint := [(-1,-2,1),(0,-1,2),(1,0,1),(2,1,1)]
def logPts2 : List LogPoint := [(2,-2,1),(-2,-1,1),(1,0,1),(0,2,2)]
def logPts3 : List LogPoint := [(-1,-1,1),(2,0,2),(-2,1,1),(1,2,1)]
def logPts4 : List LogPoint := [(0,-2,1),(1,0,1),(-2,1,1),(2,2,2)]

def validLogPoint (a b : ℤ) (pt : LogPoint) : Bool :=
  let x := pt.1
  let y := pt.2.1
  let e := pt.2.2
  decide (centeredFive x = 0 ∧ centeredFive y = 0 ∧
    (a*y+b-x)%7=0 ∧ prymP1 x%7≠0 ∧ lineC0 a b y%7=0 ∧
    ((e=1 ∧ lineC1 a b y%7≠0) ∨
      (e=2 ∧ lineC1 a b y%7=0 ∧ lineC2 a b y%7≠0)))

def validLogLine (a b : ℤ) (pts : List LogPoint) : Bool :=
  decide ((a^5-4)%7≠0 ∧ (pts.map (fun pt => pt.2.2)).sum=5 ∧
    (pts.map (fun pt => pt.2.1%7)).Nodup) &&
  pts.all (validLogPoint a b)

theorem log7_line_checks :
    validLogLine 1 1 logPts1 = true ∧ validLogLine 3 1 logPts2 = true ∧
    validLogLine 3 2 logPts3 = true ∧ validLogLine 4 1 logPts4 = true := by
  decide

theorem log7_rows :
    lineLog7 1 1 logPts1 = [1,0,0,1,0,6] ∧
    lineLog7 3 1 logPts2 = [5,6,3,5,4,2] ∧
    lineLog7 3 2 logPts3 = [5,4,0,1,2,2] ∧
    lineLog7 4 1 logPts4 = [6,3,0,5,3,1] := by
  decide

-- Laplace expansion on the first row of the displayed 4 by 4 matrix.
theorem log7_anti_det_unit :
    (1*(6*(0*5-1*0)-3*(4*5-1*3)+5*(4*0-0*3))-
      1*(5*(4*0-0*3)-6*(5*0-0*6)+3*(5*3-4*6)) : ℤ) % 7 = 4 := by
  decide

theorem log7_invariant_det_unit : ((0*2-6*4 : ℤ) % 7) = 4 := by decide


/-! ## Part XVII: finite checks for the complementary Prym descent.
The Galois cohomology and Neron model arguments remain external. -/

def detRows : ℕ → List (List ℤ) → ℤ
  | 0, _ => 1
  | k+1, rows =>
    (List.range (k+1)).foldl (fun s j =>
      s + (-1 : ℤ)^j * (((rows.headD [])[j]?).getD 0) *
        detRows k (rows.tail.map (fun row => row.eraseIdx j))) 0

def quinticNorm (cs : List ℤ) : ℤ :=
  detRows 5 ((List.range 5).map fun i => (List.range 5).map fun j =>
    if j ≤ i then (cs[i-j]?).getD 0 else 2*(cs[5+i-j]?).getD 0)

theorem branch_field_norm_checks :
    quinticNorm [0,1,0,0,0] = 2 ∧
    quinticNorm [1,1,0,0,0] = 3 ∧
    quinticNorm [1,0,1,0,0] = 5 ∧
    quinticNorm [1,1,1,0,0] = 7 ∧
    quinticNorm [1,1,1,0,1] = 13 ∧
    quinticNorm [-1,0,1,1,0] = 1 ∧
    quinticNorm [1,-1,1,-1,1] = 81 := by decide

theorem branch_three_identity (t : ℤ) :
    (t+1)*(t^4-t^3+t^2-t+1)=t^5+1 := by ring

theorem branch_unit_residue :
    (((-1:ℤ)^3+(-1:ℤ)^2-1)%3=2) := by decide

def nodePairs (p : ℤ) (xs : List ℤ) : List (ℤ × ℤ) :=
  xs.flatMap fun x => (xs.filter fun y =>
    (centeredFive x-4*centeredFive y)%p=0).map fun y => (x,y)

def nodeThicknessOne (p : ℤ) (xy : ℤ × ℤ) : Bool :=
  decide ((centeredFive xy.1-4*centeredFive xy.2)%p=0 ∧
    (centeredFive xy.1-4*centeredFive xy.2)%(p*p)≠0 ∧
    prymP2 xy.1%p≠0 ∧ prymP2 xy.2%p≠0)

theorem prym_bad_nodes_139 :
    ([45,52,87,94] : List ℤ).all (fun x => decide (prymP1 x%139=0)) = true ∧
    nodePairs 139 [45,52,87,94] = [(52,94),(87,45)] ∧
    (nodePairs 139 [45,52,87,94]).all (nodeThicknessOne 139) = true := by decide

theorem prym_bad_nodes_349 :
    ([46,128,221,303] : List ℤ).all (fun x => decide (prymP1 x%349=0)) = true ∧
    nodePairs 349 [46,128,221,303] = [(128,303),(221,46)] ∧
    (nodePairs 349 [46,128,221,303]).all (nodeThicknessOne 349) = true := by decide


/-! ## Part XVIII: the nontrivial complementary class and exact local intersection.
These finite square-class calculations are separate from the arithmetic-geometric proof. -/

def qChar (p v : ℤ) (e : ℕ) : ℤ := if v^e%p=1 then 0 else 1

def normCharRow (p c d : ℤ) (e : ℕ) : List ℤ :=
  let h := fun t : ℤ => t^2+c*t+d
  [-2,-1,0,2].map fun t => (qChar p (h t) e+qChar p (h 4) e)%2

theorem prym_norm_character_rows :
    normCharRow 13 3 4 6 = [0,0,1,1] ∧
    normCharRow 17 (-5) (-1) 8 = [1,0,1,0] ∧
    normCharRow 19 (-8) (-2) 9 = [1,0,0,0] ∧
    normCharRow 37 16 48 18 = [0,1,1,1] := by decide

theorem prym_norm_character_det :
    detRows 4 [[0,0,1,1],[1,0,1,0],[1,0,0,0],[0,1,1,1]] % 2 = 1 := by decide

theorem prym_complementary_global_nontrivial :
    (15*((4:ℤ)^4-1))%7=3 ∧
    (List.range 7).any (fun j => decide ((j*j)%7=3)) = false := by decide

theorem prym_fiber_half_identity (y : ℤ) :
    -129*y^4+660*y^2-576 = -3*(43*y^2-48)*(y^2-4) := by ring

theorem prym_half_square_unit :
    (3*43^3 : ℤ)%8 = 1 := by decide

def res5mul (a b : List ℤ) : List ℤ :=
  (List.range 5).map fun k =>
    ((List.range 5).foldl (fun s i =>
      s+(a[i]?).getD 0*(b[(5+k-i)%5]?).getD 0*(if i>k then 2 else 1)) 0) %
      (if k=0 then 8 else 4)

def res5one : List ℤ := [1,0,0,0,0]
def res5products : List (List ℤ) → List (List ℤ)
  | [] => [res5one]
  | a::as =>
    let q := res5products as
    q ++ q.map (res5mul a)

def res5parities : List (List ℤ) :=
  (List.range 16).map fun j =>
    [1,((j%2:ℕ):ℤ),((j/2%2:ℕ):ℤ),((j/4%2:ℕ):ℤ),((j/8%2:ℕ):ℤ)]

def res5squares : List (List ℤ) := res5parities.map fun a => res5mul a a

def prymGlobalUnits : List (List ℤ) :=
  [[-1,1,0,0,0],[-1,0,1,1,0],[1,-1,1,-1,1]]

def prymLocalUnits : List (List ℤ) :=
  [[-15,0,0,0,15],[-27,0,-27,0,54]]

def prymGlobalProducts : List (List ℤ) := res5products prymGlobalUnits
def prymLocalProducts : List (List ℤ) := res5products prymLocalUnits

def prymSquareIntersection : List (ℕ × ℕ) :=
  (List.range 8).flatMap fun i =>
    ((List.range 4).filter fun j =>
      res5squares.contains (res5mul
        ((prymGlobalProducts[i]?).getD res5one)
        ((prymLocalProducts[j]?).getD res5one))).map fun j => (i,j)

theorem prym_global_local_intersection :
    prymSquareIntersection = [(0,0),(5,2)] := by decide


/-! Part XIX: elementary arithmetic and Pluecker identity.
The curve-theoretic specialization and rank computations remain external. -/
theorem quotient_degree_candidates (D m : ℕ) (hD : 2 ≤ D)
    (hm : 1 ≤ m) (hRH : 5*(m-1) ≤ 2*D+2) (himp : D < 2*m) :
    (D = 2 ∧ 2 ≤ m) ∨ (D = 3 ∧ 2 ≤ m) ∨ (D = 4 ∧ 3 ≤ m) ∨
    (D = 5 ∧ 3 ≤ m) ∨ (D = 7 ∧ 4 ≤ m) ∨ (D = 9 ∧ 5 ≤ m) := by
  omega

theorem pencil_plucker_identity {R : Type*} [CommRing R]
    (a b c d e f g h : R) :
    (a*f-b*e)*(c*h-d*g) - (a*g-c*e)*(b*h-d*f) +
      (a*h-d*e)*(b*g-c*f) = 0 := by ring


/-! ## Part XXI: primitive cofactor and mixed local restrictions.
The quadratic ideal class group argument is written separately. -/

def cofactorResidual (g p q : ℤ) : ℤ :=
  5*(p^2+4*p*q+16*q^2) -
    g^2*(p^4+4*p^3*q+16*p^2*q^2+64*p*q^3+256*q^4)

theorem center_cofactor_formula {g p q h : ℤ} (hg : g ≠ 0)
    (he : centeredFive (g*p)=4*centeredFive (g*q))
    (hh : g^2*h=4*(4*q-p)) :
    h=5*(4*q^3-p^3)-g^2*(4*q^5-p^5) := by
  have hp := center_primitive_identity hg he
  have hz : g^2*(h-5*(4*q^3-p^3)+g^2*(4*q^5-p^5))=0 := by
    linear_combination hp + hh
  have hz' := (mul_eq_zero.mp hz).resolve_left (pow_ne_zero 2 hg)
  linarith only [hz']

theorem cofactor_residual_identity (g p q : ℤ) :
    5*(4*q^3-p^3)-g^2*(4*q^5-p^5) =
      60*q^3*(17*(g*q)^2-5)+(4*q-p)*cofactorResidual g p q := by
  unfold cofactorResidual
  ring

/-- This is the actual cofactor divisibility on the original equation. -/
theorem center_cofactor_norm_dvd {g p q h : ℤ} (hg : g ≠ 0)
    (hc : IsCoprime p q)
    (he : centeredFive (g*p)=4*centeredFive (g*q))
    (hh : g^2*h=4*(4*q-p)) :
    h ∣ 240*(17*(g*q)^2-5) := by
  have hres := (center_cofactor_formula hg he hh).trans
    (cofactor_residual_identity g p q)
  have hd : (4*q-p) ∣ q^3*(60*g^2*(17*(g*q)^2-5)) := by
    refine ⟨4-g^2*cofactorResidual g p q, ?_⟩
    linear_combination hh - g^2*hres
  obtain ⟨s,t,hst⟩ := hc
  have hcop : IsCoprime (4*q-p) q :=
    ⟨-s,4*s+t,by linear_combination hst⟩
  obtain ⟨u,v,huv⟩ := hcop.pow_right (n := 3)
  obtain ⟨k,hk⟩ := hd
  have hd2 : (4*q-p) ∣ 60*g^2*(17*(g*q)^2-5) := by
    refine ⟨u*(60*g^2*(17*(g*q)^2-5))+v*k,?_⟩
    linear_combination -(60*g^2*(17*(g*q)^2-5))*huv+v*hk
  obtain ⟨w,hw⟩ := hd2
  refine ⟨w,?_⟩
  have hz : g^2*(240*(17*(g*q)^2-5)-h*w)=0 := by
    linear_combination 4*hw-w*hh
  have hz' := (mul_eq_zero.mp hz).resolve_left (pow_ne_zero 2 hg)
  linarith only [hz']

theorem center_cofactor_cubic_dvd {g p q h : ℤ} (hg : g ≠ 0)
    (he : centeredFive (g*p)=4*centeredFive (g*q))
    (hh : g^2*h=4*(4*q-p)) :
    g^2 ∣ 64*(h+300*q^3) := by
  have hf := center_cofactor_formula hg he hh
  refine ⟨80*h*(p^2+4*p*q+16*q^2)-64*(4*q^5-p^5),?_⟩
  linear_combination 64*hf-80*(p^2+4*p*q+16*q^2)*hh

/-- Uniform common-divisor restriction, without a parity case split.
The manuscript sharpens 1200 to 300 by an elementary dyadic argument. -/
theorem center_cofactor_common_dvd {g q h r : ℤ}
    (hh : h ∣ 240*(17*(g*q)^2-5))
    (hr : r ∣ h) (hg : r ∣ g^2) :
    r ∣ 1200 := by
  obtain ⟨k,hk⟩ := dvd_trans hr hh
  obtain ⟨s,hs⟩ := hg
  refine ⟨4080*s*q^2-k,?_⟩
  linear_combination -hk+4080*q^2*hs

/-- Outside the fixed multiplier, a prime factor of the cofactor must
admit the explicit square root 17*y of 85 in its residue field. -/
theorem center_cofactor_local_square {h y r : ℤ}
    (hh : h ∣ 240*(17*y^2-5)) (hr : r ∣ h)
    (hc : IsCoprime r 240) :
    r ∣ (17*y)^2-85 := by
  obtain ⟨k,hk⟩ := dvd_trans hr hh
  obtain ⟨u,v,huv⟩ := hc
  refine ⟨17*(u*(17*y^2-5)+v*k),?_⟩
  linear_combination -17*(17*y^2-5)*huv+17*v*hk

theorem center_cofactor_not_seventeen {h y : ℤ}
    (hh : h ∣ 240*(17*y^2-5)) :
    ¬ (17:ℤ) ∣ h := by
  intro hd
  have hdiv := dvd_trans hd hh
  obtain ⟨k,hk⟩ := hdiv
  have hz : (1200:ℤ)=17*(240*y^2-k) := by linear_combination -hk
  have hn : (17:ℤ) ∣ 1200 := ⟨_,hz⟩
  norm_num at hn

/-- Mixed determinant divisibility for any two primitive pairs.
This is independent of the archimedean gap estimate. -/
theorem cofactor_mixed_determinant {p1 q1 p2 q2 r : ℤ}
    (h1 : r ∣ 4*q1-p1) (h2 : r ∣ 4*q2-p2) :
    r ∣ p2*q1-p1*q2 := by
  obtain ⟨a,ha⟩ := h1
  obtain ⟨b,hb⟩ := h2
  refine ⟨a*q2-b*q1,?_⟩
  linear_combination q2*ha-q1*hb

theorem cofactor_quadratic_constants :
    9^2-85 = (-4:ℤ) ∧ 11^2-85 = (36:ℤ) ∧
    (85:ℤ) % 8 = 5 ∧ (85:ℤ)%3=1 ∧
    (12:ℤ)%5=2 ∧ (-12:ℤ)%5=3 ∧ 255< (256:ℤ) := by decide


/-! Part XXII: abstract integer assembly of the effective abc reduction.
The contact and radical bounds are explicit hypotheses, not imported axioms. -/
theorem abc_radical_power_assembly {g q y c R C T : ℤ}
    (hg : 0 < g) (hq : 0 < q) (hR : 0 < R)
    (hC : 0 < C) (hT : 0 < T)
    (hyq : y = g*q) (hc : q^5 ≤ c)
    (hr : R*g^2 < C*q^5)
    (habc : c^20 ≤ T^20*R^21) :
    g^47 < C^21*T^20*y^5 := by
  have hy : 0 < y := by rw [hyq]; positivity
  have hr21 : (R*g^2)^21 < (C*q^5)^21 := by gcongr
  have hm := mul_lt_mul_of_pos_right hr21 (show 0 < g^5 by positivity)
  have hpow : (g^2)^21*g^5 = g^47 := by rw [← pow_mul, ← pow_add]
  have hqpow : (q^5)^21 = q^100*q^5 := by rw [← pow_mul, ← pow_add]
  have hp : R^21*g^47 < C^21*q^100*y^5 := by
    rw [hyq, mul_pow]
    calc
      R^21*g^47 = (R*g^2)^21*g^5 := by rw [mul_pow,mul_assoc,hpow]
      _ < (C*q^5)^21*g^5 := hm
      _ = (C^21*(q^5)^21)*g^5 :=
        congrArg (fun z : ℤ => z*g^5) (mul_pow C (q^5) 21)
      _ = (C^21*(q^100*q^5))*g^5 :=
        congrArg (fun z : ℤ => (C^21*z)*g^5) hqpow
      _ = ((C^21*q^100)*q^5)*g^5 :=
        congrArg (fun z : ℤ => z*g^5) (mul_assoc (C^21) (q^100) (q^5)).symm
      _ = (C^21*q^100)*(q^5*g^5) := mul_assoc _ _ _
      _ = _ := congrArg (fun z : ℤ => (C^21*q^100)*z) (mul_comm (q^5) (g^5))
  have hc20 : q^100 ≤ c^20 := by
    have ht : (q^5)^20 ≤ c^20 := by gcongr
    simpa only [← pow_mul] using ht
  have hfinal : R^21*g^47 < R^21*(C^21*T^20*y^5) := by
    calc
      _ < C^21*q^100*y^5 := hp
      _ ≤ C^21*c^20*y^5 :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hc20 (by positivity)) (by positivity)
      _ ≤ C^21*(T^20*R^21)*y^5 :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left habc (by positivity)) (by positivity)
      _ = _ := by ac_rfl
  exact lt_of_mul_lt_mul_left hfinal (show 0 ≤ R^21 by positivity)

theorem abc_contact_height_assembly {y g K L : ℤ}
    (hy : 0 < y) (hg : 0 < g) (hK : 0 < K) (hL : 0 < L)
    (hcontact : y^14 < K*g^110)
    (hupper : g^47 < L*y^5) :
    y^108 < K^47*L^110 := by
  have h1 : (y^14)^47 < (K*g^110)^47 := by gcongr
  have h2 : (g^47)^110 < (L*y^5)^110 := by gcongr
  have h1' : y^658 < K^47*g^5170 := by
    simpa only [mul_pow, ← pow_mul] using h1
  have h2' : g^5170 < L^110*y^550 := by
    simpa only [mul_pow, ← pow_mul] using h2
  have h3 : y^658 < (K^47*L^110)*y^550 := by
    calc
      _ < K^47*g^5170 := h1'
      _ < K^47*(L^110*y^550) := mul_lt_mul_of_pos_left h2' (by positivity)
      _ = _ := (mul_assoc (K^47) (L^110) (y^550)).symm
  have hprod : y^108*y^550=y^658 := by rw [← pow_add]
  rw [← hprod] at h3
  exact lt_of_mul_lt_mul_right h3 (show 0 ≤ y^550 by positivity)

/-! Part XXIII: exact divisor constituents of prime transport cuts.
The real finite-difference inequalities and combinatorial existence of
the complete transport matrix are external written proofs. -/

theorem transport_half_difference {a b t : ℤ} (ha : t ∣ a) (hb : t ∣ b) :
    t ∣ a-2*b := by
  obtain ⟨u,hu⟩ := ha
  obtain ⟨v,hv⟩ := hb
  refine ⟨u-2*v,?_⟩
  rw [hu,hv]
  ring

theorem transport_same_cut {a b c d r s : ℤ}
    (ha : r ∣ a) (hc : r ∣ c) (hb : s ∣ b) (hd : s ∣ d) :
    r*s ∣ a*d-b*c := by
  obtain ⟨a',ha'⟩ := ha
  obtain ⟨b',hb'⟩ := hb
  obtain ⟨c',hc'⟩ := hc
  obtain ⟨d',hd'⟩ := hd
  refine ⟨a'*d'-b'*c',?_⟩
  rw [ha',hb',hc',hd']
  ring

theorem transport_opposite_cut {a b c d r s : ℤ}
    (ha : r ∣ a) (hd : r ∣ d) (hb : s ∣ b) (hc : s ∣ c) :
    r*s ∣ b*d-a*c := by
  obtain ⟨a',ha'⟩ := ha
  obtain ⟨b',hb'⟩ := hb
  obtain ⟨c',hc'⟩ := hc
  obtain ⟨d',hd'⟩ := hd
  refine ⟨b'*d'-a'*c',?_⟩
  rw [ha',hb',hc',hd']
  ring

def cubeU (x a b : ℤ) : ℤ := x*(x+a+b)
def cubeV (x a b : ℤ) : ℤ := (x+a)*(x+b)

theorem cube_four_same_identity (x y a b : ℤ) :
    cubeU x a b*cubeV y a b-cubeV x a b*cubeU y a b =
      a*b*(x-y)*(x+y+a+b) := by
  unfold cubeU cubeV
  ring

theorem cube_four_opposite_identity (x y a b : ℤ) :
    cubeV x a b*cubeV y a b-cubeU x a b*cubeU y a b =
      a*b*(cubeV x a b+cubeV y a b-a*b) := by
  unfold cubeU cubeV
  ring

theorem cube_four_same_dvd {x y a b r s : ℤ}
    (h1 : r ∣ cubeU x a b) (h2 : r ∣ cubeU y a b)
    (h3 : s ∣ cubeV x a b) (h4 : s ∣ cubeV y a b) :
    r*s ∣ a*b*(x-y)*(x+y+a+b) := by
  rw [← cube_four_same_identity]
  exact transport_same_cut h1 h2 h3 h4

theorem cube_four_opposite_dvd {x y a b r s : ℤ}
    (h1 : r ∣ cubeU x a b) (h2 : r ∣ cubeV y a b)
    (h3 : s ∣ cubeV x a b) (h4 : s ∣ cubeU y a b) :
    r*s ∣ a*b*(cubeV x a b+cubeV y a b-a*b) := by
  rw [← cube_four_opposite_identity]
  exact transport_opposite_cut h1 h2 h3 h4

end Erdos686

#print axioms Erdos686.diagonal_congruence
#print axioms Erdos686.residual_plus_nonroot
#print axioms Erdos686.taylor_sum_dvd
#print axioms Erdos686.energy_cauchy
#print axioms Erdos686.energy_gap_example

#print axioms Erdos686.matching_grid_tangent
#print axioms Erdos686.runge_positive_integer_gap

#print axioms Erdos686.contact_cancel_unit
#print axioms Erdos686.contact_transport
#print axioms Erdos686.private_prime_unique
#print axioms Erdos686.centered_cube_dvd
#print axioms Erdos686.centered_fifth_dvd
#print axioms Erdos686.power_threshold

#print axioms Erdos686.center_determinant_dvd
#print axioms Erdos686.center_gap_integer
#print axioms Erdos686.center_primitive_identity
#print axioms Erdos686.center_primitive_square_dvd

#print axioms Erdos686.center_contact_identity
#print axioms Erdos686.center_contact_eleven_dvd
#print axioms Erdos686.split_field_torsion_prime_excluded

#print axioms Erdos686.block_term_dvd
#print axioms Erdos686.gcd_block_dvd_prod
#print axioms Erdos686.ratio_four_column_coverage
#print axioms Erdos686.ratio_four_centered
#print axioms Erdos686.centered_ratio_lt_four_thirds
#print axioms Erdos686.center_cubic_bounds
#print axioms Erdos686.center_contact_sign_bound
#print axioms Erdos686.center_contact_upper_bound
#print axioms Erdos686.ratio_four_center_upper_bound

#print axioms Erdos686.large_number_prime_power
#print axioms Erdos686.large_int_gcd_prime_power
#print axioms Erdos686.private_prime_grid
#print axioms Erdos686.private_prime_cardinality

#print axioms Erdos686.jet_eval_take_dvd
#print axioms Erdos686.contact_jet_sound
#print axioms Erdos686.contact_jet_zero_dvd
#print axioms Erdos686.jet_scaled_unique
#print axioms Erdos686.contact_certificate_transport

#print axioms Erdos686.center_column_lower_assembly
#print axioms Erdos686.center_column_gcd_coverage
#print axioms Erdos686.ratio_four_center_lower_from_bounds

#print axioms Erdos686.line_taylor
#print axioms Erdos686.log7_line_checks
#print axioms Erdos686.log7_rows
#print axioms Erdos686.log7_anti_det_unit
#print axioms Erdos686.log7_invariant_det_unit

#print axioms Erdos686.branch_field_norm_checks
#print axioms Erdos686.branch_three_identity
#print axioms Erdos686.branch_unit_residue
#print axioms Erdos686.prym_bad_nodes_139
#print axioms Erdos686.prym_bad_nodes_349

#print axioms Erdos686.prym_norm_character_rows
#print axioms Erdos686.prym_norm_character_det
#print axioms Erdos686.prym_complementary_global_nontrivial
#print axioms Erdos686.prym_fiber_half_identity
#print axioms Erdos686.prym_half_square_unit
#print axioms Erdos686.prym_global_local_intersection

#print axioms Erdos686.quotient_degree_candidates
#print axioms Erdos686.pencil_plucker_identity

#print axioms Erdos686.center_cofactor_formula
#print axioms Erdos686.cofactor_residual_identity
#print axioms Erdos686.center_cofactor_norm_dvd
#print axioms Erdos686.center_cofactor_cubic_dvd
#print axioms Erdos686.center_cofactor_common_dvd
#print axioms Erdos686.center_cofactor_local_square
#print axioms Erdos686.center_cofactor_not_seventeen
#print axioms Erdos686.cofactor_mixed_determinant
#print axioms Erdos686.cofactor_quadratic_constants

#print axioms Erdos686.abc_radical_power_assembly
#print axioms Erdos686.abc_contact_height_assembly

#print axioms Erdos686.transport_half_difference
#print axioms Erdos686.transport_same_cut
#print axioms Erdos686.transport_opposite_cut
#print axioms Erdos686.cube_four_same_identity
#print axioms Erdos686.cube_four_opposite_identity
#print axioms Erdos686.cube_four_same_dvd
#print axioms Erdos686.cube_four_opposite_dvd


/-! Part XXIV: arithmetic constituents only; cyclotomic norms and
Matveev's analytic inequality are not yet formalized in this repository. -/

theorem cyclotomic_norm_power_bound {p r N B : ℕ}
    (hn : 0 < N) (hd : p^r ∣ N) (hcap : N ≤ B) :
    p^r ≤ B :=
  (Nat.le_of_dvd hn hd).trans hcap

theorem nonresonant_power_exponents {k r : ℕ}
    (hr : 0 < r) (h : 2*r < k) : ¬ (k ∣ 2*r) := by
  intro hd
  exact (not_le_of_gt h) (Nat.le_of_dvd (by omega) hd)

theorem matveev_real_constant_cap :
    (7:ℕ)*30^5*24*2 < 5*2*10^9 := by decide

#print axioms cyclotomic_norm_power_bound
#print axioms nonresonant_power_exponents
#print axioms matveev_real_constant_cap


/-! Part XXV: small Hankel cross-product and residual-chain algebra.
The archimedean and logarithmic estimates are external mathematical inputs. -/
namespace Erdos686

theorem transport_chain_cross_first (a b c d : ℤ) :
    (b*d-c^2)*a+(b*c-a*d)*b+(a*c-b^2)*c=0 := by ring

theorem transport_chain_cross_second (a b c d : ℤ) :
    (b*d-c^2)*b+(b*c-a*d)*c+(a*c-b^2)*d=0 := by ring

theorem transport_chain_ratio_determinant
    {a b c v1 v2 v3 v4 : ℤ}
    (h1 : v1*b=v2*a) (h2 : v3*c=v4*b) :
    v1^2*v3*(a*c-b^2)=a^2*v2*(v1*v4-v2*v3) := by
  linear_combination (v1^2*a)*h2+(v1*a*v4-v3*(v1*b+v2*a))*h1

theorem transport_chain_graph_assembly {k M b a : ℤ}
    (h1 : 7*a≤6*M) (h2 : 6*k-3*b-a≤2*M) :
    42*k-21*b≤20*M := by linarith

theorem transport_chain_graph_sparse {k M b : ℤ}
    (h1 : 42*k-21*b≤20*M) (h2 : M≤2*k) :
    2*k≤21*b := by linarith

end Erdos686

#print axioms Erdos686.transport_chain_cross_first
#print axioms Erdos686.transport_chain_cross_second
#print axioms Erdos686.transport_chain_ratio_determinant
#print axioms Erdos686.transport_chain_graph_assembly
#print axioms Erdos686.transport_chain_graph_sparse


/-! Part XXVI: finite packet and degenerate Hankel arithmetic.
The higher-order determinant height and specialization proof is external. -/
namespace Erdos686

def balanced376Pairs : List (ℕ × ℕ) :=
  [(1,307),(35,305),(85,295),(109,287),
   (119,283),(155,265),(185,245),(211,223)]

theorem balanced376_pair_checks :
    balanced376Pairs.all (fun (a,b) =>
      decide (0<a ∧ a<b ∧ b<376 ∧ a%2=1 ∧ b%2=1 ∧ a^2+b^2=94250)) = true ∧
    (balanced376Pairs.flatMap (fun (a,b) => [a,b])).Nodup ∧
    (3:ℕ)*94250=2*(376^2-1) := by decide

theorem hankel3_last_entry_zero (a b c : ℤ) :
    a*(c*0-0*0)-b*(b*0-c*0)+c*(b*0-c*c) = -c^3 := by ring

end Erdos686

#print axioms Erdos686.balanced376_pair_checks
#print axioms Erdos686.hankel3_last_entry_zero


/-! Part XXVII: projection line divisibility and trade constituents.
The asymptotic graph model and logarithmic separation are written proofs. -/
namespace Erdos686

theorem projection_affine_dvd {g m n i j a b : ℤ}
    (hm : g ∣ m+i) (hn : g ∣ n+j) :
    g ∣ a*m+b*n+a*i+b*j := by
  obtain ⟨u,hu⟩ := hm
  obtain ⟨v,hv⟩ := hn
  refine ⟨a*u+b*v,?_⟩
  linear_combination a*hu+b*hv

theorem projection_rectangular_trade
    (r s t u e1 e2 f1 f2 : ℤ) :
    f1*f2*(r*s*e1)*(t*u*e2) =
    e1*e2*(r*t*f1)*(s*u*f2) := by ring

theorem projection_same_product_trade {p q a b c d : ℤ}
    (hp : p=q) (ha : a=p*c) (hb : b=q*d) :
    d*a=c*b := by rw [ha,hb,hp]; ring

theorem projection_marginal_constants :
    128*(11:ℕ) ≥ 1024 ∧ 2*(975:ℕ)≤16*127 ∧
    2*(65:ℕ)*9≤127*16 := by decide

end Erdos686

#print axioms Erdos686.projection_affine_dvd
#print axioms Erdos686.projection_rectangular_trade
#print axioms Erdos686.projection_same_product_trade
#print axioms Erdos686.projection_marginal_constants


/-! Part XXVIII: centered reflection and matching-power transfer.
The analytic compactness and contact-order arguments are written proofs. -/
namespace Erdos686

theorem block_succ_shift (k : ℕ) (x : ℤ) :
    block (k+1) x = (x+1)*block k (x+1) := by
  induction k with
  | zero => simp [block]
  | succ k ih =>
    change block (k+1) x * (x + ((k+1:ℕ):ℤ) + 1) =
      (x+1)*(block k (x+1)*((x+1)+(k:ℤ)+1))
    rw [ih]
    push_cast
    ring

theorem block_reflect (k : ℕ) (x : ℤ) :
    block k (-x-(k:ℤ)-1) = (-1:ℤ)^k*block k x := by
  induction k generalizing x with
  | zero => simp [block]
  | succ k ih =>
    change block k (-x-((k+1:ℕ):ℤ)-1) *
        ((-x-((k+1:ℕ):ℤ)-1)+(k:ℤ)+1) =
      (-1:ℤ)^(k+1)*block (k+1) x
    rw [show -x-((k+1:ℕ):ℤ)-1 = -(x+1)-(k:ℤ)-1 by push_cast; ring]
    rw [ih (x+1), block_succ_shift, pow_succ]
    ring

theorem antidiagonal_congruence {k : ℕ} {m n : ℤ}
    (h : block k m = 4*block k n) :
    m+n+(k:ℤ)+1 ∣ (4-(-1:ℤ)^k)*block k n := by
  have he : m - (-n-(k:ℤ)-1) = m+n+(k:ℤ)+1 := by ring
  have hd : m+n+(k:ℤ)+1 ∣ m - (-n-(k:ℤ)-1) := by rw [he]
  have hc := block_sub_dvd k hd
  rw [h, block_reflect] at hc
  simpa only [sub_mul] using hc

theorem matching_power_dvd_reflected_sum {m n i j k p : ℤ} {e : ℕ}
    (hx : p^e ∣ m+i) (hy : p^e ∣ n+j) (hij : i+j=k+1) :
    p^e ∣ m+n+k+1 := by
  have he : (m+i)+(n+j)=m+n+k+1 := by linarith
  rw [← he]
  exact dvd_add hx hy

end Erdos686

#print axioms Erdos686.block_succ_shift
#print axioms Erdos686.block_reflect
#print axioms Erdos686.antidiagonal_congruence
#print axioms Erdos686.matching_power_dvd_reflected_sum


/-! Part XXIX: exact grid quotient and simultaneous projection identities.
The general monic grid-ideal, interpolation and valuation arguments
are written proofs, not formalized in these algebraic constituents. -/
namespace Erdos686

theorem integral_grid_quotient_identity (x y u v : ℤ) :
    x*u+y*v=y*(4*u+v)+(x-4*y)*u := by ring

theorem integral_grid_quotient_at_solution {x y u v G : ℤ}
    (h : x=4*y) (hG : G=x*u+y*v) :
    G=y*(4*u+v) := by
  rw [hG,h]
  ring

theorem projection_tangent_combination {ci cj qp qm dp dm : ℤ}
    (hp : ci*cj*qp=(4*cj+ci)*dp)
    (hm : ci*cj*qm=(4*cj-ci)*dm) :
    ci*cj*(dm*qp+dp*qm)=8*cj*dp*dm := by
  linear_combination dm*hp+dp*hm

theorem projection_tangent_nonzero_pair {ci cj qp qm dp dm : ℤ}
    (hp : ci*cj*qp=(4*cj+ci)*dp)
    (hm : ci*cj*qm=(4*cj-ci)*dm)
    (hc : cj≠0) (hdp : dp≠0) (hdm : dm≠0) :
    ¬ (qp=0 ∧ qm=0) := by
  rintro ⟨hq1,hq2⟩
  have h := projection_tangent_combination hp hm
  rw [hq1,hq2] at h
  have hz : 0=8*cj*dp*dm := by simpa using h
  have hn : (8:ℤ)*cj*dp*dm ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) hc) hdp) hdm
  exact hn hz.symm

theorem diagonal_intersection_dvd {m n u v q : ℤ}
    (h1 : q ∣ m+n+u) (h2 : q ∣ m-n+v) :
    q ∣ 2*m+u+v ∧ q ∣ 2*n+u-v := by
  obtain ⟨a,ha⟩ := h1
  obtain ⟨b,hb⟩ := h2
  constructor
  · refine ⟨a+b,?_⟩
    linear_combination ha+hb
  · refine ⟨a-b,?_⟩
    linear_combination ha-hb

theorem shifted_row_integral_quotient {A B N M t : ℤ}
    (h : A*B=4*N) (hM : M=N+A*t) :
    4*M=A*(B+4*t) := by
  linear_combination 4*hM-h

end Erdos686

#print axioms Erdos686.integral_grid_quotient_identity
#print axioms Erdos686.integral_grid_quotient_at_solution
#print axioms Erdos686.projection_tangent_combination
#print axioms Erdos686.projection_tangent_nonzero_pair
#print axioms Erdos686.diagonal_intersection_dvd
#print axioms Erdos686.shifted_row_integral_quotient


/-! Part XXX: elementary resonance and blow-up identities.
The uniform analytic contact and rank arguments are written proofs. -/
namespace Erdos686

theorem transverse_quadratic_identity (v w t a b : ℤ) :
    a*(v+t*w)+b*(v+t*w)^2-(a*v+b*v^2) =
      t*w*(a+2*b*v)+b*t^2*w^2 := by ring

theorem transverse_cubic_identity (v w t a b c : ℤ) :
    a*(v+t*w)+b*(v+t*w)^2+c*(v+t*w)^3-
      (a*v+b*v^2+c*v^3) =
      t*w*(a+2*b*v+3*c*v^2)+
        t^2*w^2*(b+3*c*v)+c*t^3*w^3 := by ring

theorem near_resonance_excludes_large_ratio {C R : ℝ}
    (hC : 99/100 ≤ C) (hC' : C ≤ 1)
    (hR : R < 1/10 ∨ 10 < R)
    (hκ : C=4*R ∨ C=R/4) : False := by
  rcases hR with hR | hR <;> rcases hκ with hκ | hκ <;> linarith

theorem near_resonance_excludes_equal_ratio {C : ℝ}
    (hC : 99/100 ≤ C) (hC' : C ≤ 1)
    (hκ : C=4 ∨ C=1/4) : False := by
  rcases hκ with hκ | hκ <;> linarith

end Erdos686

#print axioms Erdos686.transverse_quadratic_identity
#print axioms Erdos686.transverse_cubic_identity
#print axioms Erdos686.near_resonance_excludes_large_ratio
#print axioms Erdos686.near_resonance_excludes_equal_ratio


/-! Part XXXI: elementary degree budgets in the quantitative contact proof.
The analytic zero estimates and semialgebraic minimum theorem remain external. -/
namespace Erdos686

theorem quantitative_contact_cubic_budget (D : ℤ) (h : 1 ≤ D) :
    32*D^3+7*D < 40*D^3 := by
  have hh : 0 ≤ D*(D-1)*(D+1) :=
    mul_nonneg (mul_nonneg (by omega) (by omega)) (by omega)
  nlinarith

theorem quantitative_contact_margin (D J t a : ℤ)
    (hD : 0 ≤ D) (h : 4*(J+4*t) ≤ D)
    (ha : 2*a=(D+1)*(D+2)-2) :
    4*t*D ≤ a-D*J := by
  have hh : 0 ≤ D*(D-4*(J+4*t)) :=
    mul_nonneg hD (by omega)
  nlinarith

end Erdos686

#print axioms Erdos686.quantitative_contact_cubic_budget
#print axioms Erdos686.quantitative_contact_margin


/-! Part XXXII: elementary modular-scaling and contact-quotient constituents.
The finite field jet theorem, Bezout argument and fiber bound are written proofs. -/
namespace Erdos686

theorem modular_short_factor_scale (p d U : ℤ) :
    p*d+p*U=p*(U+d) := by ring

theorem modular_partial_factorial_gap_two (a r : ℤ) :
    a*(a+1)-(a-r)*(a-r+1)=r*(2*a-r+1) := by ring

theorem uniform_contact_quotient_value {x y P R Q : ℤ} (r : ℕ)
    (h : x=4*y) (hP : P=(x-4*y)*R+y^r*Q) :
    P=y^r*Q := by
  rw [hP,h,sub_self,zero_mul,zero_add]

theorem row_contact_quotient_value {x y P R Q S T : ℤ}
    (h : x=4*y) (hP : P=S*Q+y*T) (hx : x=S*R) :
    4*P=S*(4*Q+R*T) := by
  calc
    4*P=S*(4*Q)+(4*y)*T := by rw [hP]; ring
    _=S*(4*Q)+x*T := by rw [h]
    _=S*(4*Q+R*T) := by rw [hx]; ring

end Erdos686

#print axioms Erdos686.modular_short_factor_scale
#print axioms Erdos686.modular_partial_factorial_gap_two
#print axioms Erdos686.uniform_contact_quotient_value
#print axioms Erdos686.row_contact_quotient_value


/-! Part XXXIII: algebraic transverse and degree-budget constituents.
The critical-value, prime selection and all-grid theorem are written proofs. -/
namespace Erdos686

theorem modular_transverse_product_linear (s sp v w p a b : ℤ) :
    (s+p*sp*w)*(1+p*a*(v+p*w))-s*(1+p*b*v) =
      p*(sp*w+s*(a-b)*v)+p^2*(s*a*w+sp*w*a*(v+p*w)) := by ring

theorem modular_resonant_bad_integer {a b : ℤ} (h : (4*a)^2≠b^2) :
    16*a^2-b^2≠0 := by
  intro hz
  apply h
  nlinarith

theorem half_interpolation_first_budget (t : ℤ) (h : 0 ≤ t) :
    let D := 16*t
    let a := 64*t^2
    4*t*D ≤ a ∧ 4*a ≤ (D+1)*(D+2) := by
  dsimp
  constructor <;> nlinarith

theorem transverse_graph_degree_budget (D b i j : ℤ)
    (hD : 0 ≤ D) (hb : 1 ≤ b) (hi : 0 ≤ i) (hj : 0 ≤ j)
    (hij : i+j ≤ D) :
    i*(b+1)+j+(D-i)*(b-1) ≤ D*(b+1) := by
  nlinarith

end Erdos686

#print axioms Erdos686.modular_transverse_product_linear
#print axioms Erdos686.modular_resonant_bad_integer
#print axioms Erdos686.half_interpolation_first_budget
#print axioms Erdos686.transverse_graph_degree_budget


/-! Part XXXIV: finite arithmetic for the local lifts of the quotient.
The isogeny Selmer comparison is a written cohomological argument. -/
namespace Erdos686

theorem prym_infinity_lift_signs :
    (2 : ℤ)*1^2-5 = -3 ∧ (2 : ℤ)*2^2-5 = 3 := by decide

theorem prym_dyadic_norm_lift_one :
    ((236197 : ℤ)-1181385+971028) % 8 = 0 ∧
    ((2 : ℤ)*236197-1181385) % 2 = 1 := by decide

theorem prym_dyadic_norm_lift_two :
    ((59041 : ℤ)-294435+223074) % 8 = 0 ∧
    ((2 : ℤ)*59041-294435) % 2 = 1 := by decide

end Erdos686

#print axioms Erdos686.prym_infinity_lift_signs
#print axioms Erdos686.prym_dyadic_norm_lift_one
#print axioms Erdos686.prym_dyadic_norm_lift_two


/-! Part XXXV: degree-weighted factor removal. The analytic and arithmetic
bounds in the manuscript are not formalized here. -/
namespace Erdos686
theorem degree_weighted_contact_loss {e d D J K : ℤ}
    (he : 0 ≤ e) (hd : 0 ≤ d) (hJ : 0 ≤ J)
    (hed : e*d ≤ D) (hK : K ≤ d*J) :
    e*K ≤ D*J := by
  calc
    e*K ≤ e*(d*J) := mul_le_mul_of_nonneg_left hK he
    _ = (e*d)*J := by ring
    _ ≤ D*J := mul_le_mul_of_nonneg_right hed hJ

theorem runge_outer_cut_ratio_budget (k : ℤ) (hk : 10 ≤ k) :
    24 ≤ (k-3)*(k-2) := by
  have h : 0 ≤ (k-10)*(k+5) :=
    mul_nonneg (by omega) (by omega)
  nlinarith
end Erdos686

#print axioms Erdos686.degree_weighted_contact_loss
#print axioms Erdos686.runge_outer_cut_ratio_budget

/-! Part LIV. Arithmetic of the quartic window and the last spacing
step. The analytic expansions, lattice construction, determinant estimate,
interpolation and the concrete interval certificates are separate. -/
namespace Erdos686.Quartic

theorem rank_budget_small (m : ℝ) (hm : 10 ≤ m) :
    14 + 125 + 77*m < 8*(12*m-6) := by linarith

theorem rank_budget_large (m : ℝ) (hm : 12 ≤ m) :
    14 + 125 + 79*m < 8*(12*m-8) := by linarith

theorem cleared_window (x y h : ℝ) (hh : 0 < h)
    (hy : |y| ≤ h / 64) (he : |h*x-y| ≤ (17/6)*h / 64) :
    |x| ≤ 23 / 384 := by
  have hu : |h*x| ≤ |h*x-y| + |y| := by
    simpa using abs_add_le (h*x-y) y
  rw [abs_mul, abs_of_pos hh] at hu
  apply le_of_mul_le_mul_left _ hh
  linarith

theorem eight_terms (u t : ℝ) (hu : |u| ≤ 8 * (23 / 384 : ℝ))
    (ht : |t| ≤ 1 / 100) : |u + t| < 49 / 100 := by
  have h := abs_add_le u t
  linarith

theorem unique_constant (a b : ℤ) (x : ℝ)
    (ha : |(a : ℝ)-x| < 1/2) (hb : |(b : ℝ)-x| < 1/2) : a = b := by
  have h₁ : (a : ℝ) < (b : ℝ)+1 := by
    linarith [(abs_lt.mp ha).2, (abs_lt.mp hb).1]
  have h₂ : (b : ℝ) < (a : ℝ)+1 := by
    linarith [(abs_lt.mp hb).2, (abs_lt.mp ha).1]
  have p : a < b+1 := by exact_mod_cast h₁
  have q : b < a+1 := by exact_mod_cast h₂
  omega

theorem certificate (B V E : ℝ) (a : ℤ)
    (h : |(a : ℝ)-B| ≤ E) (gap : E + |B-V| < |(a : ℝ)-V|) : False := by
  have ht : |(a : ℝ)-V| ≤ |(a : ℝ)-B| + |B-V| := by
    simpa using abs_add_le ((a : ℝ)-B) (B-V)
  linarith

theorem tail_scale (m : ℝ) (hm : 1024 ≤ m) :
    100 * 3 * 2^17 < 64 * (m^2-2) := by
  nlinarith [sq_nonneg (m-1024)]

theorem parameter_gap (a b k : ℝ) :
    k^2*b^2 - k^2*a^2 = k^2*(b-a)*(b+a) := by ring

theorem six_impossible (N b y₄ y₆ : ℝ) (hn : 0 < N) (hb : 0 < b)
    (hk : (b^2)^2 ≤ N^7) (hu : y₆^2 ≤ N^3)
    (h₄ : N^3 < b*y₄) (h₆ : N^2*y₄ < b*y₆) : False := by
  have h : N^5 < b^2*y₆ := by
    calc
      N^5 = N^2*N^3 := by ring
      _ < N^2*(b*y₄) := mul_lt_mul_of_pos_left h₄ (by positivity)
      _ = b*(N^2*y₄) := by ring
      _ < b*(b*y₆) := mul_lt_mul_of_pos_left h₆ hb
      _ = b^2*y₆ := by ring
  have hs := mul_lt_mul_of_pos_left h (show 0 < N^5 by positivity)
  have ht := mul_lt_mul_of_pos_right h (show 0 < b^2*y₆ from
    lt_trans (by positivity) h)
  have hl : (N^5)^2 < (b^2*y₆)^2 := by nlinarith only [hs, ht]
  have he : (b^2*y₆)^2 = (b^2)^2*y₆^2 := by ring
  rw [he] at hl
  have hbnd : (b^2)^2 ≤ N^7 := by
    exact hk
  have hf := mul_le_mul hbnd hu (sq_nonneg _) (by positivity)
  have heq : (N^5)^2 = N^7*N^3 := by ring
  rw [heq] at hl
  exact (not_lt_of_ge hf) hl

end Erdos686.Quartic
#print axioms Erdos686.Quartic.rank_budget_small
#print axioms Erdos686.Quartic.rank_budget_large
#print axioms Erdos686.Quartic.cleared_window
#print axioms Erdos686.Quartic.eight_terms
#print axioms Erdos686.Quartic.unique_constant
#print axioms Erdos686.Quartic.certificate
#print axioms Erdos686.Quartic.tail_scale
#print axioms Erdos686.Quartic.parameter_gap
#print axioms Erdos686.Quartic.six_impossible
