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

/-- Numerical Part X implication. The contact-derived power bound is a hypothesis. -/
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem partX_large_gcd {N g : ℤ} (hN : (10:ℤ)^2000<N) (hg : 0≤g)
    (hpow : N < 2^29*10^1880*g^29) : 6000<g := by
  by_contra! h
  have hp : g^29 ≤ (6000:ℤ)^29 := by gcongr
  have hm := mul_le_mul_of_nonneg_left hp (show (0:ℤ)≤2^29*10^1880 by norm_num)
  have hsmall : (2:ℤ)^29 * 6000^29 < 10^120 := by norm_num
  have hc : (2:ℤ)^29*10^1880*6000^29 < 10^2000 := by
    calc
      _ = (2:ℤ)^29 * 6000^29 * 10^1880 := by ring
      _ < 10^120 * 10^1880 := mul_lt_mul_of_pos_right hsmall (by positivity)
      _ = 10^2000 := by rw [← pow_add]; norm_num
  exact (not_lt_of_ge ((hm.trans hc.le).trans hN.le)) hpow

/-- Numerical Part XI implication, conditional on the new central contact bound. -/
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem partXI_large_center_gcd {N g : ℤ} (hN : (10:ℤ)^2000<N) (hg : 0≤g)
    (hpow : N^9 < 2^69*10^5454*g^69) : (10:ℤ)^181<g := by
  by_contra! h
  have hp : g^69 ≤ ((10:ℤ)^181)^69 := by gcongr
  have hm := mul_le_mul_of_nonneg_left hp (show (0:ℤ)≤2^69*10^5454 by norm_num)
  have hsmall : (2:ℤ)^69 < 10^21 := by norm_num
  have hc : (2:ℤ)^69*10^5454*(10^181)^69 < (10^2000)^9 := by
    calc
      _ < (10:ℤ)^21 * 10^5454 * (10^181)^69 := by
        exact mul_lt_mul_of_pos_right
          (mul_lt_mul_of_pos_right hsmall (by positivity)) (by positivity)
      _ = (10:ℤ)^17964 := by rw [← pow_mul, ← pow_add, ← pow_add]; norm_num
      _ < (10:ℤ)^18000 := by gcongr <;> norm_num
      _ = (10^2000)^9 := by rw [← pow_mul]; norm_num
  have hn : (10^2000:ℤ)^9 ≤ N^9 := by gcongr
  exact (not_lt_of_ge ((hm.trans hc.le).trans hn)) hpow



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
  have hbpos : 0 < b := pos_of_mul_pos_left hprod hbase.le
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
  linarith

/-- Exact square divisor of the primitive linear form (without prime claims). -/
theorem center_primitive_square_dvd {g p q : ℤ} (hg : g ≠ 0)
    (h : centeredFive (g*p) = 4*centeredFive (g*q)) :
    g^2 ∣ 4*(4*q-p) := by
  refine ⟨5*(4*q^3-p^3)-g^2*(4*q^5-p^5), ?_⟩
  linear_combination -center_primitive_identity hg h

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
#print axioms Erdos686.partX_large_gcd
#print axioms Erdos686.partXI_large_center_gcd

#print axioms Erdos686.center_determinant_dvd
#print axioms Erdos686.center_gap_integer
#print axioms Erdos686.center_primitive_identity
#print axioms Erdos686.center_primitive_square_dvd
