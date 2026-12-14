import Erdos686
import Contact69Data

/-! Concrete certificates for Part XI. The large finite computations use
native_decide (Lean's trusted native evaluator); the transport theorems
are separately kernel checked with the computation results as hypotheses. -/

set_option autoImplicit false
set_option maxHeartbeats 1000000

namespace Erdos686

def polyExpr (cs : List ℤ) (X : ContactExpr) : ContactExpr :=
  match cs with
  | [] => .constant 0
  | c::ds => .add (.constant c) (.mul X (polyExpr ds X))

theorem poly_expr_eval (cs : List ℤ) (X : ContactExpr) (u v : ℤ) :
    contactEval (polyExpr cs X) u v = jetEval cs (contactEval X u v) := by
  induction cs with
  | nil => rfl
  | cons c cs ih => simp [polyExpr,contactEval,jetEval,ih]

def biEval : List (List ℤ) → ℤ → ℤ → ℤ
  | [], _, _ => 0
  | cs::ds, u, v => jetEval cs v+u*biEval ds u v

def biExpr (rows : List (List ℤ)) (X Y : ContactExpr) : ContactExpr :=
  match rows with
  | [] => .constant 0
  | cs::ds => .add (polyExpr cs Y) (.mul X (biExpr ds X Y))

theorem bi_expr_eval (rows : List (List ℤ)) (X Y : ContactExpr) (u v : ℤ) :
    contactEval (biExpr rows X Y) u v =
      biEval rows (contactEval X u v) (contactEval Y u v) := by
  induction rows with
  | nil => rfl
  | cons cs ds ih => simp [biExpr,contactEval,biEval,poly_expr_eval,ih]

def equationExpr (cs ds : List ℤ) : ContactExpr :=
  .add (.add .u (.mul (.pow .u 2) (polyExpr cs .u)))
    (.mul (.constant (-1)) (polyExpr ds .v))

theorem equation_expr_eval (cs ds : List ℤ) (u v : ℤ) :
    contactEval (equationExpr cs ds) u v =
      u+u^2*jetEval cs u-jetEval ds v := by
  simp only [equationExpr,contactEval,poly_expr_eval]
  ring

def scaledBExpr (A : ℤ) (rows : List (List ℤ)) : ContactExpr :=
  biExpr rows (.mul (.constant A) .u) (.mul (.constant (A^2)) .v)

theorem scaled_b_expr_eval (A : ℤ) (rows : List (List ℤ)) (u v : ℤ) :
    contactEval (scaledBExpr A rows) u v = biEval rows (A*u) (A^2*v) := by
  rw [scaledBExpr,bi_expr_eval]
  rfl

/-- Coefficient soundness specialized to the complete scaled equation. -/
theorem checked_scaled_contact (a : ℕ) (A : ℤ)
    (cs ds U : List ℤ) (rows : List (List ℤ))
    (hzero : ∃ us, U=0::us)
    (hF : contactJet a U (equationExpr cs ds) = List.replicate a 0)
    (hB : contactJet a U (scaledBExpr A rows) = List.replicate a 0)
    {r x v : ℤ} (hx : r ∣ x) (hv : r ∣ v)
    (hroot : x+x^2*jetEval cs x ≡ jetEval ds v [ZMOD r^a]) :
    r^a ∣ biEval rows (A*x) (A^2*v) := by
  have hf := contact_jet_zero_dvd a U (equationExpr cs ds) hv hF
  rw [equation_expr_eval] at hf
  have hjet : jetEval U v+(jetEval U v)^2*jetEval cs (jetEval U v)
      ≡ jetEval ds v [ZMOD r^a] :=
    (Int.modEq_iff_dvd.mpr hf).symm
  have hb := contact_certificate_transport a cs U (scaledBExpr A rows)
    hx hv hzero hroot hjet hB
  rwa [scaled_b_expr_eval] at hb

/-- A modular inverse cancels multiplication, for any integer modulus. -/
theorem mod_cancel_inverse {M C s x y : ℤ}
    (hs : C*s ≡ 1 [ZMOD M]) (h : C*x ≡ C*y [ZMOD M]) :
    x ≡ y [ZMOD M] := by
  have h1 : (C*s)*x ≡ x [ZMOD M] := by simpa using hs.mul_right x
  have h2 : (C*s)*y ≡ y [ZMOD M] := by simpa using hs.mul_right y
  have h3 : (C*s)*x ≡ (C*s)*y [ZMOD M] := by
    simpa only [mul_assoc,mul_left_comm,mul_comm] using h.mul_left s
  exact h1.symm.trans (h3.trans h2)

def leftCoeffs (A c2 c3 c4 c5 : ℤ) : List ℤ :=
  [c2,c3*A,c4*A^2,c5*A^3]

def rightCoeffs (A : ℤ) : List ℤ := [0,16,0,-20*A^4,0,4*A^8]

def originalEq (A c2 c3 c4 c5 u v : ℤ) : ℤ :=
  A*u+c2*u^2+c3*u^3+c4*u^4+c5*u^5-4*centeredFive v

def scaledEq (A c2 c3 c4 c5 x v : ℤ) : ℤ :=
  x+x^2*jetEval (leftCoeffs A c2 c3 c4 c5) x-jetEval (rightCoeffs A) v

def homogeneousEq (A c2 c3 c4 c5 C x v : ℤ) : ℤ :=
  C^4*x+c2*C^3*x^2+c3*A*C^2*x^3+c4*A^2*C*x^4+c5*A^3*x^5
    - (16*C^4*v-20*A^4*C^2*v^3+4*A^8*v^5)

theorem homogeneous_scale (A c2 c3 c4 c5 C x v : ℤ) :
    homogeneousEq A c2 c3 c4 c5 C (C*x) (C*v)
      = C^5*scaledEq A c2 c3 c4 c5 x v := by
  simp only [homogeneousEq,scaledEq,leftCoeffs,rightCoeffs,jetEval]
  ring

theorem homogeneous_all_scale (A c2 c3 c4 c5 C x v h : ℤ) :
    homogeneousEq A c2 c3 c4 c5 (h*C) (h*x) (h*v)
      = h^5*homogeneousEq A c2 c3 c4 c5 C x v := by
  unfold homogeneousEq
  ring

theorem homogeneous_original (A c2 c3 c4 c5 u v : ℤ) :
    homogeneousEq A c2 c3 c4 c5 (A^2) (A*u) v
      = A^8*originalEq A c2 c3 c4 c5 u v := by
  unfold homogeneousEq originalEq centeredFive
  ring

theorem homogeneous_congr (A c2 c3 c4 c5 C : ℤ) {M x X v V : ℤ}
    (hx : x ≡ X [ZMOD M]) (hv : v ≡ V [ZMOD M]) :
    homogeneousEq A c2 c3 c4 c5 C x v ≡
      homogeneousEq A c2 c3 c4 c5 C X V [ZMOD M] := by
  unfold homogeneousEq
  convert (((((hx.mul_left (C^4)).add
    ((hx.pow 2).mul_left (c2*C^3))).add
    ((hx.pow 3).mul_left (c3*A*C^2))).add
    ((hx.pow 4).mul_left (c4*A^2*C))).add
    ((hx.pow 5).mul_left (c5*A^3))).sub
    ((((hv.mul_left (16*C^4))).sub
      ((hv.pow 3).mul_left (20*A^4*C^2))).add
      ((hv.pow 5).mul_left (4*A^8))) using 1 <;> ring

theorem mod_one_of_bezout {M C s t : ℤ} (h : s*C+t*M=1) :
    C*s ≡ 1 [ZMOD M] := by
  apply Int.modEq_iff_dvd.mpr
  exact ⟨t,by linear_combination -h⟩

/-- Denominator clearing without p-adic valuations. Divide g and A^2 by
their gcd h, then invert C=A^2/h modulo (g/h)^a. This handles small primes
and recovers exactly the multiplier A^(2*a) in the manuscript. -/
theorem full_contact_denominator_clear (a : ℕ) (A c2 c3 c4 c5 : ℤ)
    (rows : List (List ℤ))
    (htransport : ∀ (r x v : ℤ), r ∣ x → r ∣ v →
      (x+x^2*jetEval (leftCoeffs A c2 c3 c4 c5) x
        ≡ jetEval (rightCoeffs A) v [ZMOD r^a]) →
      r^a ∣ biEval rows (A*x) (A^2*v))
    {g u v : ℤ} (hg : 0 < g) (hA : A ≠ 0)
    (hgu : g ∣ u) (hgv : g ∣ v)
    (heq : originalEq A c2 c3 c4 c5 u v = 0) :
    g^a ∣ A^(2*a)*biEval rows u v := by
  let h : ℤ := Int.gcd (A^2) g
  let C : ℤ := (A^2)/h
  let r : ℤ := g/h
  have hposN : 0 < Int.gcd (A^2) g := Int.gcd_pos_of_ne_zero_right _ hg.ne'
  have hpos : 0 < h := by
    dsimp [h]
    exact_mod_cast hposN
  have hne : h ≠ 0 := ne_of_gt hpos
  have hhA : h ∣ A^2 := Int.gcd_dvd_left
  have hhg : h ∣ g := Int.gcd_dvd_right
  have hC : h*C=A^2 := by
    dsimp [C]
    rw [mul_comm]
    exact Int.ediv_mul_cancel hhA
  have hgr : h*r=g := by
    dsimp [r]
    rw [mul_comm]
    exact Int.ediv_mul_cancel hhg
  have hcopg : Int.gcd C r=1 := Int.gcd_div_gcd_div_gcd hposN
  have hbez := Int.gcd_eq_gcd_ab C r
  rw [hcopg] at hbez
  have hcop : IsCoprime C r := by
    refine ⟨Int.gcdA C r,Int.gcdB C r,?_⟩
    push_cast at hbez
    linear_combination -hbez
  obtain ⟨s,t,hst⟩ := hcop.pow_right (n := a)
  have hs : C*s ≡ 1 [ZMOD r^a] := mod_one_of_bezout hst
  obtain ⟨u0,hu0⟩ := hgu
  obtain ⟨v0,hv0⟩ := hgv
  let X : ℤ := A*r*u0
  let V : ℤ := r*v0
  have hX : h*X=A*u := by dsimp [X]; rw [hu0,←hgr]; ring
  have hV : h*V=v := by dsimp [V]; rw [hv0,←hgr]; ring
  have hH : homogeneousEq A c2 c3 c4 c5 C X V=0 := by
    have hh := homogeneous_all_scale A c2 c3 c4 c5 C X V h
    rw [hC,hX,hV,homogeneous_original,heq,mul_zero] at hh
    exact (mul_eq_zero.mp hh.symm).resolve_left (pow_ne_zero _ hne)
  let x : ℤ := s*X
  let w : ℤ := s*V
  have hdx : r ∣ x := ⟨s*A*u0,by dsimp [x,X]; ring⟩
  have hdw : r ∣ w := ⟨s*v0,by dsimp [w,V]; ring⟩
  have hcx : C*x ≡ X [ZMOD r^a] := by
    simpa [x,mul_assoc] using hs.mul_right X
  have hcw : C*w ≡ V [ZMOD r^a] := by
    simpa [w,mul_assoc] using hs.mul_right V
  have hF := homogeneous_congr A c2 c3 c4 c5 C hcx hcw
  rw [homogeneous_scale,hH] at hF
  have hpow : C^5*s^5 ≡ 1 [ZMOD r^a] := by simpa [mul_pow] using hs.pow 5
  have hF' : scaledEq A c2 c3 c4 c5 x w ≡ 0 [ZMOD r^a] := by
    exact mod_cancel_inverse hpow (by simpa only [mul_zero] using hF)
  have hroot : x+x^2*jetEval (leftCoeffs A c2 c3 c4 c5) x
      ≡ jetEval (rightCoeffs A) w [ZMOD r^a] :=
    (Int.modEq_iff_dvd.mpr (Int.modEq_zero_iff_dvd.mp hF')).symm
  have hB := htransport r x w hdx hdw hroot
  have hrel1 : A*X=C*u := by
    have hh : h*(A*X-C*u)=0 := by
      calc
        _ = A*(h*X)-(h*C)*u := by ring
        _ = _ := by rw [hX,hC]; ring
    have h0 := (mul_eq_zero.mp hh).resolve_left hne
    linarith
  have hrel2 : A^2*V=C*v := by
    have hh : h*(A^2*V-C*v)=0 := by
      calc
        _ = A^2*(h*V)-(h*C)*v := by ring
        _ = _ := by rw [hV,hC]; ring
    have h0 := (mul_eq_zero.mp hh).resolve_left hne
    linarith
  have hu : A*x ≡ u [ZMOD r^a] := by
    apply mod_cancel_inverse hs
    have hh := hcx.mul_left A
    rw [hrel1] at hh
    simpa only [mul_assoc,mul_left_comm,mul_comm] using hh
  have hv : A^2*w ≡ v [ZMOD r^a] := by
    apply mod_cancel_inverse hs
    have hh := hcw.mul_left (A^2)
    rw [hrel2] at hh
    simpa only [mul_assoc,mul_left_comm,mul_comm] using hh
  have hc := contact_eval_congr (biExpr rows .u .v) hu hv
  simp only [bi_expr_eval,contactEval] at hc
  have hd : r^a ∣ biEval rows u v :=
    Int.modEq_zero_iff_dvd.mp (hc.symm.trans (Int.modEq_zero_iff_dvd.mpr hB))
  obtain ⟨q,hq⟩ := hd
  refine ⟨C^a*q,?_⟩
  calc
    A^(2*a)*biEval rows u v = (A^2)^a*biEval rows u v := by rw [pow_mul]
    _ = g^a*(C^a*q) := by rw [←hC,←hgr,hq,mul_pow,mul_pow]; ring

/-! The four finite coefficient identities use compiled evaluation. No
external assertion of their truth is introduced as an axiom. The axiom
audit records the native evaluator trust boundary. -/
set_option maxRecDepth 4096 in
theorem contact69_eq1 :
    contactJet 69 jet1 (equationExpr scaledLeft1 scaledRight1) = List.replicate 69 0 := by
  native_decide
set_option maxRecDepth 4096 in
theorem contact69_b1 :
    contactJet 69 jet1 (scaledBExpr 24 contactRows1) = List.replicate 69 0 := by
  native_decide
set_option maxRecDepth 4096 in
theorem contact69_eq2 :
    contactJet 69 jet2 (equationExpr scaledLeft2 scaledRight2) = List.replicate 69 0 := by
  native_decide
set_option maxRecDepth 4096 in
theorem contact69_b2 :
    contactJet 69 jet2 (scaledBExpr (-6) contactRows2) = List.replicate 69 0 := by
  native_decide

theorem contact69_scaled1 (r x v : ℤ) (hx : r ∣ x) (hv : r ∣ v)
    (h : x+x^2*jetEval scaledLeft1 x ≡ jetEval scaledRight1 v [ZMOD r^69]) :
    r^69 ∣ biEval contactRows1 (24*x) (24^2*v) :=
  checked_scaled_contact 69 24 scaledLeft1 scaledRight1 jet1 contactRows1
    (by exact ⟨jet1.tail, rfl⟩) contact69_eq1 contact69_b1 hx hv h

theorem contact69_scaled2 (r x v : ℤ) (hx : r ∣ x) (hv : r ∣ v)
    (h : x+x^2*jetEval scaledLeft2 x ≡ jetEval scaledRight2 v [ZMOD r^69]) :
    r^69 ∣ biEval contactRows2 ((-6)*x) ((-6)^2*v) :=
  checked_scaled_contact 69 (-6) scaledLeft2 scaledRight2 jet2 contactRows2
    (by exact ⟨jet2.tail, rfl⟩) contact69_eq2 contact69_b2 hx hv h


/-- The two shifted block polynomials occurring in the center column. -/
theorem original_eq1_shift (u v : ℤ) :
    originalEq 24 50 35 10 1 u v = centeredFive (u+2)-4*centeredFive v := by
  unfold originalEq centeredFive
  ring

theorem original_eq2_shift (u v : ℤ) :
    originalEq (-6) (-5) 5 5 1 u v = centeredFive (u+1)-4*centeredFive v := by
  unfold originalEq centeredFive
  ring

theorem centeredFive_odd (x : ℤ) : centeredFive (-x) = -centeredFive x := by
  unfold centeredFive
  ring

theorem contact69_full1 {g u v : ℤ} (hg : 0 < g)
    (hu : g ∣ u) (hv : g ∣ v)
    (he : centeredFive (u+2)=4*centeredFive v) :
    g^69 ∣ 24^138*biEval contactRows1 u v := by
  apply full_contact_denominator_clear 69 24 50 35 10 1 contactRows1
  · intro r x w hx hw hroot
    have hl : leftCoeffs 24 50 35 10 1 = scaledLeft1 := by decide
    have hr : rightCoeffs 24 = scaledRight1 := by decide
    rw [hl,hr] at hroot
    exact contact69_scaled1 r x w hx hw hroot
  · exact hg
  · decide
  · exact hu
  · exact hv
  · rw [original_eq1_shift,he,sub_self]

theorem contact69_full2 {g u v : ℤ} (hg : 0 < g)
    (hu : g ∣ u) (hv : g ∣ v)
    (he : centeredFive (u+1)=4*centeredFive v) :
    g^69 ∣ (-6)^138*biEval contactRows2 u v := by
  apply full_contact_denominator_clear 69 (-6) (-5) 5 5 1 contactRows2
  · intro r x w hx hw hroot
    have hl : leftCoeffs (-6) (-5) 5 5 1 = scaledLeft2 := by decide
    have hr : rightCoeffs (-6) = scaledRight2 := by decide
    rw [hl,hr] at hroot
    exact contact69_scaled2 r x w hx hw hroot
  · exact hg
  · decide
  · exact hu
  · exact hv
  · rw [original_eq2_shift,he,sub_self]

/-- Actual divisibility at each of the four noncentral positions in
the center column, for every positive common divisor including 2 and 3. -/
theorem ratio_four_contact13 {m n g : ℤ} (h : RatioFour 5 m n)
    (hg : 0 < g) (hu : g ∣ m+1) (hv : g ∣ n+3) :
    g^69 ∣ 24^138*biEval contactRows1 (m+1) (n+3) := by
  apply contact69_full1 hg hu hv
  have hm : m+1+2=m+3 := by ring
  rw [hm]
  exact ratio_four_centered h

theorem ratio_four_contact23 {m n g : ℤ} (h : RatioFour 5 m n)
    (hg : 0 < g) (hu : g ∣ m+2) (hv : g ∣ n+3) :
    g^69 ∣ (-6)^138*biEval contactRows2 (m+2) (n+3) := by
  apply contact69_full2 hg hu hv
  have hm : m+2+1=m+3 := by ring
  rw [hm]
  exact ratio_four_centered h

theorem ratio_four_contact53 {m n g : ℤ} (h : RatioFour 5 m n)
    (hg : 0 < g) (hu : g ∣ m+5) (hv : g ∣ n+3) :
    g^69 ∣ 24^138*biEval contactRows1 (-(m+5)) (-(n+3)) := by
  apply contact69_full1 hg (dvd_neg.mpr hu) (dvd_neg.mpr hv)
  have he : -(m+5)+2=-(m+3) := by ring
  rw [he,centeredFive_odd,centeredFive_odd,ratio_four_centered h]
  ring

theorem ratio_four_contact43 {m n g : ℤ} (h : RatioFour 5 m n)
    (hg : 0 < g) (hu : g ∣ m+4) (hv : g ∣ n+3) :
    g^69 ∣ (-6)^138*biEval contactRows2 (-(m+4)) (-(n+3)) := by
  apply contact69_full2 hg (dvd_neg.mpr hu) (dvd_neg.mpr hv)
  have he : -(m+4)+1=-(m+3) := by ring
  rw [he,centeredFive_odd,centeredFive_odd,ratio_four_centered h]
  ring


/-! Part XX: exact integer interval endpoints.
The point-to-box and termwise inequality proofs are separate mathematical inputs. -/
def boxQ : ℤ := 10^9
def boxH : ℤ := 10^10
def boxl : ℤ := 1319507910
def boxL : ℤ := boxl-1
def boxU : ℤ := boxl+2

def boxTerm (s t : ℕ) (c : ℤ) : ℤ × ℤ :=
  let hi := boxU^s*boxQ^(4-s)*boxH^(s+t)
  if s+t=15 then
    let lo := boxL^s*boxQ^(4-s)*boxH^15
    if 0 ≤ c then (c*lo,c*hi) else (c*hi,c*lo)
  else (-|c| * hi, |c| * hi)

def boxPairAdd (a b : ℤ × ℤ) : ℤ × ℤ :=
  (a.1+b.1,a.2+b.2)

def boxRow (s t : ℕ) : List ℤ → ℤ × ℤ
  | [] => (0,0)
  | c::cs => boxPairAdd (boxTerm s t c) (boxRow s (t+1) cs)

def boxRows (s : ℕ) : List (List ℤ) → ℤ × ℤ
  | [] => (0,0)
  | row::rows => boxPairAdd (boxRow s 0 row) (boxRows (s+1) rows)

theorem contact_box_root_checks :
    boxl^5 < 4*boxQ^5 ∧ 4*boxQ^5 < (boxl+1)^5 ∧
    20*boxQ^5 < (4*boxQ^5-boxl^5)*boxH^2 ∧ 2*boxQ ≤ boxH := by
  native_decide

theorem contact_box_sign1 : 0 < (boxRows 0 contactRows1).1 := by
  native_decide

theorem contact_box_sign2 : (boxRows 0 contactRows2).2 < 0 := by
  native_decide

end Erdos686

#print axioms Erdos686.checked_scaled_contact
#print axioms Erdos686.full_contact_denominator_clear
#print axioms Erdos686.contact69_eq1
#print axioms Erdos686.contact69_b1
#print axioms Erdos686.contact69_eq2
#print axioms Erdos686.contact69_b2
#print axioms Erdos686.contact69_scaled1
#print axioms Erdos686.contact69_scaled2

#print axioms Erdos686.contact69_full1
#print axioms Erdos686.contact69_full2
#print axioms Erdos686.ratio_four_contact13
#print axioms Erdos686.ratio_four_contact23
#print axioms Erdos686.ratio_four_contact43
#print axioms Erdos686.ratio_four_contact53

#print axioms Erdos686.contact_box_root_checks
#print axioms Erdos686.contact_box_sign1
#print axioms Erdos686.contact_box_sign2
