import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination

namespace Erdos686.Isolation

theorem tangent (p q u v w : ℤ) :
    q^2*u-2*p*q*v+p^2*w = q*(q*u-p*v)-p*(q*v-p*w) := by ring

theorem tangent_error (p q u v w l : ℝ) :
    q^2*u-2*p*q*v+p^2*w =
    q^2*(u-l^2*w)-2*p*q*(v-l*w)+(q*l-p)^2*w := by ring

theorem disc (p q u v w : ℤ) (h : q^2*u-2*p*q*v+p^2*w=0) :
    q^2*(v^2-u*w)=(q*v-p*w)^2 := by
  linear_combination -w*h

theorem below_vertex (a d e : ℝ) (he : -1 < e)
    (hd : 0 < d) (ha : a = d+e) (h : a ≤ -1 ∨ 1 ≤ a) :
    1 ≤ a := by
  rcases h with h | h
  · linarith
  · exact h

theorem smaller_root (p q v w a : ℝ) (hq : 0 < q)
    (ha : 0 < a) (h : q*v-p*w=q*a) :
    p*w=q*(v-a) ∧ p*w<q*(v+a) := by
  constructor
  · linarith
  · linarith [mul_pos hq ha]

theorem quintic (p q g : ℤ) :
    (g*p)^5-5*(g*p)^3+4*(g*p)-4*((g*q)^5-5*(g*q)^3+4*(g*q)) =
    -g*((4*q^5-p^5)*(g^2)^2-5*(4*q^3-p^3)*g^2+4*(4*q-p)) := by ring

theorem split (A B C z t : ℝ)
    (h : A*z^2-B*z+C=0) (h' : A*t^2-B*t+C=0) :
    (z-t)*(A*z*t-C)=0 := by
  linear_combination t*h-z*h'

theorem dirichlet_det (a b p q l : ℝ) :
    b*p-a*q = q*(b*l-a)-b*(q*l-p) := by ring

theorem small_int (m : ℤ) (h : |m| < 1) : m = 0 := by
  have hm := abs_lt.mp h
  omega

#print axioms dirichlet_det
#print axioms small_int
#print axioms tangent
#print axioms tangent_error
#print axioms disc
#print axioms below_vertex
#print axioms smaller_root
#print axioms quintic
#print axioms split
end Erdos686.Isolation
