import Schett.BarrierCriterion
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.Deriv.Pow

/-!
The complete first-zero implication for polynomial sources. All source-side
hypotheses are visible here. In particular, this theorem does not assert that
the actual Schett kernel already satisfies the LP inequalities or source order.
-/

namespace Schett

open Polynomial BarrierAlgebra

/-- ODEs, the two source inequalities, source order at null states, and initial
positivity imply strict positivity of the Turan expression on the positive axis.
Normalization and the first-zero argument are proved, not supplied as premises. -/
theorem positive_turan_of_source_hypotheses (a b c : Polynomial ℝ)
    (M L e h n : ℝ)
    (hM : 0 < M) (hL : 0 ≤ L) (he : 0 ≤ e) (hh : 2 ≤ h) (hn : 0 ≤ n)
    (hthreshold : M ≤ 2*h) (hparam : M = L+e) (hindex : h = n+e)
    (ha : ∀ x > 0, x*a.derivative.eval x = M*b.eval x-(h+1)*a.eval x)
    (hb : ∀ x > 0, x*(1+x^2)*b.derivative.eval x =
      -(h+1)*a.eval x+(M+(L-1)*x^2)*b.eval x+(L-1)*x*c.eval x)
    (hc : ∀ x > 0, (1+x^2)*c.derivative.eval x =
      -(h+1)*a.eval x+(e+1)*b.eval x+(L-1)*x*c.eval x)
    (hS : ∀ x > 0, 0 ≤ S M L e h x (a.eval x) (b.eval x) (c.eval x) (a.derivative.eval x))
    (hQ : ∀ x > 0, 0 ≤ BarrierAlgebra.Q M L e h x
      (a.eval x) (b.eval x) (c.eval x) (a.derivative.eval x))
    (hsource : ∀ x > 0, a.eval x*b.eval x+(c.eval x)^2 = 0 →
      0 < b.eval x*c.eval x)
    (hinit : ∃ ε > 0, ∀ x, 0 < x → x < ε →
      0 < a.eval x*b.eval x+(c.eval x)^2) :
    ∀ x > 0, 0 < a.eval x*b.eval x+(c.eval x)^2 := by
  apply positive_on_Ioi_of_initial_positive
    ((a.differentiable.continuous.mul b.differentiable.continuous).add
      (c.differentiable.continuous.pow 2)) hinit
  intro x hx hzero
  refine ⟨a.derivative.eval x*b.eval x+a.eval x*b.derivative.eval x+
    2*c.eval x*c.derivative.eval x, ?_, ?_⟩
  · simpa using ((a.hasDerivAt x).mul (b.hasDerivAt x)).add ((c.hasDerivAt x).pow 2)
  · exact actual_derivative_pos M L e h n x (a.eval x) (b.eval x) (c.eval x)
      (a.derivative.eval x) (b.derivative.eval x) (c.derivative.eval x)
      hM hL he hh hn hthreshold hparam hindex hx hzero (hsource x hx hzero)
      (ha x hx) (hb x hx) (hc x hx) (hS x hx) (hQ x hx)

end Schett
