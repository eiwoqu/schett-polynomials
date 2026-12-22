import Mathlib.Algebra.Order.Ring.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity.Basic

/-!
Universal algebra for §§3–5 of GENERAL_DEGREE_BARRIER.md.
The scalar type may be any linearly ordered commutative ring, in particular ℝ.
No polynomial-source, Pick, angular, or analytic assertion is assumed here.
-/
namespace Schett.BarrierAlgebra

variable {K : Type*} [CommRing K] [LinearOrder K] [IsStrictOrderedRing K]

def U (M L x a b c : K) : K := M * (x*b-c) - L*x*a
def V (M e x a b c : K) : K := M * (b+x*c) - e*a
def S (M L e h x a b c d : K) : K :=
  h*a*V M e x a b c - U M L x a b c * (d+M*c)
def energy (M L h x a b c d : K) : K :=
  h^2*(1+x^2)*L*a^2 - h*(1+x^2)*U M L x a b c*d
    - 2*h*x*U M L x a b c*a + (U M L x a b c)^2
def Q (M L e h x a b c d : K) : K :=
  h*S M L e h x a b c d - energy M L h x a b c d
def crossCoefficient (L h : K) : K := 2*h^2 + L*(h-2)-h
def quantitative (M L h x a b c : K) : K :=
  M*h^2*(1+x^2)*a*b + M^2*(h-1)*(x*b-c)^2
    - M*x*crossCoefficient L h*a*(x*b-c)
    - (M*h^2+L*(h+L)*x^2)*a^2

/-- Exact identity (7), using only the first ODE and M=L+e. -/
theorem quantitative_identity (M L e h x a b c d : K)
    (he : M = L+e) (hode : x*d = M*b-(h+1)*a) :
    Q M L e h x a b c d = quantitative M L h x a b c := by
  have key := congrArg (fun z : K => h*x*U M L x a b c*z) hode
  dsimp [Q, S, energy, U, V, quantitative, crossCoefficient] at *
  rw [he] at key ⊢
  nlinarith only [key]

/-- First common-zero reduction; the ODE forces d=M*b/x algebraically. -/
theorem S_at_a_c_zero (M L e h x b d : K) (hode : x*d=M*b) :
    S M L e h x 0 b 0 d = -(M*b)^2 := by
  have key := congrArg (fun z : K => M*b*z) hode
  dsimp [S, V, U]
  nlinarith only [key]

/-- Second common-zero reduction, directly in the quantitative form. -/
theorem quantitative_at_b_c_zero (M L h x a : K) :
    quantitative M L h x a 0 0 = -(M*h^2+L*(h+L)*x^2)*a^2 := by
  dsimp [quantitative]
  ring

/-- S≥0 at a normalized null state forces its U to be strictly negative. -/
theorem normalized_U_neg (M L e h x r d : K)
    (hM : 0<M) (he : 0≤e) (hh : 2≤h) (hx : 0<x) (hr : 0<r)
    (hode : x*d=M+(h+1)*r^2)
    (hS : 0≤S M L e h x (-(r^2)) 1 r d) :
    U M L x (-(r^2)) 1 r < 0 := by
  have hr2 : 0<r^2 := sq_pos_of_pos hr
  have hV : 0<V M e x (-(r^2)) 1 r := by
    dsimp [V]
    have : 0<M*(1+x*r) := mul_pos hM (by nlinarith [mul_pos hx hr])
    have : 0≤e*r^2 := mul_nonneg he (le_of_lt hr2)
    nlinarith
  have hd : 0<d := by
    have : 0<(h+1)*r^2 := mul_pos (by linarith) hr2
    nlinarith
  have hdM : 0<d+M*r := by nlinarith [mul_pos hM hr]
  have hfirst : 0<h*r^2*V M e x (-(r^2)) 1 r :=
    mul_pos (mul_pos (by linarith) hr2) hV
  by_contra hn
  have hUn : 0≤U M L x (-(r^2)) 1 r := le_of_not_gt hn
  have hp := mul_nonneg hUn (le_of_lt hdM)
  dsimp [S] at hS
  nlinarith only [hS, hp, hfirst]

theorem normalized_x_lt_r (M L x r : K) (hM : 0<M) (hL : 0≤L)
    (hx : 0<x) (hr : 0<r) (hU : U M L x (-(r^2)) 1 r < 0) : x<r := by
  have hterm : 0≤L*x*r^2 := mul_nonneg (mul_nonneg hL (le_of_lt hx)) (sq_nonneg r)
  dsimp [U] at hU
  nlinarith

/-- Nonnegative Q gives the strict square bound; all discarded terms have
explicitly proved signs. No derivative positivity is a premise. -/
theorem normalized_square_bound (M L h x r : K)
    (hM : 0<M) (hL : 0≤L) (hh : 2≤h) (hx : 0<x) (hr : 0<r)
    (hxr : x<r) (hQ : 0≤quantitative M L h x (-(r^2)) 1 r) :
    h^2*r^2*(1+r^2) < M*(h-1)*(r-x)^2 := by
  have hh0 : 0<h := by linarith
  have hA : 0<crossCoefficient L h := by
    have hp : 0≤L*(h-2) := mul_nonneg hL (by linarith)
    dsimp [crossCoefficient]
    nlinarith
  have hcross : 0≤M*x*crossCoefficient L h*r^2*(r-x) := by positivity
  have hLterm : 0≤L*(h+L)*x^2*r^4 := by positivity
  have hstrict : 0<M*h^2*x^2*r^2 := by positivity
  have key : 0 < M * (M*(h-1)*(r-x)^2-h^2*r^2*(1+r^2)) := by
    dsimp [quantitative] at hQ
    nlinarith only [hQ, hcross, hLterm, hstrict]
  nlinarith only [key, hM]

/-- The threshold M≤2h turns the bound into a parameter-free inequality. -/
theorem normalized_half_square_bound (M h x r : K)
    (hM : 0<M) (hh : 2≤h) (hthreshold : M≤2*h)
    (hx : 0<x) (hr : 0<r) (hxr : x<r)
    (hbound : h^2*r^2*(1+r^2)<M*(h-1)*(r-x)^2) :
    r^2*(1+r^2)<2*(r-x)^2 := by
  have hsq : 0<(r-x)^2 := sq_pos_of_pos (by linarith)
  have hfac : 0≤(h-1)*(r-x)^2 := mul_nonneg (by linarith) (sq_nonneg _)
  have hmul := mul_le_mul_of_nonneg_right hthreshold hfac
  have hh0 : 0<h := by linarith
  have hinner : 0<h*(2*(h-1)*(r-x)^2-h*r^2*(1+r^2)) := by
    nlinarith only [hbound, hmul]
  have hi : 0<2*(h-1)*(r-x)^2-h*r^2*(1+r^2) := by
    nlinarith only [hinner, hh0]
  have key : 0<h*(2*(r-x)^2-r^2*(1+r^2)) := by
    nlinarith only [hi, hsq]
  nlinarith only [key, hh0]

/-- Square-root-free version of (9). -/
theorem normalized_boundary (x r : K) (hx : 0<x) (hr : 0<r) (hxr : x<r)
    (hbound : r^2*(1+r^2)<2*(r-x)^2) :
    r^2<1 ∧ 2*x<r*(1-r^2) := by
  have hx2 : x^2<x*r := by nlinarith [mul_pos hx (sub_pos.mpr hxr)]
  have hrx : 0<r*x := mul_pos hr hx
  have hR : 0<r^2 := sq_pos_of_pos hr
  have hk : 0<r^2*(1-r^2) := by nlinarith only [hbound, hx2, hrx]
  have hR1 : r^2<1 := by nlinarith only [hk, hR]
  have hstrong : 0<r*(r*(1-r^2)-2*x) := by
    nlinarith only [hbound, hx2]
  exact ⟨hR1, by nlinarith only [hstrong, hr]⟩

/-- The three brackets in (10), before dividing by the positive x(1+x²). -/
def firstBracket (x r : K) : K := (1+r^2)*x^2-r^3*x+1-r^2
def secondBracket (x r : K) : K := -r^4+2*r^3*x+r^2*x^2+r^2
def thirdBracket (x r : K) : K := -r^4+3*r^3*x+r^2+2*r*x
def nullDeltaDerivative (M n e x r : K) : K :=
  M*firstBracket x r+n*secondBracket x r+(e+1)*thirdBracket x r

/-- Exact null-state ODE reduction (10). Here da, db, dc are the
three derivatives evaluated at the single normalized state; b is not assumed
constant in a neighborhood. -/
theorem normalized_null_derivative_identity (M L e h n x r da db dc : K)
    (he : M=L+e) (hh : h=n+e)
    (ha : x*da=M+(h+1)*r^2)
    (hb : x*(1+x^2)*db=(h+1)*r^2+M+(L-1)*x^2+(L-1)*x*r)
    (hc : (1+x^2)*dc=(h+1)*r^2+(e+1)+(L-1)*x*r) :
    x*(1+x^2)*(2*r*dc+da-r^2*db)=nullDeltaDerivative M n e x r := by
  have ka := congrArg (fun z : K => (1+x^2)*z) ha
  have kb := congrArg (fun z : K => r^2*z) hb
  have kc := congrArg (fun z : K => 2*x*r*z) hc
  dsimp [nullDeltaDerivative, firstBracket, secondBracket, thirdBracket]
  simp only [he, hh] at ka kb kc ⊢
  nlinarith only [ka, kb, kc]

/-- The first bracket has the manuscript's strictly positive lower bound. -/
theorem firstBracket_lower_bound (x r : K) (hx : 0<x) (hr : 0<r)
    (hR : r^2<1) (ht : 2*x<r*(1-r^2)) :
    (1-r^2)*(2-r^4)<2*firstBracket x r := by
  have hr3 : 0<r^3 := by positivity
  have hp := mul_lt_mul_of_pos_left ht hr3
  have hxterm : 0<(1+r^2)*x^2 := by positivity
  dsimp [firstBracket]
  nlinarith only [hp, hxterm]

theorem normalized_brackets_pos (x r : K) (hx : 0<x) (hr : 0<r)
    (hR : r^2<1) (ht : 2*x<r*(1-r^2)) :
    0<firstBracket x r ∧ 0<secondBracket x r ∧ 0<thirdBracket x r := by
  have hR0 : 0<r^2 := sq_pos_of_pos hr
  have hR4 : r^4<1 := by nlinarith [sq_nonneg (1-r^2)]
  have hlower : 0<(1-r^2)*(2-r^4) := by
    apply mul_pos <;> nlinarith
  have hfirst := firstBracket_lower_bound x r hx hr hR ht
  have hbase : 0<r^2*(1-r^2) := mul_pos hR0 (by linarith)
  have h31 : 0<r^3*x := by positivity
  have h22 : 0≤r^2*x^2 := by positivity
  have h11 : 0<r*x := mul_pos hr hx
  dsimp [secondBracket, thirdBracket]
  exact ⟨by linarith, by nlinarith, by nlinarith⟩

/-- Positivity of (10) follows from natural sign hypotheses and (9). -/
theorem nullDeltaDerivative_pos (M n e x r : K)
    (hM : 0<M) (hn : 0≤n) (he : 0≤e) (hx : 0<x) (hr : 0<r)
    (hR : r^2<1) (ht : 2*x<r*(1-r^2)) :
    0<nullDeltaDerivative M n e x r := by
  obtain ⟨hb1, hb2, hb3⟩ := normalized_brackets_pos x r hx hr hR ht
  have hp1 := mul_pos hM hb1
  have hp2 := mul_nonneg hn (le_of_lt hb2)
  have hp3 := mul_pos (show 0<e+1 by linarith) hb3
  dsimp [nullDeltaDerivative]
  linarith

/-- Complete algebraic null-state barrier, with no derivative-sign premise. -/
theorem normalized_barrier (M L e h n x r d : K)
    (hM : 0<M) (hL : 0≤L) (he : 0≤e) (hh : 2≤h) (hn : 0≤n)
    (hthreshold : M≤2*h) (hx : 0<x) (hr : 0<r)
    (hode : x*d=M+(h+1)*r^2)
    (hS : 0≤S M L e h x (-(r^2)) 1 r d)
    (hQ : 0≤quantitative M L h x (-(r^2)) 1 r) :
    r^2<1 ∧ 2*x<r*(1-r^2) ∧ 0<nullDeltaDerivative M n e x r := by
  have hU := normalized_U_neg M L e h x r d hM he hh hx hr hode hS
  have hxr := normalized_x_lt_r M L x r hM hL hx hr hU
  have hsq := normalized_square_bound M L h x r hM hL hh hx hr hxr hQ
  have hhalf := normalized_half_square_bound M h x r hM hh hthreshold hx hr hxr hsq
  obtain ⟨hR, ht⟩ := normalized_boundary x r hx hr hxr hhalf
  exact ⟨hR, ht, nullDeltaDerivative_pos M n e x r hM hn he hx hr hR ht⟩

/-- User-facing algebraic barrier from the original S and Q definitions. -/
theorem normalized_barrier_from_S_Q (M L e h n x r d : K)
    (hM : 0<M) (hL : 0≤L) (he : 0≤e) (hh : 2≤h) (hn : 0≤n)
    (hthreshold : M≤2*h) (hparam : M=L+e) (hx : 0<x) (hr : 0<r)
    (hode : x*d=M+(h+1)*r^2)
    (hS : 0≤S M L e h x (-(r^2)) 1 r d)
    (hQ : 0≤Q M L e h x (-(r^2)) 1 r d) :
    r^2<1 ∧ 2*x<r*(1-r^2) ∧ 0<nullDeltaDerivative M n e x r := by
  have hode' : x*d=M*1-(h+1)*(-(r^2)) := by nlinarith only [hode]
  have hid := quantitative_identity M L e h x (-(r^2)) 1 r d hparam hode'
  rw [hid] at hQ
  exact normalized_barrier M L e h n x r d hM hL he hh hn hthreshold hx hr hode hS hQ

/-- The actual derivative of c²+ab is strictly positive at the normalized
state, as a consequence of S≥0, Q≥0, and the three pointwise ODEs. -/
theorem normalized_actual_derivative_pos (M L e h n x r da db dc : K)
    (hM : 0<M) (hL : 0≤L) (he : 0≤e) (hh : 2≤h) (hn : 0≤n)
    (hthreshold : M≤2*h) (hparam : M=L+e) (hindex : h=n+e)
    (hx : 0<x) (hr : 0<r)
    (ha : x*da=M+(h+1)*r^2)
    (hb : x*(1+x^2)*db=(h+1)*r^2+M+(L-1)*x^2+(L-1)*x*r)
    (hc : (1+x^2)*dc=(h+1)*r^2+(e+1)+(L-1)*x*r)
    (hS : 0≤S M L e h x (-(r^2)) 1 r da)
    (hQ : 0≤Q M L e h x (-(r^2)) 1 r da) :
    0<2*r*dc+da-r^2*db := by
  have hbarrier := normalized_barrier_from_S_Q M L e h n x r da
    hM hL he hh hn hthreshold hparam hx hr ha hS hQ
  have hid := normalized_null_derivative_identity M L e h n x r da db dc
    hparam hindex ha hb hc
  have hfactor : 0<x*(1+x^2) := by positivity
  have hp : 0<x*(1+x^2)*(2*r*dc+da-r^2*db) := by
    rw [hid]
    exact hbarrier.2.2
  nlinarith only [hp, hfactor]

end Schett.BarrierAlgebra
