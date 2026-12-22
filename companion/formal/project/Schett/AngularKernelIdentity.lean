import Schett.AngularWronskian
import Schett.KernelIndexRecurrence

/-! Exact angular substitution of the original finite coefficient kernel.
The coefficient kernel and the differential source were independently defined. -/
namespace Schett.AngularKernelIdentity

open Polynomial Schett.AngularSource Schett.AngularWronskian
open Schett.KernelEuler Schett.KernelIndexRecurrence Schett.FiniteDifferentialTransfer

noncomputable def angularPolynomial (L : Nat) (g : ℂ[X]) (z : ℂ) : ℂ :=
  (Complex.sin z)^L * g.eval (-Complex.I*Complex.cos z/Complex.sin z)

 theorem angularPolynomial_hasDerivAt (L : Nat) (g : ℂ[X]) (z : ℂ)
    (hs : Complex.sin z≠0) :
    HasDerivAt (angularPolynomial L g)
      (Complex.I * angularPolynomial L (vectorField L g) z) z := by
  have htrig := Complex.sin_sq_add_cos_sq z
  have hw : HasDerivAt (fun w : ℂ => -Complex.I*Complex.cos w/Complex.sin w)
      (Complex.I/(Complex.sin z)^2) z := by
    convert ((Complex.hasDerivAt_cos z).const_mul (-Complex.I)).div
      (Complex.hasDerivAt_sin z) hs using 1
    field_simp
    linear_combination -htrig
  have hd := ((Complex.hasDerivAt_sin z).pow L).mul ((g.hasDerivAt _).comp z hw)
  convert hd using 1
  · funext w
    rfl
  · unfold angularPolynomial vectorField
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_sub,
      Polynomial.eval_one, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C]
    have hpow : (L : ℂ)*(Complex.sin z)^(L-1) =
        (L : ℂ)*(Complex.sin z)^L/Complex.sin z := by
      cases L with
      | zero => simp
      | succ L => simp only [Nat.succ_sub_one, pow_succ]; field_simp
    rw [hpow]
    simp only [Function.comp_apply, Pi.pow_apply, neg_mul, neg_div]
    field_simp
    have hi3 : Complex.I^3 = -Complex.I := by rw [pow_succ, Complex.I_sq]; ring
    linear_combination (Complex.I*g.derivative.eval
      (-(Complex.I*Complex.cos z/Complex.sin z)))*htrig -
      (Complex.cos z^2*g.derivative.eval
        (-(Complex.I*Complex.cos z/Complex.sin z)))*hi3 -
      ((Complex.sin z)*Complex.cos z*(L : ℂ)*g.eval
        (-(Complex.I*Complex.cos z/Complex.sin z)))*Complex.I_sq

 theorem angularPolynomial_add (L : Nat) (f g : ℂ[X]) (z : ℂ) :
    angularPolynomial L (f+g) z=angularPolynomial L f z+angularPolynomial L g z := by
  simp only [angularPolynomial, Polynomial.eval_add, mul_add]

 theorem angularPolynomial_C_mul (L : Nat) (v : ℂ) (g : ℂ[X]) (z : ℂ) :
    angularPolynomial L (Polynomial.C v*g) z=v*angularPolynomial L g z := by
  simp only [angularPolynomial, Polynomial.eval_mul, Polynomial.eval_C]
  ring

 theorem angularPolynomial_X_pow (L : Nat) (z : ℂ) (hs : Complex.sin z≠0) :
    angularPolynomial L (X^L) z=(-Complex.I)^L*(Complex.cos z)^L := by
  simp only [angularPolynomial, Polynomial.eval_pow, Polynomial.eval_X, div_pow, mul_pow]
  field_simp

/-- The exact angle transform of A is the independently defined F, with its
full complex phase. The local condition only excludes poles of cotangent. -/
theorem actual_angular_kernel_identity (p L n : Nat) (hbound : L≤2*p)
    (z : ℂ) (hs : Complex.sin z≠0) :
    angularPolynomial L (A p L n) z =
      (-Complex.I)^(n+L)*F (2*(p : ℝ)-(L : ℝ)) L n z := by
  have he : 0≤2*(p : ℝ)-(L : ℝ) := by
    have hb : (L : ℝ)≤2*(p : ℝ) := by exact_mod_cast hbound
    linarith
  generalize heq : 2*(p : ℝ)-(L : ℝ)=e at *
  have hderiv : ∀ (z : ℂ), Complex.sin z≠0 → ∀ k : Nat,
      (∀ w, Complex.sin w≠0 → angularPolynomial L (A p L k) w=
        (-Complex.I)^(k+L)*F e L k w) →
      Complex.I*angularPolynomial L (vectorField L (A p L k)) z=
        (-Complex.I)^(k+L)*deriv (F e L k) z := by
    intro z hs k hk
    have hnear : ∀ᶠ w in nhds z, Complex.sin w≠0 :=
      Complex.continuous_sin.continuousAt.eventually_ne hs
    have hevent : angularPolynomial L (A p L k) =ᶠ[nhds z]
        (fun w => (-Complex.I)^(k+L)*F e L k w) := by
      filter_upwards [hnear] with w hw
      exact hk w hw
    have hd := ((F_isLP e he L k).differentiable z).hasDerivAt.const_mul
      ((-Complex.I)^(k+L))
    exact (angularPolynomial_hasDerivAt L (A p L k) z hs).unique
      (hd.congr_of_eventuallyEq hevent)
  revert z hs
  induction n using Nat.twoStepInduction with
  | zero =>
      intro z hs
      rw [kernel_zero, angularPolynomial_X_pow L z hs, F_zero]
      simp
  | one =>
      intro z hs
      have h0 : ∀ w, Complex.sin w≠0 → angularPolynomial L (A p L 0) w=
          (-Complex.I)^(0+L)*F e L 0 w := by
        intro w hw
        rw [kernel_zero, angularPolynomial_X_pow L w hw, F_zero]
        simp
      have hd := hderiv z hs 0 h0
      rw [← kernel_one_eq_vectorField, ← F_one] at hd
      have hi : Complex.I≠0 := Complex.I_ne_zero
      apply mul_left_cancel₀ hi
      convert hd using 1
      rw [show 1+L=L+1 by omega, pow_succ]
      ring_nf
      simp [Complex.I_sq]
  | more n ih ih_succ =>
      intro z hs
      have hd := hderiv z hs (n+1) ih_succ
      have hr := congrArg (fun g : ℂ[X] => angularPolynomial L g z)
        (kernel_index_recurrence p L n)
      rw [angularPolynomial_add, angularPolynomial_C_mul,
        angularPolynomial_C_mul, ih z hs] at hr
      have hf := F_recurrence e he L n z
      have heC : 2*(p : ℂ)-(L : ℂ)+(n : ℂ)=(n : ℂ)+(e : ℂ) := by
        rw [← heq]
        push_cast
        ring
      rw [heC] at hr
      have hn : ((n+2 : Nat) : ℂ)≠0 := by exact_mod_cast (show n+2≠0 by omega)
      apply mul_left_cancel₀ hn
      apply mul_left_cancel₀ Complex.I_ne_zero
      calc
        _ = Complex.I*(angularPolynomial L (vectorField L (A p L (n+1))) z +
            ((n : ℂ)+(e : ℂ))*((-Complex.I)^(n+L)*F e L n z)) := by rw [hr]
        _ = (-Complex.I)^(n+1+L)*(deriv (F e L (n+1)) z -
            ((n : ℂ)+(e : ℂ))*F e L n z) := by
          rw [mul_add, hd]
          rw [show n+1+L=(n+L)+1 by omega, pow_succ]
          ring
        _ = _ := by
          rw [← hf, show n+2+L=(n+1+L)+1 by omega, pow_succ]
          ring_nf
          simp

/-- The paper's exact real rotation phase, before restricting the argument
from the complex cotangent chart to the real axis. -/
theorem actual_rotated_angular_identity (p L n : Nat) (hL : 1≤L)
    (hbound : L≤2*p) (z : ℂ) (hs : Complex.sin z≠0) :
    F (2*(p : ℝ)-(L : ℝ)) L n z =
      (-1 : ℂ)^(L+n/2)*(Complex.sin z)^L*
        (a (R:=ℂ) p L n).eval (-Complex.cos z/Complex.sin z) := by
  have hi := actual_angular_kernel_identity p L n hbound z hs
  have hr := a_rotation_eval Complex.I Complex.I_sq p L n
    (-Complex.cos z/Complex.sin z)
  have hw : -Complex.I*Complex.cos z/Complex.sin z =
      Complex.I*(-Complex.cos z/Complex.sin z) := by ring
  have hphase : Complex.I^(n+L)*(-Complex.I)^(n+L)=1 := by
    rw [← mul_pow]
    norm_num
  have hex : n+L+Schett.KernelCoefficients.rotationDegree L n=2*(L+n/2) := by
    unfold Schett.KernelCoefficients.rotationDegree
    have hm := Nat.mod_lt n (by omega : 0<2)
    omega
  have hsign : Complex.I^(n+L)*Complex.I^(Schett.KernelCoefficients.rotationDegree L n)=
      (-1 : ℂ)^(L+n/2) := by
    rw [← pow_add, hex, pow_mul, Complex.I_sq]
  calc
    F (2*(p : ℝ)-(L : ℝ)) L n z = Complex.I^(n+L)*
        angularPolynomial L (A p L n) z := by
      rw [hi, ← mul_assoc, hphase, one_mul]
    _ = _ := by
      unfold angularPolynomial
      rw [hw, ← hr]
      calc
        _ = (Complex.I^(n+L)*Complex.I^(Schett.KernelCoefficients.rotationDegree L n))*
            (Complex.sin z)^L*(a (R:=ℂ) p L n).eval
              (-Complex.cos z/Complex.sin z) := by ring
        _ = _ := by rw [hsign]

theorem map_a (p D n : Nat) :
    (a (R:=ℝ) p D n).map Complex.ofRealHom = a (R:=ℂ) p D n := by
  ext d
  simp only [Polynomial.coeff_map, coeff_a, Complex.ofRealHom_eq_coe, Complex.ofReal_intCast]

theorem real_angular_kernel_identity (p L n : Nat) (hL : 1≤L)
    (hbound : L≤2*p) (θ : ℝ) (hs : Real.sin θ≠0) :
    realF (2*(p : ℝ)-(L : ℝ)) L n θ =
      (-1 : ℝ)^(L+n/2)*(Real.sin θ)^L*
        (a (R:=ℝ) p L n).eval (-Real.cos θ/Real.sin θ) := by
  have hsC : Complex.sin (θ : ℂ)≠0 := by
    simpa only [← Complex.ofReal_sin, ne_eq, Complex.ofReal_eq_zero] using hs
  have h := actual_rotated_angular_identity p L n hL hbound (θ : ℂ) hsC
  rw [← map_a] at h
  have hx : -Complex.cos (θ : ℂ)/Complex.sin (θ : ℂ)=
      Complex.ofRealHom (-Real.cos θ/Real.sin θ) := by
    simp only [← Complex.ofReal_cos, ← Complex.ofReal_sin, Complex.ofRealHom_eq_coe,
      Complex.ofReal_div, Complex.ofReal_neg]
  rw [hx, Polynomial.eval_map_apply] at h
  have hh := congrArg Complex.re h
  simpa only [realF, ← Complex.ofReal_sin, Complex.ofRealHom_eq_coe,
    ← Complex.ofReal_neg, ← Complex.ofReal_one, ← Complex.ofReal_pow,
    ← Complex.ofReal_mul, Complex.ofReal_re] using hh

/-- The real cotangent chart used in the barrier calculation. -/
noncomputable def chart (θ : ℝ) : ℝ := -Real.cos θ/Real.sin θ

/-- Polynomial vector field induced by differentiating the real angle form. -/
noncomputable def angleVectorField (L : Nat) (t : ℝ[X]) : ℝ[X] :=
  (1+X^2)*t.derivative - Polynomial.C (L : ℝ)*X*t

@[simp] theorem eval_angleVectorField (L : Nat) (t : ℝ[X]) (x : ℝ) :
    (angleVectorField L t).eval x =
      (1+x^2)*t.derivative.eval x - (L : ℝ)*x*t.eval x := by
  simp only [angleVectorField, Polynomial.eval_sub, Polynomial.eval_mul,
    Polynomial.eval_add, Polynomial.eval_one, Polynomial.eval_pow,
    Polynomial.eval_X, Polynomial.eval_C]

theorem eval_angleVectorField_twice (L : Nat) (t : ℝ[X]) (x : ℝ) :
    (angleVectorField L (angleVectorField L t)).eval x =
      (1+x^2)^2*t.derivative.derivative.eval x +
        (2-2*(L : ℝ))*x*(1+x^2)*t.derivative.eval x +
          ((L : ℝ)^2*x^2-(L : ℝ)*(1+x^2))*t.eval x := by
  simp [angleVectorField, Polynomial.derivative_mul, Polynomial.derivative_sub]
  ring

theorem angleVectorField_wronskian_algebra (L : Nat) (t u : ℝ[X]) (x : ℝ) :
    (angleVectorField L t).eval x*u.eval x - t.eval x*(angleVectorField L u).eval x =
      (1+x^2)*(t.derivative.eval x*u.eval x - t.eval x*u.derivative.eval x) := by
  simp only [eval_angleVectorField]
  ring

theorem angleVectorField_laguerre_algebra (L : Nat) (t : ℝ[X]) (x : ℝ) :
    ((angleVectorField L t).eval x)^2 - t.eval x*
      (angleVectorField L (angleVectorField L t)).eval x =
      (1+x^2)*((1+x^2)*((t.derivative.eval x)^2-t.eval x*t.derivative.derivative.eval x)-
        2*x*t.eval x*t.derivative.eval x+(L : ℝ)*(t.eval x)^2) := by
  rw [eval_angleVectorField_twice, eval_angleVectorField]
  ring

noncomputable def realAngle (L : Nat) (t : ℝ[X]) (θ : ℝ) : ℝ :=
  (Real.sin θ)^L*t.eval (chart θ)

theorem chart_hasDerivAt (θ : ℝ) (hs : Real.sin θ≠0) :
    HasDerivAt chart (1+(chart θ)^2) θ := by
  convert (Real.hasDerivAt_cos θ).neg.div (Real.hasDerivAt_sin θ) hs using 1
  · funext w
    rfl
  · unfold chart
    simp only [Pi.neg_apply]
    field_simp
    ring

theorem realAngle_hasDerivAt (L : Nat) (t : ℝ[X]) (θ : ℝ) (hs : Real.sin θ≠0) :
    HasDerivAt (realAngle L t) (realAngle L (angleVectorField L t) θ) θ := by
  have hd := ((Real.hasDerivAt_sin θ).pow L).mul
    ((t.hasDerivAt _).comp θ (chart_hasDerivAt θ hs))
  convert hd using 1
  · funext w
    rfl
  · unfold realAngle angleVectorField
    simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_add,
      Polynomial.eval_one, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C,
      Function.comp_apply, Pi.pow_apply]
    have hpow : (L : ℝ)*(Real.sin θ)^(L-1) =
        (L : ℝ)*(Real.sin θ)^L/Real.sin θ := by
      cases L with
      | zero => simp
      | succ L => simp only [Nat.succ_sub_one, pow_succ]; field_simp
    rw [hpow]
    unfold chart
    field_simp
    ring

/-- First ordinary real derivative of the actual source in the cotangent chart. -/
theorem actual_realF_hasDerivAt (p L n : Nat) (hL : 1≤L) (hbound : L≤2*p)
    (θ : ℝ) (hs : Real.sin θ≠0) :
    HasDerivAt (realF (2*(p : ℝ)-(L : ℝ)) L n)
      ((-1 : ℝ)^(L+n/2)*realAngle L (angleVectorField L (a p L n)) θ) θ := by
  have hnear : ∀ᶠ w in nhds θ, Real.sin w≠0 :=
    Real.continuous_sin.continuousAt.eventually_ne hs
  have hevent : realF (2*(p : ℝ)-(L : ℝ)) L n =ᶠ[nhds θ]
      (fun w => (-1 : ℝ)^(L+n/2)*realAngle L (a p L n) w) := by
    filter_upwards [hnear] with w hw
    simpa only [realAngle, chart, mul_assoc] using
      real_angular_kernel_identity p L n hL hbound w hw
  exact ((realAngle_hasDerivAt L (a p L n) θ hs).const_mul _).congr_of_eventuallyEq hevent

/-- Second ordinary real derivative, with the same exact source and phase. -/
theorem actual_realF_second_hasDerivAt (p L n : Nat) (hL : 1≤L) (hbound : L≤2*p)
    (θ : ℝ) (hs : Real.sin θ≠0) :
    HasDerivAt (deriv (realF (2*(p : ℝ)-(L : ℝ)) L n))
      ((-1 : ℝ)^(L+n/2)*realAngle L
        (angleVectorField L (angleVectorField L (a p L n))) θ) θ := by
  have hnear : ∀ᶠ w in nhds θ, Real.sin w≠0 :=
    Real.continuous_sin.continuousAt.eventually_ne hs
  have hevent : deriv (realF (2*(p : ℝ)-(L : ℝ)) L n) =ᶠ[nhds θ]
      (fun w => (-1 : ℝ)^(L+n/2)*realAngle L (angleVectorField L (a p L n)) w) := by
    filter_upwards [hnear] with w hw
    exact (actual_realF_hasDerivAt p L n hL hbound w hw).deriv
  exact ((realAngle_hasDerivAt L (angleVectorField L (a p L n)) θ hs).const_mul _).congr_of_eventuallyEq hevent

end Schett.AngularKernelIdentity
