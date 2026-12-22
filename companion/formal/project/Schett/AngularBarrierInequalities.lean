import Schett.AngularKernelIdentity
import Schett.KernelDegreeContiguity
import Schett.KernelAdjacentDegree
import Schett.KernelSourceOrder
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan

namespace Schett.AngularBarrierInequalities

open Polynomial Schett.KernelCoefficients Schett.KernelEuler Schett.KernelODE
open Schett.AngularSource Schett.AngularWronskian Schett.AngularKernelIdentity
open Schett.KernelDegreeContiguity Schett.KernelAdjacentDegree Schett.KernelBarrier

noncomputable def upoly (p D n : Nat) : ℝ[X] :=
  Polynomial.C ((2*p : Nat) : ℝ)*(X*b p D n-c p D n)-
    Polynomial.C ((D+1 : Nat) : ℝ)*X*a p D n

noncomputable def vpoly (p D n : Nat) : ℝ[X] :=
  Polynomial.C ((2*p : Nat) : ℝ)*(b p D n+X*c p D n)-
    Polynomial.C (excess p D : ℝ)*a p D n

theorem phase_degree_succ (D n : Nat) (hD : 1 ≤ D) :
    rotationDegree (D+1) n=rotationDegree D n+1 := by
  unfold rotationDegree
  have := Nat.mod_lt n (by omega : 0 < 2)
  omega

theorem phase_degree_adjacent (D n : Nat) (hD : 1 ≤ D) :
    rotationDegree (D+1) (n+1)=rotationDegree D n+2*(n%2) := by
  unfold rotationDegree
  omega

/-- Exact rotated derivative in the raised degree; no analytic premise. -/
theorem rotated_derivative_degree_succ (p D n : Nat) (hD : 1 ≤ D) :
    (a (R:=ℝ) p (D+1) n).derivative=
      Polynomial.C ((D+1 : Nat) : ℝ)*a p D n := by
  ext d
  simp only [Polynomial.coeff_derivative, coeff_a, Polynomial.coeff_C_mul]
  have h := derivative_coeff p D n d
  have hsign : rotationSign (D+1) n (d+1)=rotationSign D n d := by
    unfold rotationSign
    rw [phase_degree_succ D n hD, Nat.add_sub_add_right]
  have hh := congrArg (fun z : ℤ => (z : ℝ)) h
  simp only [rotatedCoeffA, coeffA, Int.cast_mul] at *
  rw [hsign]
  push_cast at hh ⊢
  linear_combination (rotationSign D n d : ℝ)*hh

theorem map_b (p D n : Nat) :
    (b (R:=ℝ) p D n).map Complex.ofRealHom=b (R:=ℂ) p D n := by
  ext d
  simp only [Polynomial.coeff_map, coeff_b, Complex.ofRealHom_eq_coe, Complex.ofReal_intCast]

theorem map_c (p D n : Nat) :
    (c (R:=ℝ) p D n).map Complex.ofRealHom=c (R:=ℂ) p D n := by
  ext d
  simp only [Polynomial.coeff_map, coeff_c, Complex.ofRealHom_eq_coe, Complex.ofReal_intCast]

theorem a_complex_eval (p D n : Nat) (x : ℝ) :
    (a (R:=ℂ) p D n).eval (x : ℂ)=Complex.ofRealHom ((a (R:=ℝ) p D n).eval x) := by
  rw [← map_a]
  exact Polynomial.eval_map_apply Complex.ofRealHom x

theorem b_complex_eval (p D n : Nat) (x : ℝ) :
    (b (R:=ℂ) p D n).eval (x : ℂ)=Complex.ofRealHom ((b (R:=ℝ) p D n).eval x) := by
  rw [← map_b]
  exact Polynomial.eval_map_apply Complex.ofRealHom x

theorem c_complex_eval (p D n : Nat) (x : ℝ) :
    (c (R:=ℂ) p D n).eval (x : ℂ)=Complex.ofRealHom ((c (R:=ℝ) p D n).eval x) := by
  rw [← map_c]
  exact Polynomial.eval_map_apply Complex.ofRealHom x

 theorem rotated_U (p D n : Nat) (hD : 1 ≤ D) (hdegree : D+1 ≤ 2*p) (x : ℝ) :
    ((n+excess p D : Nat) : ℝ)*(a p (D+1) n).eval x=(upoly p D n).eval x := by
  have hr := congrArg (fun g : ℂ[X] => g.eval (Complex.I*(x : ℂ)))
    (degree_succ_U (R:=ℂ) p D n)
  simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_sub,
    Polynomial.eval_add, Polynomial.eval_X] at hr
  rw [← a_rotation_eval Complex.I Complex.I_sq p (D+1) n (x : ℂ),
    ← b_rotation_eval Complex.I Complex.I_sq p D n (x : ℂ),
    ← a_rotation_eval Complex.I Complex.I_sq p D n (x : ℂ)] at hr
  have hc := c_rotation_eval Complex.I Complex.I_sq p D n hD (x : ℂ)
  have hc' : (Ckernel (R:=ℂ) p D n).eval (Complex.I*(x : ℂ)) =
      -Complex.I^(rotationDegree D n+1)*(c p D n).eval (x : ℂ) := by
    linear_combination hc
  rw [hc', phase_degree_succ D n hD] at hr
  have he : ((n+excess p D : Nat) : ℂ)=
      (n : ℂ)+((2*p : Nat) : ℂ)-((D+1 : Nat) : ℂ) := by
    unfold excess
    rw [Nat.cast_add, Nat.cast_sub hdegree]
    ring
  have hr' : ((n+excess p D : Nat) : ℂ)*(a (R:=ℂ) p (D+1) n).eval (x : ℂ)=
      ((2*p : Nat) : ℂ)*((x : ℂ)*(b p D n).eval (x : ℂ)-(c p D n).eval (x : ℂ))-
        ((D+1 : Nat) : ℂ)*(x : ℂ)*(a p D n).eval (x : ℂ) := by
    apply mul_left_cancel₀ (pow_ne_zero (rotationDegree D n+1) Complex.I_ne_zero)
    rw [he]
    calc
      _ = ((n : ℂ)+((2*p : Nat) : ℂ)-((D+1 : Nat) : ℂ))*
          (Complex.I^(rotationDegree D n+1)*(a p (D+1) n).eval (x : ℂ)) := by ring
      _ = _ := hr
      _ = _ := by rw [pow_succ]; ring
  rw [a_complex_eval, a_complex_eval, b_complex_eval, c_complex_eval] at hr'
  have hh := congrArg Complex.re hr'
  simpa only [upoly, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_add,
    Polynomial.eval_C, Polynomial.eval_X, Complex.ofRealHom_eq_coe, ← Complex.ofReal_natCast,
    ← Complex.ofReal_mul, ← Complex.ofReal_sub, Complex.ofReal_re] using hh

 theorem rotated_V (p D n : Nat) (hD : 1 ≤ D) (hdegree : D+1 ≤ 2*p) (x : ℝ) :
    ((n+1 : Nat) : ℝ)*(a p (D+1) (n+1)).eval x=
      (-1 : ℝ)^(n%2)*(vpoly p D n).eval x := by
  have hr := congrArg (fun g : ℂ[X] => g.eval (Complex.I*(x : ℂ)))
    (degree_succ_V (R:=ℂ) p D n)
  simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_sub,
    Polynomial.eval_add, Polynomial.eval_X] at hr
  rw [← a_rotation_eval Complex.I Complex.I_sq p (D+1) (n+1) (x : ℂ),
    ← b_rotation_eval Complex.I Complex.I_sq p D n (x : ℂ),
    ← a_rotation_eval Complex.I Complex.I_sq p D n (x : ℂ)] at hr
  have hc := c_rotation_eval Complex.I Complex.I_sq p D n hD (x : ℂ)
  have hc' : (Ckernel (R:=ℂ) p D n).eval (Complex.I*(x : ℂ)) =
      -Complex.I^(rotationDegree D n+1)*(c p D n).eval (x : ℂ) := by
    linear_combination hc
  rw [hc', phase_degree_adjacent D n hD, pow_add, pow_mul, Complex.I_sq] at hr
  have he : (excess p D : ℂ)=((2*p : Nat) : ℂ)-((D+1 : Nat) : ℂ) := by
    unfold excess
    exact Nat.cast_sub hdegree
  have hr' : ((n+1 : Nat) : ℂ)*(-1 : ℂ)^(n%2)*
      (a (R:=ℂ) p (D+1) (n+1)).eval (x : ℂ)=
      ((2*p : Nat) : ℂ)*((b p D n).eval (x : ℂ)+(x : ℂ)*(c p D n).eval (x : ℂ))-
        (excess p D : ℂ)*(a p D n).eval (x : ℂ) := by
    apply mul_left_cancel₀ (pow_ne_zero (rotationDegree D n) Complex.I_ne_zero)
    rw [he]
    calc
      _ = ((n+1 : Nat) : ℂ)*(Complex.I^(rotationDegree D n)*(-1 : ℂ)^(n%2)*
          (a p (D+1) (n+1)).eval (x : ℂ)) := by ring
      _ = _ := hr
      _ = _ := by rw [pow_succ]; ring_nf; simp [Complex.I_sq]; ring
  have hsq : ((-1 : ℂ)^(n%2))^2=1 := by
    rw [← pow_mul, Nat.mul_comm (n%2) 2, pow_mul]
    norm_num
  have hv := congrArg (fun w : ℂ => (-1 : ℂ)^(n%2)*w) hr'
  have hv' : ((n+1 : Nat) : ℂ)*(a (R:=ℂ) p (D+1) (n+1)).eval (x : ℂ)=
      (-1 : ℂ)^(n%2)*(((2*p : Nat) : ℂ)*
        ((b p D n).eval (x : ℂ)+(x : ℂ)*(c p D n).eval (x : ℂ))-
          (excess p D : ℂ)*(a p D n).eval (x : ℂ)) := by
    calc
      _ = ((-1 : ℂ)^(n%2))^2*(((n+1 : Nat) : ℂ)*
          (a p (D+1) (n+1)).eval (x : ℂ)) := by rw [hsq, one_mul]
      _ = _ := by linear_combination hv
  rw [a_complex_eval, a_complex_eval, b_complex_eval, c_complex_eval] at hv'
  have hh := congrArg Complex.re hv'
  simpa only [vpoly, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_add,
    Polynomial.eval_C, Polynomial.eval_X, Complex.ofRealHom_eq_coe, ← Complex.ofReal_natCast,
    ← Complex.ofReal_neg, ← Complex.ofReal_one, ← Complex.ofReal_pow,
    ← Complex.ofReal_mul, ← Complex.ofReal_sub, ← Complex.ofReal_add,
    Complex.ofReal_re] using hh

theorem rotated_U_polynomial (p D n : Nat) (hD : 1 ≤ D) (hdegree : D+1 ≤ 2*p) :
    Polynomial.C ((n+excess p D : Nat) : ℝ)*a p (D+1) n=upoly p D n := by
  apply Polynomial.funext
  intro x
  simpa only [Polynomial.eval_mul, Polynomial.eval_C] using rotated_U p D n hD hdegree x

theorem rotated_V_polynomial (p D n : Nat) (hD : 1 ≤ D) (hdegree : D+1 ≤ 2*p) :
    Polynomial.C ((n+1 : Nat) : ℝ)*a p (D+1) (n+1)=
      Polynomial.C ((-1 : ℝ)^(n%2))*vpoly p D n := by
  apply Polynomial.funext
  intro x
  simpa only [Polynomial.eval_mul, Polynomial.eval_C] using rotated_V p D n hD hdegree x

theorem upoly_derivative (p D n : Nat) (hD : 1 ≤ D) (hdegree : D+1 ≤ 2*p) :
    (upoly p D n).derivative=
      Polynomial.C (((n+excess p D : Nat) : ℝ)*((D+1 : Nat) : ℝ))*a p D n := by
  rw [← rotated_U_polynomial p D n hD hdegree]
  simp only [Polynomial.derivative_mul, Polynomial.derivative_C, zero_mul, zero_add,
    rotated_derivative_degree_succ p D n hD, Polynomial.C_mul]
  ring

theorem vpoly_derivative (p D n : Nat) (hdegree : D+1 ≤ 2*p) :
    (vpoly p D n).derivative=Polynomial.C ((D+1 : Nat) : ℝ)*
      ((a p D n).derivative+Polynomial.C ((2*p : Nat) : ℝ)*c p D n) := by
  have hc := b_sub_a_derivative (R:=ℝ) p D n
  have he : (excess p D : ℝ)=((2*p : Nat) : ℝ)-((D+1 : Nat) : ℝ) := by
    unfold excess
    exact Nat.cast_sub hdegree
  have hb : (b (R:=ℝ) p D n).derivative=
      (a p D n).derivative+Polynomial.C (D : ℝ)*c p D n-X*(c p D n).derivative := by
    linear_combination hc
  simp only [vpoly, Polynomial.derivative_add, Polynomial.derivative_sub, Polynomial.derivative_mul,
    Polynomial.derivative_C, Polynomial.derivative_X, zero_mul, zero_add, one_mul]
  rw [hb, he]
  push_cast
  simp only [Polynomial.C_sub, Polynomial.C_add, Polynomial.C_mul, map_one]
  ring

theorem angleVectorField_C_mul (L : Nat) (r : ℝ) (t : ℝ[X]) :
    angleVectorField L (Polynomial.C r*t)=Polynomial.C r*angleVectorField L t := by
  simp only [angleVectorField, Polynomial.derivative_mul, Polynomial.derivative_C,
    zero_mul, zero_add]
  ring

theorem realAngle_C_mul (L : Nat) (r : ℝ) (t : ℝ[X]) (θ : ℝ) :
    realAngle L (Polynomial.C r*t) θ=r*realAngle L t θ := by
  simp only [realAngle, Polynomial.eval_mul, Polynomial.eval_C]
  ring

theorem chart_surjective_positive_sine (x : ℝ) :
    ∃θ, 0 < Real.sin θ ∧ chart θ=x := by
  refine ⟨Real.arctan x+Real.pi/2, ?_, ?_⟩
  · rw [Real.sin_add_pi_div_two]
    exact Real.cos_arctan_pos x
  · rw [chart, Real.cos_add_pi_div_two, Real.sin_add_pi_div_two, neg_neg]
    rw [← Real.tan_eq_sin_div_cos, Real.tan_arctan]

theorem phase_adjacent (L n : Nat) :
    (-1 : ℝ)^(L+(n+1)/2)*(-1 : ℝ)^(n%2)=(-1 : ℝ)^(L+n/2) := by
  rw [← pow_add, show (L+(n+1)/2)+(n%2)=(L+n/2)+2*(n%2) by omega,
    pow_add, pow_mul]
  norm_num

theorem scaled_angular_values (p L n : Nat) (hL : 1 ≤ L) (hbound : L ≤ 2*p)
    (r s : ℝ) (t : ℝ[X])
    (hpoly : Polynomial.C r*a p L n=Polynomial.C s*t)
    (θ : ℝ) (hs : Real.sin θ≠0) :
    r*realF (2*(p : ℝ)-(L : ℝ)) L n θ=
        (-1 : ℝ)^(L+n/2)*s*realAngle L t θ ∧
    r*deriv (realF (2*(p : ℝ)-(L : ℝ)) L n) θ=
        (-1 : ℝ)^(L+n/2)*s*realAngle L (angleVectorField L t) θ ∧
    r*deriv (deriv (realF (2*(p : ℝ)-(L : ℝ)) L n)) θ=
        (-1 : ℝ)^(L+n/2)*s*realAngle L
          (angleVectorField L (angleVectorField L t)) θ := by
  have h0 := congrArg (fun u : ℝ[X] => realAngle L u θ) hpoly
  rw [realAngle_C_mul, realAngle_C_mul] at h0
  have h1 := congrArg (fun u : ℝ[X] => realAngle L (angleVectorField L u) θ) hpoly
  rw [angleVectorField_C_mul, angleVectorField_C_mul,
    realAngle_C_mul, realAngle_C_mul] at h1
  have h2 := congrArg (fun u : ℝ[X] =>
    realAngle L (angleVectorField L (angleVectorField L u)) θ) hpoly
  rw [angleVectorField_C_mul, angleVectorField_C_mul, angleVectorField_C_mul,
    angleVectorField_C_mul, realAngle_C_mul, realAngle_C_mul] at h2
  have hf0 : realF (2*(p : ℝ)-(L : ℝ)) L n θ=
      (-1 : ℝ)^(L+n/2)*realAngle L (a p L n) θ := by
    simpa only [realAngle, chart, mul_assoc] using
      real_angular_kernel_identity p L n hL hbound θ hs
  have hf1 := (actual_realF_hasDerivAt p L n hL hbound θ hs).deriv
  have hf2 := (actual_realF_second_hasDerivAt p L n hL hbound θ hs).deriv
  refine ⟨?_, ?_, ?_⟩
  · rw [hf0]
    linear_combination (-1 : ℝ)^(L+n/2)*h0
  · rw [hf1]
    linear_combination (-1 : ℝ)^(L+n/2)*h1
  · rw [hf2]
    linear_combination (-1 : ℝ)^(L+n/2)*h2

theorem phase_square (L n : Nat) : ((-1 : ℝ)^(L+n/2))^2=1 := by
  rw [← pow_mul, Nat.mul_comm (L+n/2) 2, pow_mul]
  norm_num

noncomputable def realW (e : ℝ) (L n : Nat) (θ : ℝ) : ℝ :=
  deriv (realF e L n) θ*realF e L (n+1) θ-
    realF e L n θ*deriv (realF e L (n+1)) θ

noncomputable def realLag (e : ℝ) (L n : Nat) (θ : ℝ) : ℝ :=
  (deriv (realF e L n) θ)^2-realF e L n θ*deriv (deriv (realF e L n)) θ

theorem W_eq_realW (e : ℝ) (he : 0 ≤ e) (L n : Nat) (θ : ℝ) :
    W e L n θ=realW e L n θ := by
  simp only [W, realW, realF_deriv e he, realF]

theorem realF_second_deriv (e : ℝ) (he : 0 ≤ e) (L n : Nat) (θ : ℝ) :
    deriv (deriv (realF e L n)) θ=(deriv (deriv (F e L n)) (θ : ℂ)).re := by
  rw [realF_deriv e he]
  exact ((F_isLP e he L n).deriv.differentiable (θ : ℂ)).hasDerivAt.real_of_complex.deriv

theorem realW_nonneg (e : ℝ) (he : 0 ≤ e) (L n : Nat) (θ : ℝ) :
    0 ≤ realW e L n θ := by
  rw [← W_eq_realW e he]
  exact wronskian_nonneg e he L n θ

theorem realW_step (e : ℝ) (he : 0 ≤ e) (L n : Nat) (θ : ℝ) :
    ((n+2 : Nat) : ℝ)*realW e L (n+1) θ=
      realLag e L (n+1) θ+((n : ℝ)+e)*realW e L n θ := by
  have h := wronskian_step e he L n θ
  rw [W_eq_realW e he, W_eq_realW e he] at h
  have hlag : realLag e L (n+1) θ =
      (deriv (F e L (n+1)) (θ : ℂ)).re^2-(F e L (n+1) (θ : ℂ)).re*
        (deriv (deriv (F e L (n+1))) (θ : ℂ)).re := by
    unfold realLag
    rw [realF_second_deriv e he L (n+1) θ, realF_deriv e he]
    rfl
  rw [hlag]
  exact h

@[simp] theorem eval_upoly (p D n : Nat) (x : ℝ) :
    (upoly p D n).eval x=Schett.BarrierAlgebra.U ((2*p : Nat) : ℝ)
      ((D+1 : Nat) : ℝ) x ((a p D n).eval x) ((b p D n).eval x) ((c p D n).eval x) := by
  simp only [upoly, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_X, Schett.BarrierAlgebra.U]

@[simp] theorem eval_vpoly (p D n : Nat) (x : ℝ) :
    (vpoly p D n).eval x=Schett.BarrierAlgebra.V ((2*p : Nat) : ℝ)
      (excess p D : ℝ) x ((a p D n).eval x) ((b p D n).eval x) ((c p D n).eval x) := by
  simp only [vpoly, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_add,
    Polynomial.eval_C, Polynomial.eval_X, Schett.BarrierAlgebra.V]

theorem upoly_second_derivative (p D n : Nat) (hD : 1 ≤ D) (hdegree : D+1 ≤ 2*p) :
    (upoly p D n).derivative.derivative=
      Polynomial.C (((n+excess p D : Nat) : ℝ)*((D+1 : Nat) : ℝ))*(a p D n).derivative := by
  rw [upoly_derivative p D n hD hdegree]
  simp only [Polynomial.derivative_mul, Polynomial.derivative_C, zero_mul, zero_add]

theorem source_values_U (p D n : Nat) (hD : 1 ≤ D) (hdegree : D+1 ≤ 2*p)
    (θ : ℝ) (hs : Real.sin θ≠0) :
    ((n+excess p D : Nat) : ℝ)*realF (2*(p : ℝ)-((D+1 : Nat) : ℝ)) (D+1) n θ=
        (-1 : ℝ)^((D+1)+n/2)*realAngle (D+1) (upoly p D n) θ ∧
    ((n+excess p D : Nat) : ℝ)*deriv (realF (2*(p : ℝ)-((D+1 : Nat) : ℝ)) (D+1) n) θ=
        (-1 : ℝ)^((D+1)+n/2)*realAngle (D+1) (angleVectorField (D+1) (upoly p D n)) θ ∧
    ((n+excess p D : Nat) : ℝ)*deriv (deriv (realF (2*(p : ℝ)-((D+1 : Nat) : ℝ)) (D+1) n)) θ=
        (-1 : ℝ)^((D+1)+n/2)*realAngle (D+1)
          (angleVectorField (D+1) (angleVectorField (D+1) (upoly p D n))) θ := by
  have h := scaled_angular_values p (D+1) n (by omega) hdegree
    ((n+excess p D : Nat) : ℝ) 1 (upoly p D n)
    (by simpa only [Polynomial.C_1, one_mul] using rotated_U_polynomial p D n hD hdegree) θ hs
  simpa only [mul_one] using h

theorem source_values_V (p D n : Nat) (hD : 1 ≤ D) (hdegree : D+1 ≤ 2*p)
    (θ : ℝ) (hs : Real.sin θ≠0) :
    ((n+1 : Nat) : ℝ)*realF (2*(p : ℝ)-((D+1 : Nat) : ℝ)) (D+1) (n+1) θ=
        (-1 : ℝ)^((D+1)+n/2)*realAngle (D+1) (vpoly p D n) θ ∧
    ((n+1 : Nat) : ℝ)*deriv (realF (2*(p : ℝ)-((D+1 : Nat) : ℝ)) (D+1) (n+1)) θ=
        (-1 : ℝ)^((D+1)+n/2)*realAngle (D+1) (angleVectorField (D+1) (vpoly p D n)) θ ∧
    ((n+1 : Nat) : ℝ)*deriv (deriv (realF (2*(p : ℝ)-((D+1 : Nat) : ℝ)) (D+1) (n+1))) θ=
        (-1 : ℝ)^((D+1)+n/2)*realAngle (D+1)
          (angleVectorField (D+1) (angleVectorField (D+1) (vpoly p D n))) θ := by
  have h := scaled_angular_values p (D+1) (n+1) (by omega) hdegree
    ((n+1 : Nat) : ℝ) ((-1 : ℝ)^(n%2)) (vpoly p D n)
    (rotated_V_polynomial p D n hD hdegree) θ hs
  simpa only [phase_adjacent] using h

/-- Exact pullback of the actual directed Wronskian to S. -/
theorem wronskian_source_identity (p D n : Nat) (hD : 1 ≤ D) (hdegree : D+1 ≤ 2*p)
    (θ x : ℝ) (hs : Real.sin θ≠0) (hx : chart θ=x) :
    ((n+excess p D : Nat) : ℝ)*((n+1 : Nat) : ℝ)*
      realW (2*(p : ℝ)-((D+1 : Nat) : ℝ)) (D+1) n θ=
        ((Real.sin θ)^(D+1))^2*(1+x^2)*((D+1 : Nat) : ℝ)*sourceS p D n x := by
  have hU := source_values_U p D n hD hdegree θ hs
  have hV := source_values_V p D n hD hdegree θ hs
  calc
    _ = ((((n+excess p D : Nat) : ℝ)*deriv
          (realF (2*(p : ℝ)-((D+1 : Nat) : ℝ)) (D+1) n) θ)*
        (((n+1 : Nat) : ℝ)*realF (2*(p : ℝ)-((D+1 : Nat) : ℝ)) (D+1) (n+1) θ))-
      ((((n+excess p D : Nat) : ℝ)*realF
          (2*(p : ℝ)-((D+1 : Nat) : ℝ)) (D+1) n θ)*
        (((n+1 : Nat) : ℝ)*deriv
          (realF (2*(p : ℝ)-((D+1 : Nat) : ℝ)) (D+1) (n+1)) θ)) := by
      unfold realW
      ring
    _ = ((-1 : ℝ)^((D+1)+n/2))^2*((Real.sin θ)^(D+1))^2*
        ((angleVectorField (D+1) (upoly p D n)).eval x*(vpoly p D n).eval x-
          (upoly p D n).eval x*(angleVectorField (D+1) (vpoly p D n)).eval x) := by
      rw [hU.2.1, hV.1, hU.1, hV.2.1]
      unfold realAngle
      rw [hx]
      ring
    _ = ((Real.sin θ)^(D+1))^2*(1+x^2)*
        ((upoly p D n).derivative.eval x*(vpoly p D n).eval x-
          (upoly p D n).eval x*(vpoly p D n).derivative.eval x) := by
      rw [phase_square, angleVectorField_wronskian_algebra]
      ring
    _ = _ := by
      rw [upoly_derivative p D n hD hdegree, vpoly_derivative p D n hdegree]
      simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_add,
        eval_upoly, eval_vpoly, sourceS, Schett.BarrierAlgebra.S]
      ring

/-- Exact pullback of the actual Laguerre form to the barrier energy. -/
theorem laguerre_source_identity (p D n : Nat) (hD : 1 ≤ D) (hdegree : D+1 ≤ 2*p)
    (θ x : ℝ) (hs : Real.sin θ≠0) (hx : chart θ=x) :
    (((n+excess p D : Nat) : ℝ))^2*
      realLag (2*(p : ℝ)-((D+1 : Nat) : ℝ)) (D+1) n θ=
        ((Real.sin θ)^(D+1))^2*(1+x^2)*((D+1 : Nat) : ℝ)*
          Schett.BarrierAlgebra.energy ((2*p : Nat) : ℝ) ((D+1 : Nat) : ℝ)
            ((n+excess p D : Nat) : ℝ) x ((a p D n).eval x)
              ((b p D n).eval x) ((c p D n).eval x) ((a p D n).derivative.eval x) := by
  have hU := source_values_U p D n hD hdegree θ hs
  calc
    _ = ((((n+excess p D : Nat) : ℝ)*deriv
          (realF (2*(p : ℝ)-((D+1 : Nat) : ℝ)) (D+1) n) θ)^2)-
      ((((n+excess p D : Nat) : ℝ)*realF
          (2*(p : ℝ)-((D+1 : Nat) : ℝ)) (D+1) n θ)*
        (((n+excess p D : Nat) : ℝ)*deriv (deriv
          (realF (2*(p : ℝ)-((D+1 : Nat) : ℝ)) (D+1) n)) θ)) := by
      unfold realLag
      ring
    _ = ((-1 : ℝ)^((D+1)+n/2))^2*((Real.sin θ)^(D+1))^2*
        (((angleVectorField (D+1) (upoly p D n)).eval x)^2-
          (upoly p D n).eval x*
            (angleVectorField (D+1) (angleVectorField (D+1) (upoly p D n))).eval x) := by
      rw [hU.2.1, hU.1, hU.2.2]
      unfold realAngle
      rw [hx]
      ring
    _ = ((Real.sin θ)^(D+1))^2*(1+x^2)*
        ((1+x^2)*(((upoly p D n).derivative.eval x)^2-
          (upoly p D n).eval x*(upoly p D n).derivative.derivative.eval x)-
          2*x*(upoly p D n).eval x*(upoly p D n).derivative.eval x+
            ((D+1 : Nat) : ℝ)*((upoly p D n).eval x)^2) := by
      rw [phase_square, angleVectorField_laguerre_algebra]
      ring
    _ = _ := by
      rw [upoly_second_derivative p D n hD hdegree, upoly_derivative p D n hD hdegree]
      simp only [Polynomial.eval_mul, Polynomial.eval_C, eval_upoly,
        Schett.BarrierAlgebra.energy]
      ring

theorem real_excess (p D : Nat) (hdegree : D+1 ≤ 2*p) :
    (excess p D : ℝ)=2*(p : ℝ)-((D+1 : Nat) : ℝ) := by
  unfold excess
  rw [Nat.cast_sub hdegree]
  push_cast
  ring

/-- The actual angular source proves S nonnegative on the entire real axis. -/
theorem sourceS_nonneg (p D n : Nat) (hD : 1 ≤ D) (hdegree : D+1 ≤ 2*p) (x : ℝ) :
    0 ≤ sourceS p D n x := by
  obtain ⟨θ, hs, hx⟩ := chart_surjective_positive_sine x
  have he : 0 ≤ 2*(p : ℝ)-((D+1 : Nat) : ℝ) := by
    rw [← real_excess p D hdegree]
    positivity
  have hW := realW_nonneg _ he (D+1) n θ
  have hprod := mul_nonneg
    (mul_nonneg (Nat.cast_nonneg (n+excess p D)) (Nat.cast_nonneg (n+1))) hW
  rw [wronskian_source_identity p D n hD hdegree θ x (ne_of_gt hs) hx] at hprod
  have hpref : 0 < ((Real.sin θ)^(D+1))^2*(1+x^2)*((D+1 : Nat) : ℝ) := by positivity
  exact nonneg_of_mul_nonneg_right hprod hpref

/-- The preceding actual Wronskian and its exact recurrence prove Q>=0.
The n>=1 condition is precisely what makes h-1 nonnegative, including e=0. -/
theorem sourceQ_nonneg (p D n : Nat) (hD : 1 ≤ D) (hn : 1 ≤ n)
    (hdegree : D+1 ≤ 2*p) (x : ℝ) :
    0 ≤ sourceQ p D n x := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n≠0)
  obtain ⟨θ, hs, hx⟩ := chart_surjective_positive_sine x
  have he : 0 ≤ 2*(p : ℝ)-((D+1 : Nat) : ℝ) := by
    rw [← real_excess p D hdegree]
    positivity
  have hstep := realW_step _ he (D+1) k θ
  have hprev := realW_nonneg _ he (D+1) k θ
  have hc : 0 ≤ (k : ℝ)+(2*(p : ℝ)-((D+1 : Nat) : ℝ)) :=
    add_nonneg (Nat.cast_nonneg k) he
  have hgap : 0 ≤ ((k+2 : Nat) : ℝ)*
      realW (2*(p : ℝ)-((D+1 : Nat) : ℝ)) (D+1) (k+1) θ-
        realLag (2*(p : ℝ)-((D+1 : Nat) : ℝ)) (D+1) (k+1) θ := by
    rw [hstep]
    nlinarith only [mul_nonneg hc hprev]
  have hprod := mul_nonneg (sq_nonneg (((k+1+excess p D : Nat) : ℝ))) hgap
  have hW := wronskian_source_identity p D (k+1) hD hdegree θ x (ne_of_gt hs) hx
  rw [show k+1+1=k+2 by omega] at hW
  have hLag := laguerre_source_identity p D (k+1) hD hdegree θ x (ne_of_gt hs) hx
  have hQid : (((k+1+excess p D : Nat) : ℝ))^2*
      (((k+2 : Nat) : ℝ)*realW (2*(p : ℝ)-((D+1 : Nat) : ℝ)) (D+1) (k+1) θ-
        realLag (2*(p : ℝ)-((D+1 : Nat) : ℝ)) (D+1) (k+1) θ)=
      ((Real.sin θ)^(D+1))^2*(1+x^2)*((D+1 : Nat) : ℝ)*sourceQ p D (k+1) x := by
    calc
      _ = ((k+1+excess p D : Nat) : ℝ)*
          (((k+1+excess p D : Nat) : ℝ)*((k+2 : Nat) : ℝ)*
            realW (2*(p : ℝ)-((D+1 : Nat) : ℝ)) (D+1) (k+1) θ)-
          (((k+1+excess p D : Nat) : ℝ))^2*
            realLag (2*(p : ℝ)-((D+1 : Nat) : ℝ)) (D+1) (k+1) θ := by ring
      _ = _ := by rw [hW, hLag]; dsimp [sourceQ, sourceS, Schett.BarrierAlgebra.Q]; ring
  rw [hQid] at hprod
  have hpref : 0 < ((Real.sin θ)^(D+1))^2*(1+x^2)*((D+1 : Nat) : ℝ) := by positivity
  exact nonneg_of_mul_nonneg_right hprod hpref

/-- The actual high-index finite kernel satisfies strict Turan positivity;
all angular/source-order/initial-value hypotheses have been discharged. -/
theorem actual_high_index_turan_pos (p D n : Nat) (hp : 1 ≤ p) (hD : 1 ≤ D)
    (hn : 2 ≤ n) (hdegree : D+1 ≤ 2*p) (hrange : D+1 ≤ n+p) :
    ∀x > 0, 0 < delta p D n x := by
  apply Schett.KernelSourceOrder.positive_delta_of_S_Q p D n hp hD hn hdegree hrange
  · intro x hx
    exact sourceS_nonneg p D n hD hdegree x
  · intro x hx
    exact sourceQ_nonneg p D n hD (by omega) hdegree x

end Schett.AngularBarrierInequalities
