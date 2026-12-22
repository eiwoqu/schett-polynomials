import Schett.KernelEuler

namespace Schett.KernelODE

open Schett.KernelCoefficients

/-- The exact numerator contiguity C'=D B-w B', coefficient by coefficient. -/
theorem coeffC_derivative (p D n d : Nat) :
    ((d+1 : Nat) : Int)*coeffC p D n (d+1)=
      ((D : Int)-(d : Int))*coeffB p D n d := by
  by_cases hd : d<D
  · by_cases hn : n=0
    · have hs : ¬coefficientSupport D 0 d := by
        unfold coefficientSupport
        omega
      simp [hn, coeffC, coeffB, kernelCoeff, hs]
    · have hequiv : coefficientSupport D (n-1) (d+1) ↔ coefficientSupport D n d := by
        unfold coefficientSupport
        omega
      by_cases hs : coefficientSupport D n d
      · have hsC := hequiv.mpr hs
        have hj : seriesIndex D (n-1) (d+1)=seriesIndex D n d := by
          unfold seriesIndex
          omega
        have hc := congrArg (fun z : Nat => (z : Int)) (Nat.choose_succ_right_eq D d)
        simp only [Nat.cast_mul, Nat.cast_sub (Nat.le_of_lt hd)] at hc
        have hp := congrArg (fun z : Int => z*(Nat.multichoose (p+1) (seriesIndex D n d) : Int)) hc
        simp only [coeffC, if_neg hn, coeffB, kernelCoeff, if_pos hs, if_pos hsC, hj]
        nlinarith only [hp]
      · have hsC : ¬coefficientSupport D (n-1) (d+1) := fun h => hs (hequiv.mp h)
        simp [coeffC, hn, coeffB, kernelCoeff, hs, hsC]
  · have hC : coeffC p D n (d+1)=0 := by
      have hz := kernelCoeff_above_degree (p+1) D (n-1) (d+1) (by omega)
      simp [coeffC, hz]
    by_cases heq : d=D
    · subst d
      simp [hC]
    · have hz := kernelCoeff_above_degree (p+1) D n d (by omega)
      simp [hC, coeffB, hz]

/-- Weight raising differs by a two-step series shift; this is the second
exact numerator contiguity B'-A'=D C-w C', coefficient by coefficient. -/
theorem coeffB_sub_A_derivative (p D n d : Nat) :
    ((d+1 : Nat) : Int)*(coeffB p D n (d+1)-coeffA p D n (d+1))=
      ((D : Int)-(d : Int))*coeffC p D n d := by
  by_cases hd : d<D
  · by_cases hs : coefficientSupport D n (d+1)
    · have hsupport := (support_equation D n (d+1) hs).2
      cases hjA : seriesIndex D n (d+1) with
      | zero =>
        have hC : coeffC p D n d=0 := by
          by_cases hn : n=0
          · simp [coeffC, hn]
          · have hsC : ¬coefficientSupport D (n-1) d := by
              unfold coefficientSupport
              omega
            simp [coeffC, hn, kernelCoeff, hsC]
        simp [coeffB, coeffA, kernelCoeff, hs, hjA, hC]
      | succ j =>
        have hn : n≠0 := by omega
        have hsC : coefficientSupport D (n-1) d := by
          unfold coefficientSupport
          unfold seriesIndex at hjA
          omega
        have hjC : seriesIndex D (n-1) d=j := by
          unfold seriesIndex at *
          omega
        have hw := congrArg (fun z : Nat => (z : Int)) (Nat.multichoose_succ_succ p j)
        simp only [Nat.cast_add] at hw
        have hc := congrArg (fun z : Nat => (z : Int)) (Nat.choose_succ_right_eq D d)
        simp only [Nat.cast_mul, Nat.cast_sub (Nat.le_of_lt hd)] at hc
        have hp := congrArg (fun z : Int => z*(Nat.multichoose (p+1) j : Int)) hc
        have hweight := congrArg (fun z : Int => ((d+1 : Nat) : Int)*(D.choose (d+1) : Int)*z) hw
        simp only [coeffB, coeffA, coeffC, if_neg hn, kernelCoeff,
          if_pos hs, if_pos hsC, hjA, hjC]
        nlinarith only [hp, hweight]
    · have hC : coeffC p D n d=0 := by
        by_cases hn : n=0
        · simp [coeffC, hn]
        · have hsC : ¬coefficientSupport D (n-1) d := by
            unfold coefficientSupport at *
            omega
          simp [coeffC, hn, kernelCoeff, hsC]
      simp [coeffB, coeffA, kernelCoeff, hs, hC]
  · have hB := kernelCoeff_above_degree (p+1) D n (d+1) (by omega)
    have hA := kernelCoeff_above_degree p D n (d+1) (by omega)
    by_cases heq : d=D
    · subst d
      simp [coeffB, coeffA, hB, hA]
    · have hC : coeffC p D n d=0 := by
        have hz := kernelCoeff_above_degree (p+1) D (n-1) d (by omega)
        simp [coeffC, hz]
      simp [coeffB, coeffA, hB, hA, hC]


/-- The shifted C derivative carries the negative of the A/B phase. -/
theorem cRotationSign_succ (D n d : Nat) :
    cRotationSign D n (d+1) = -rotationSign D n d := by
  unfold cRotationSign rotationSign
  have heq : rotationDegree D n+1-(d+1)=rotationDegree D n-d := by omega
  rw [heq, pow_succ]
  ring

/-- Exact rotated numerator relation c'=x b'-D b. -/
theorem rotatedCoeffC_derivative (p D n d : Nat) :
    ((d+1 : Nat) : Int)*rotatedCoeffC p D n (d+1)=
      ((d : Int)-(D : Int))*rotatedCoeffB p D n d := by
  have h := congrArg (fun z : Int => -rotationSign D n d*z) (coeffC_derivative p D n d)
  simp only [Nat.cast_add, Nat.cast_one] at h
  dsimp [rotatedCoeffC, rotatedCoeffB]
  rw [cRotationSign_succ]
  nlinarith only [h]

/-- Exact second rotated numerator contiguity, including its support boundary. -/
theorem rotatedCoeffB_sub_A_derivative (p D n d : Nat) :
    ((d+1 : Nat) : Int)*(rotatedCoeffB p D n (d+1)-rotatedCoeffA p D n (d+1))=
      ((D : Int)-(d : Int))*rotatedCoeffC p D n d := by
  have h := congrArg (fun z : Int => rotationSign D n (d+1)*z)
    (coeffB_sub_A_derivative p D n d)
  simp only [Nat.cast_add, Nat.cast_one] at h
  by_cases hz : ((D : Int)-(d : Int))*coeffC p D n d=0
  · rw [hz] at h
    have hz' := congrArg (fun z : Int => cRotationSign D n d*z) hz
    dsimp [rotatedCoeffB, rotatedCoeffA, rotatedCoeffC]
    nlinarith only [h, hz']
  · have hC : coeffC p D n d≠0 := by
      intro hc
      simp [hc] at hz
    have hn : n≠0 := by
      intro hn
      simp [coeffC, hn] at hC
    have hsC : coefficientSupport D (n-1) d := by
      by_contra hs
      simp [coeffC, hn, kernelCoeff, hs] at hC
    have hdne : d≠D := by
      intro hd
      subst d
      simp at hz
    have hd : d<D := by have hh := hsC.1; omega
    have hN := support_c_rotation_equation D n d (by omega) hn hsC
    have hexp : ((rotationDegree D n+1-d)/2)+1=
        ((rotationDegree D n-(d+1))/2)+2 := by
      unfold rotationDegree at *
      omega
    have hsign : cRotationSign D n d=rotationSign D n (d+1) := by
      unfold cRotationSign rotationSign
      rw [hexp, pow_add]
      simp
    dsimp [rotatedCoeffB, rotatedCoeffA, rotatedCoeffC]
    rw [hsign]
    nlinarith only [h]

open Polynomial
open Schett.KernelEuler

variable {R : Type*} [CommRing R]

/-- Standard polynomial form of C'=D B-w B'. -/
theorem Ckernel_derivative (p D n : Nat) :
    (Ckernel (R:=R) p D n).derivative=
      Polynomial.C (D : R)*B p D n-X*(B p D n).derivative := by
  ext d
  simp only [Polynomial.coeff_derivative, coeff_Ckernel, Polynomial.coeff_sub,
    Polynomial.coeff_C_mul, coeff_B, coeff_X_derivative]
  have hr := congrArg (fun z : Int => (z : R)) (coeffC_derivative p D n d)
  push_cast at hr
  simpa only [sub_mul, mul_comm, Nat.cast_add, Nat.cast_one] using hr

/-- Standard polynomial form of B'-A'=D C-w C'. -/
theorem B_sub_A_derivative (p D n : Nat) :
    (B (R:=R) p D n).derivative-(A p D n).derivative=
      Polynomial.C (D : R)*Ckernel p D n-X*(Ckernel p D n).derivative := by
  ext d
  simp only [Polynomial.coeff_sub, Polynomial.coeff_derivative, coeff_B, coeff_A,
    Polynomial.coeff_C_mul, coeff_Ckernel, coeff_X_derivative]
  have hr := congrArg (fun z : Int => (z : R)) (coeffB_sub_A_derivative p D n d)
  push_cast at hr
  simpa only [sub_mul, mul_sub, mul_comm, Nat.cast_add, Nat.cast_one] using hr

/-- Standard polynomial form of the first rotated numerator contiguity. -/
theorem c_derivative (p D n : Nat) :
    (c (R:=R) p D n).derivative=
      X*(b p D n).derivative-Polynomial.C (D : R)*b p D n := by
  ext d
  simp only [Polynomial.coeff_derivative, coeff_c, Polynomial.coeff_sub,
    Polynomial.coeff_C_mul, coeff_b, coeff_X_derivative]
  have hr := congrArg (fun z : Int => (z : R)) (rotatedCoeffC_derivative p D n d)
  push_cast at hr
  simpa only [sub_mul, mul_comm, Nat.cast_add, Nat.cast_one] using hr

/-- Standard polynomial form of the second rotated numerator contiguity. -/
theorem b_sub_a_derivative (p D n : Nat) :
    (b (R:=R) p D n).derivative-(a p D n).derivative=
      Polynomial.C (D : R)*c p D n-X*(c p D n).derivative := by
  ext d
  simp only [Polynomial.coeff_sub, Polynomial.coeff_derivative, coeff_b, coeff_a,
    Polynomial.coeff_C_mul, coeff_c, coeff_X_derivative]
  have hr := congrArg (fun z : Int => (z : R)) (rotatedCoeffB_sub_A_derivative p D n d)
  push_cast at hr
  simpa only [sub_mul, mul_sub, mul_comm, Nat.cast_add, Nat.cast_one] using hr

/-- All-parameter unrotated B ODE, from the explicit finite coefficients. -/
theorem unrotated_B_ode (p D n : Nat) :
    X*(1-X^2)*(B (R:=R) p D n).derivative=
      -Polynomial.C (((2*p : Nat) : R)+(n : R)-(D : R))*A p D n+
      (Polynomial.C ((2*p : Nat) : R)-Polynomial.C (D : R)*X^2)*B p D n+
      Polynomial.C (D : R)*X*Ckernel p D n := by
  have hC := Ckernel_derivative (R:=R) p D n
  have hdiff := B_sub_A_derivative (R:=R) p D n
  have hA : (A (R:=R) p D n).derivative=
      (B p D n).derivative-Polynomial.C (D : R)*Ckernel p D n+
      X*(Ckernel p D n).derivative := by
    calc
      (A (R:=R) p D n).derivative=(B p D n).derivative-
          ((B p D n).derivative-(A p D n).derivative) := by ring
      _=_ := by rw [hdiff]; ring
  calc
    X*(1-X^2)*(B (R:=R) p D n).derivative=
        X*(A p D n).derivative+Polynomial.C (D : R)*X*Ckernel p D n-
        Polynomial.C (D : R)*X^2*B p D n := by rw [hA, hC]; ring
    _=_ := by rw [kernel_euler]; ring

/-- All-parameter unrotated C ODE. Ring subtraction keeps every boundary. -/
theorem unrotated_C_ode (p D n : Nat) :
    (1-X^2)*(Ckernel (R:=R) p D n).derivative=
      Polynomial.C (((2*p : Nat) : R)+(n : R)-(D : R))*A p D n-
      Polynomial.C (((2*p : Nat) : R)-(D : R))*B p D n-
      Polynomial.C (D : R)*X*Ckernel p D n := by
  calc
    (1-X^2)*(Ckernel (R:=R) p D n).derivative=
        Polynomial.C (D : R)*(1-X^2)*B p D n-
        X*(1-X^2)*(B p D n).derivative := by rw [Ckernel_derivative]; ring
    _=_ := by rw [unrotated_B_ode]; simp only [map_sub]; ring

/-- The second manuscript ODE, after multiplication by x. -/
theorem rotated_b_ode (p D n : Nat) :
    X*(1+X^2)*(b (R:=R) p D n).derivative=
      -Polynomial.C (((2*p : Nat) : R)+(n : R)-(D : R))*a p D n+
      (Polynomial.C ((2*p : Nat) : R)+Polynomial.C (D : R)*X^2)*b p D n+
      Polynomial.C (D : R)*X*c p D n := by
  have hC := c_derivative (R:=R) p D n
  have hdiff := b_sub_a_derivative (R:=R) p D n
  have hA : (a (R:=R) p D n).derivative=
      (b p D n).derivative-Polynomial.C (D : R)*c p D n+
      X*(c p D n).derivative := by
    calc
      (a (R:=R) p D n).derivative=(b p D n).derivative-
          ((b p D n).derivative-(a p D n).derivative) := by ring
      _=_ := by rw [hdiff]; ring
  calc
    X*(1+X^2)*(b (R:=R) p D n).derivative=
        X*(a p D n).derivative+Polynomial.C (D : R)*X*c p D n+
        Polynomial.C (D : R)*X^2*b p D n := by rw [hA, hC]; ring
    _=_ := by rw [rotated_kernel_euler]; ring

/-- The third manuscript ODE, without division or an index restriction. -/
theorem rotated_c_ode (p D n : Nat) :
    (1+X^2)*(c (R:=R) p D n).derivative=
      -Polynomial.C (((2*p : Nat) : R)+(n : R)-(D : R))*a p D n+
      Polynomial.C (((2*p : Nat) : R)-(D : R))*b p D n+
      Polynomial.C (D : R)*X*c p D n := by
  calc
    (1+X^2)*(c (R:=R) p D n).derivative=
        X*(1+X^2)*(b p D n).derivative-
        Polynomial.C (D : R)*(1+X^2)*b p D n := by rw [c_derivative]; ring
    _=_ := by rw [rotated_b_ode]; simp only [map_sub]; ring

/-- Pointwise second ODE, retaining x for the positive half-line. -/
theorem rotated_b_ode_eval (p D n : Nat) (x : R) :
    x*(1+x^2)*(b (R:=R) p D n).derivative.eval x=
      -(((2*p : Nat) : R)+(n : R)-(D : R))*(a p D n).eval x+
      (((2*p : Nat) : R)+(D : R)*x^2)*(b p D n).eval x+
      (D : R)*x*(c p D n).eval x := by
  have h := congrArg (fun P : R[X] => P.eval x) (rotated_b_ode (R:=R) p D n)
  simpa using h

/-- Pointwise third ODE, including n=0 and D=0. -/
theorem rotated_c_ode_eval (p D n : Nat) (x : R) :
    (1+x^2)*(c (R:=R) p D n).derivative.eval x=
      -(((2*p : Nat) : R)+(n : R)-(D : R))*(a p D n).eval x+
      (((2*p : Nat) : R)-(D : R))*(b p D n).eval x+
      (D : R)*x*(c p D n).eval x := by
  have h := congrArg (fun P : R[X] => P.eval x) (rotated_c_ode (R:=R) p D n)
  simpa using h

/-- The three exact equations (1), in the manuscript's natural parameters.
The b equation is multiplied by x; division is therefore unnecessary. -/
theorem rotated_kernel_odes_natural_parameters (p D n : Nat)
    (hdegree : D+1≤2*p) (x : R) :
    let e := 2*p-(D+1)
    x*(a (R:=R) p D n).derivative.eval x=
      ((2*p : Nat) : R)*(b p D n).eval x-
      ((n+e+1 : Nat) : R)*(a p D n).eval x ∧
    x*(1+x^2)*(b (R:=R) p D n).derivative.eval x=
      -((n+e+1 : Nat) : R)*(a p D n).eval x+
      (((2*p : Nat) : R)+(D : R)*x^2)*(b p D n).eval x+
      (D : R)*x*(c p D n).eval x ∧
    (1+x^2)*(c (R:=R) p D n).derivative.eval x=
      -((n+e+1 : Nat) : R)*(a p D n).eval x+
      ((e+1 : Nat) : R)*(b p D n).eval x+
      (D : R)*x*(c p D n).eval x := by
  dsimp
  have hbeta : ((n+(2*p-(D+1))+1 : Nat) : R)=
      ((2*p : Nat) : R)+(n : R)-(D : R) := by
    rw [Nat.cast_add, Nat.cast_add, Nat.cast_sub hdegree]
    push_cast
    ring
  have he : ((2*p-(D+1)+1 : Nat) : R)=((2*p : Nat) : R)-(D : R) := by
    rw [Nat.cast_add, Nat.cast_sub hdegree]
    push_cast
    ring
  refine ⟨rotated_kernel_euler_natural_parameters p D n hdegree x, ?_, ?_⟩
  · rw [hbeta]
    exact rotated_b_ode_eval p D n x
  · rw [hbeta, he]
    exact rotated_c_ode_eval p D n x

end Schett.KernelODE
