import Schett.KernelCoefficients
import Mathlib.Algebra.Polynomial.Derivative

/-!
Actual finite polynomials with the coefficient-extraction convention specified
in KernelCoefficients. The Euler identity is proved from those coefficients;
it is not a definition of any source polynomial or derivative.
-/
namespace Schett.KernelEuler

open Polynomial
open Schett.KernelCoefficients

variable {R : Type*} [CommRing R]

/-- A standard finite polynomial, with no analytic or differential condition. -/
noncomputable def finitePolynomial (D : Nat) (f : Nat → R) : R[X] :=
  ∑ d ∈ Finset.range (D+1), Polynomial.monomial d (f d)

@[simp] theorem coeff_finitePolynomial (D d : Nat) (f : Nat → R) :
    (finitePolynomial D f).coeff d=if d≤D then f d else 0 := by
  classical
  simp [finitePolynomial, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial,
    Finset.mem_range, Nat.lt_succ_iff]

/-- Actual unrotated source polynomials, over any commutative ring; in
particular these definitions specialize directly to real coefficients. -/
noncomputable def A (p D n : Nat) : R[X] := finitePolynomial D (fun d => (coeffA p D n d : R))
noncomputable def B (p D n : Nat) : R[X] := finitePolynomial D (fun d => (coeffB p D n d : R))
noncomputable def Ckernel (p D n : Nat) : R[X] := finitePolynomial D (fun d => (coeffC p D n d : R))

/-- Actual real rotations, specified by their integer coefficients. -/
noncomputable def a (p D n : Nat) : R[X] := finitePolynomial D (fun d => (rotatedCoeffA p D n d : R))
noncomputable def b (p D n : Nat) : R[X] := finitePolynomial D (fun d => (rotatedCoeffB p D n d : R))
noncomputable def c (p D n : Nat) : R[X] := finitePolynomial D (fun d => (rotatedCoeffC p D n d : R))

@[simp] theorem coeff_A (p D n d : Nat) : (A (R:=R) p D n).coeff d=(coeffA p D n d : R) := by
  by_cases hd : d≤D
  · simp [A, hd]
  · have hz := kernelCoeff_above_degree p D n d (by omega)
    simp [A, hd, coeffA, hz]

@[simp] theorem coeff_B (p D n d : Nat) : (B (R:=R) p D n).coeff d=(coeffB p D n d : R) := by
  exact coeff_A (R:=R) (p+1) D n d

@[simp] theorem coeff_Ckernel (p D n d : Nat) :
    (Ckernel (R:=R) p D n).coeff d=(coeffC p D n d : R) := by
  by_cases hd : d≤D
  · simp [Ckernel, hd]
  · have hz := kernelCoeff_above_degree (p+1) D (n-1) d (by omega)
    simp [Ckernel, hd, coeffC, hz]

@[simp] theorem coeff_a (p D n d : Nat) : (a (R:=R) p D n).coeff d=(rotatedCoeffA p D n d : R) := by
  by_cases hd : d≤D
  · simp [a, hd]
  · have hz := kernelCoeff_above_degree p D n d (by omega)
    simp [a, hd, rotatedCoeffA, coeffA, hz]

@[simp] theorem coeff_b (p D n d : Nat) : (b (R:=R) p D n).coeff d=(rotatedCoeffB p D n d : R) := by
  exact coeff_a (R:=R) (p+1) D n d

@[simp] theorem coeff_c (p D n d : Nat) :
    (c (R:=R) p D n).coeff d=(rotatedCoeffC p D n d : R) := by
  by_cases hd : d≤D
  · simp [c, hd]
  · have hz := kernelCoeff_above_degree (p+1) D (n-1) d (by omega)
    simp [c, hd, rotatedCoeffC, coeffC, hz]

theorem finitePolynomial_eval (D : Nat) (f : Nat → R) (x : R) :
    (finitePolynomial D f).eval x=∑ d ∈ Finset.range (D+1), f d*x^d := by
  simp only [finitePolynomial, Polynomial.eval_finsetSum, Polynomial.eval_monomial]

/-- Exact evaluated phase identity, valid in particular at i=Complex.I.
The coefficients of a are explicit integers, so this also certifies the
real-coefficient rotation without making an analytic assertion. -/
theorem a_rotation_eval (i : R) (hi : i^2=-1) (p D n : Nat) (x : R) :
    i^(rotationDegree D n)*(a (R:=R) p D n).eval x=(A p D n).eval (i*x) := by
  simp only [a, A, finitePolynomial_eval]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro d hd
  have hphase := rotatedCoeffA_phase i hi p D n d
  rw [mul_pow]
  calc
    i^(rotationDegree D n)*((rotatedCoeffA p D n d : R)*x^d)=
        (i^(rotationDegree D n)*(rotatedCoeffA p D n d : R))*x^d := by ring
    _=(coeffA p D n d : R)*(i^d*x^d) := by rw [hphase]; ring

theorem b_rotation_eval (i : R) (hi : i^2=-1) (p D n : Nat) (x : R) :
    i^(rotationDegree D n)*(b (R:=R) p D n).eval x=(B p D n).eval (i*x) := by
  exact a_rotation_eval i hi (p+1) D n x

theorem c_rotation_eval (i : R) (hi : i^2=-1) (p D n : Nat) (hD : 1≤D) (x : R) :
    i^(rotationDegree D n+1)*(c (R:=R) p D n).eval x=-(Ckernel p D n).eval (i*x) := by
  simp only [c, Ckernel, finitePolynomial_eval]
  rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro d hd
  have hphase := rotatedCoeffC_phase i hi p D n d hD
  rw [mul_pow]
  calc
    i^(rotationDegree D n+1)*((rotatedCoeffC p D n d : R)*x^d)=
        (i^(rotationDegree D n+1)*(rotatedCoeffC p D n d : R))*x^d := by ring
    _=-((coeffC p D n d : R)*(i^d*x^d)) := by rw [hphase]; ring

/-- The Euler operator is diagonal on the standard polynomial coefficients. -/
theorem coeff_X_derivative (P : R[X]) (d : Nat) :
    (X*P.derivative).coeff d=(d : R)*P.coeff d := by
  cases d with
  | zero => simp
  | succ d => simp [Polynomial.coeff_X_mul, Polynomial.coeff_derivative, mul_comm]

/-- Lift a coefficient identity to an ordinary polynomial derivative identity. -/
theorem finitePolynomial_euler (D : Nat) (f g : Nat → R) (M beta : R)
    (hcoeff : ∀ d, M*g d=(beta+(d : R))*f d) :
    X*(finitePolynomial D f).derivative =
      Polynomial.C M*finitePolynomial D g-Polynomial.C beta*finitePolynomial D f := by
  ext d
  simp only [coeff_X_derivative, Polynomial.coeff_sub, Polynomial.coeff_C_mul,
    coeff_finitePolynomial]
  by_cases hd : d≤D
  · simp only [if_pos hd]
    rw [hcoeff]
    ring
  · simp only [if_neg hd, mul_zero, sub_self]

/-- All-parameter unrotated Euler identity, with honest ring subtraction in
beta=2p+n-D. No p,D,n positivity or degree-range hypothesis is required. -/
theorem kernel_euler (p D n : Nat) :
    X*(A (R:=R) p D n).derivative =
      Polynomial.C ((2*p : Nat) : R)*B p D n-
      Polynomial.C (((2*p : Nat) : R)+(n : R)-(D : R))*A p D n := by
  apply finitePolynomial_euler
  intro d
  have hi := kernelCoeff_euler p D n d
  have hr := congrArg (fun z : Int => (z : R)) hi
  push_cast at hr
  simpa only [coeffA, coeffB, Nat.cast_mul, Nat.cast_ofNat] using hr

/-- The exact common real phase gives the same standard polynomial ODE. -/
theorem rotated_kernel_euler (p D n : Nat) :
    X*(a (R:=R) p D n).derivative =
      Polynomial.C ((2*p : Nat) : R)*b p D n-
      Polynomial.C (((2*p : Nat) : R)+(n : R)-(D : R))*a p D n := by
  apply finitePolynomial_euler
  intro d
  have hi := rotatedCoeff_euler p D n d
  have hr := congrArg (fun z : Int => (z : R)) hi
  push_cast at hr
  simpa only [Nat.cast_mul, Nat.cast_ofNat] using hr

/-- Pointwise first ODE, evaluating the actual polynomial derivative. -/
theorem rotated_kernel_euler_eval (p D n : Nat) (x : R) :
    x*(a (R:=R) p D n).derivative.eval x =
      ((2*p : Nat) : R)*(b p D n).eval x-
      (((2*p : Nat) : R)+(n : R)-(D : R))*(a p D n).eval x := by
  have h := congrArg (fun P : R[X] => P.eval x) (rotated_kernel_euler (R:=R) p D n)
  simpa using h

/-- Parameterized manuscript form x a'=M b-(h+1)a. The defining parameter
relation is an ordinary scalar equality, not an ODE assumption. -/
theorem rotated_kernel_euler_parameters (p D n : Nat) (M h x : R)
    (hM : M=((2*p : Nat) : R))
    (hh : h+1=((2*p : Nat) : R)+(n : R)-(D : R)) :
    x*(a (R:=R) p D n).derivative.eval x =
      M*(b p D n).eval x-(h+1)*(a p D n).eval x := by
  rw [hM, hh]
  exact rotated_kernel_euler_eval p D n x

/-- The manuscript's natural parameters e=2p-(D+1), h=n+e give the
first ODE automatically on their stated degree domain. -/
theorem rotated_kernel_euler_natural_parameters (p D n : Nat)
    (hdegree : D+1≤2*p) (x : R) :
    x*(a (R:=R) p D n).derivative.eval x =
      ((2*p : Nat) : R)*(b p D n).eval x-
      ((n+(2*p-(D+1))+1 : Nat) : R)*(a p D n).eval x := by
  have hbeta : ((n+(2*p-(D+1))+1 : Nat) : R)=
      ((2*p : Nat) : R)+(n : R)-(D : R) := by
    rw [Nat.cast_add, Nat.cast_add, Nat.cast_sub hdegree]
    push_cast
    ring
  rw [hbeta]
  exact rotated_kernel_euler_eval p D n x

end Schett.KernelEuler
