import Schett.KernelIndexRecurrence

/-! Exact degree-raising coefficient identities for the actual finite kernel. -/

namespace Schett.KernelDegreeContiguity

open Polynomial Schett.KernelCoefficients Schett.KernelEuler
open Schett.KernelIndexRecurrence

theorem derivative_coeff (p D n d : ℕ) :
    kernelCoeff p (D+1) n (d+1)*((d+1:ℕ):ℤ)=
      ((D+1:ℕ):ℤ)*kernelCoeff p D n d := by
  have heq : coefficientSupport (D+1) n (d+1) ↔ coefficientSupport D n d := by
    unfold coefficientSupport
    omega
  by_cases hs : coefficientSupport D n d
  · have hj : seriesIndex (D+1) n (d+1)=seriesIndex D n d := by
      unfold seriesIndex
      omega
    rw [kernelCoeff, if_pos (heq.mpr hs), kernelCoeff, if_pos hs, hj]
    have hchoose := congrArg (fun t : ℕ => (t:ℤ)) (Nat.add_one_mul_choose_eq D d)
    push_cast at hchoose ⊢
    linear_combination -(Nat.multichoose p (seriesIndex D n d):ℤ)*hchoose
  · simp [kernelCoeff, hs, not_congr heq |>.mpr hs]

theorem degree_succ_coeff_zero (p D n : ℕ) :
    kernelCoeff p (D+1) n 0 = if n=0 then 0 else kernelCoeff p D (n-1) 0 := by
  by_cases hn : n=0
  · subst n
    simp [kernelCoeff, coefficientSupport]
  · have heq : coefficientSupport (D+1) n 0 ↔ coefficientSupport D (n-1) 0 := by
      unfold coefficientSupport
      omega
    have hj : seriesIndex (D+1) n 0=seriesIndex D (n-1) 0 := by unfold seriesIndex; omega
    simp [kernelCoeff, hn, heq, hj]

theorem degree_succ_coeff_succ (p D n d : ℕ) :
    kernelCoeff p (D+1) n (d+1)=kernelCoeff p D n d+
      (if n=0 then 0 else kernelCoeff p D (n-1) (d+1)) := by
  by_cases hs : coefficientSupport (D+1) n (d+1)
  · let j := seriesIndex (D+1) n (d+1)
    have hd := hs.1
    have heq : n+(d+1)=(D+1)+2*j := by
      have := (support_equation (D+1) n (d+1) hs).2
      dsimp [j]
      omega
    rw [kernelCoeff_of_index p (D+1) n (d+1) j heq,
      kernelCoeff_of_index p D n d j (by omega)]
    by_cases hn : n=0
    · have hd : d=D := by omega
      have hj : j=0 := by omega
      simp [hn,hd,hj]
    · rw [if_neg hn, kernelCoeff_of_index p D (n-1) (d+1) j (by omega),
        Nat.choose_succ_succ']
      push_cast
      ring
  · have h0 : ¬coefficientSupport D n d := by unfold coefficientSupport at *; omega
    have h1 : n≠0 → ¬coefficientSupport D (n-1) (d+1) := by
      intro hn
      unfold coefficientSupport at *
      omega
    by_cases hn : n=0
    · simp only [kernelCoeff, if_neg hs, if_neg h0, if_pos hn, add_zero]
    · simp [kernelCoeff,hs,h0,hn,h1 hn]

variable {R : Type*} [CommRing R]

theorem derivative_degree_succ (p D n : ℕ) :
    (A (R:=R) p (D+1) n).derivative=C ((D+1:ℕ):R)*A p D n := by
  ext d
  simp only [Polynomial.coeff_derivative, Polynomial.coeff_C_mul, coeff_A, coeffA]
  have h := congrArg (fun t : ℤ => (t:R)) (derivative_coeff p D n d)
  push_cast at h ⊢
  exact h

theorem B_degree_succ (p D n : ℕ) :
    B (R:=R) p (D+1) n=X*B p D n+Ckernel p D n := by
  ext d
  rw [Polynomial.coeff_add,coeff_B,coeff_Ckernel]
  cases d with
  | zero =>
    rw [Polynomial.coeff_X_mul_zero, zero_add]
    simpa [coeffB,coeffC] using congrArg (fun t : ℤ => (t:R)) (degree_succ_coeff_zero (p+1) D n)
  | succ d =>
    rw [Polynomial.coeff_X_mul, coeff_B]
    simpa [coeffB,coeffC] using congrArg (fun t : ℤ => (t:R)) (degree_succ_coeff_succ (p+1) D n d)

theorem degree_succ_U (p D n : ℕ) :
    C (((n:ℕ):R)+((2*p:ℕ):R)-((D+1:ℕ):R))*A p (D+1) n =
      C ((2*p:ℕ):R)*(X*B p D n+Ckernel p D n)-
        C ((D+1:ℕ):R)*X*A p D n := by
  have he := kernel_euler (R:=R) p (D+1) n
  rw [derivative_degree_succ, B_degree_succ] at he
  simp only [map_add, map_sub] at he ⊢
  linear_combination he

end Schett.KernelDegreeContiguity
