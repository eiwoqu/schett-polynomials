import Schett.KernelEuler
import Schett.FiniteDifferentialTransfer

/-! The actual coefficient kernel satisfies the Meixner index recurrence.
The recurrence is derived from binomial coefficients, not used to define A. -/

namespace Schett.KernelIndexRecurrence

open Polynomial Schett.KernelCoefficients Schett.KernelEuler
open Schett.FiniteDifferentialTransfer

theorem multichoose_next (p j : ℕ) :
    (j+1)*Nat.multichoose p (j+1) = (p+j)*Nat.multichoose p j := by
  cases p with
  | zero => cases j <;> simp
  | succ p =>
      have h := Nat.add_one_mul_choose_eq (p+j) j
      simp only [Nat.multichoose_eq]
      rw [show p+1+(j+1)-1=p+j+1 by omega, show p+1+j-1=p+j by omega]
      simpa only [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm, Nat.mul_comm] using h.symm

theorem kernelCoeff_of_index (p D n d j : ℕ) (heq : n+d=D+2*j) :
    kernelCoeff p D n d = (D.choose d : ℤ)*(Nat.multichoose p j : ℤ) := by
  by_cases hd : d ≤ D
  · have hs : coefficientSupport D n d := by unfold coefficientSupport; omega
    have hj : seriesIndex D n d = j := by unfold seriesIndex; omega
    simp [kernelCoeff, hs, hj]
  · have hz := kernelCoeff_above_degree p D n d (by omega)
    simp [hz, Nat.choose_eq_zero_of_lt (by omega : D < d)]

theorem coeff_recurrence_succ (p D n k : ℕ) :
    ((n+2 : ℕ) : ℤ)*kernelCoeff p D (n+2) (k+1) =
      ((k+2 : ℕ) : ℤ)*kernelCoeff p D (n+1) (k+2) +
      ((D : ℤ)-(k : ℤ))*kernelCoeff p D (n+1) k +
      (2*(p : ℤ)-(D : ℤ)+(n : ℤ))*kernelCoeff p D n (k+1) := by
  by_cases hd : k+1 ≤ D
  · have hc1 := congrArg (fun v : ℕ => (v : ℤ)) (Nat.choose_succ_right_eq D (k+1))
    have hc2 := congrArg (fun v : ℕ => (v : ℤ)) (Nat.choose_succ_right_eq D k)
    simp only [Nat.cast_mul, Nat.cast_sub hd, Nat.cast_sub (by omega : k ≤ D),
      Nat.cast_add, Nat.cast_one] at hc1 hc2
    by_cases hs : coefficientSupport D (n+2) (k+1)
    · obtain ⟨_, hne⟩ := support_equation D (n+2) (k+1) hs
      have heq : n+2+(k+1)=D+2*seriesIndex D (n+2) (k+1) := by omega
      cases hj : seriesIndex D (n+2) (k+1) with
      | zero =>
          have hz0 : ¬coefficientSupport D (n+1) k := by unfold coefficientSupport; omega
          have hz1 : ¬coefficientSupport D n (k+1) := by unfold coefficientSupport; omega
          rw [kernelCoeff_of_index p D (n+2) (k+1) 0 (by omega),
            kernelCoeff_of_index p D (n+1) (k+2) 0 (by omega)]
          simp only [kernelCoeff_of_not_support p D (n+1) k hz0,
            kernelCoeff_of_not_support p D n (k+1) hz1, Nat.multichoose_zero_right,
            Nat.cast_one, mul_one, mul_zero, add_zero, Nat.cast_add, Nat.cast_ofNat]
          have hni : (n : ℤ)+2=(D : ℤ)-(k : ℤ)-1 := by omega
          nlinarith only [hc1, hni]
      | succ j =>
          rw [kernelCoeff_of_index p D (n+2) (k+1) (j+1) (by omega),
            kernelCoeff_of_index p D (n+1) (k+2) (j+1) (by omega),
            kernelCoeff_of_index p D (n+1) k j (by omega),
            kernelCoeff_of_index p D n (k+1) j (by omega)]
          have hm := congrArg (fun v : ℕ => (v : ℤ)) (multichoose_next p j)
          simp only [Nat.cast_mul, Nat.cast_add, Nat.cast_one] at hm
          have h1 := congrArg (fun v : ℤ => v*(Nat.multichoose p (j+1) : ℤ)) hc1
          have h2 := congrArg (fun v : ℤ => v*(Nat.multichoose p j : ℤ)) hc2
          have h3 := congrArg (fun v : ℤ => v*(D.choose (k+1) : ℤ)) hm
          have hni : (n : ℤ)+2+(k : ℤ)+1=(D : ℤ)+2*((j : ℤ)+1) := by omega
          have hnCast : (n : ℤ)=(D : ℤ)-(k : ℤ)+2*(j : ℤ)-1 := by omega
          rw [show k+1+1=k+2 by omega] at h1
          push_cast
          rw [hnCast]
          nlinarith only [h1, h2, h3]
    · have h0 : ¬coefficientSupport D (n+1) (k+2) := by unfold coefficientSupport at *; omega
      have h1 : ¬coefficientSupport D (n+1) k := by unfold coefficientSupport at *; omega
      have h2 : ¬coefficientSupport D n (k+1) := by unfold coefficientSupport at *; omega
      simp [kernelCoeff, hs, h0, h1, h2]
  · have h0 := kernelCoeff_above_degree p D (n+2) (k+1) (by omega)
    have h1 := kernelCoeff_above_degree p D (n+1) (k+2) (by omega)
    have h2 := kernelCoeff_above_degree p D n (k+1) (by omega)
    rcases eq_or_lt_of_le (show D ≤ k by omega) with heq | hlt
    · rw [h0, h1, h2]
      simp [heq]
    · have h3 := kernelCoeff_above_degree p D (n+1) k hlt
      simp [h0, h1, h2, h3]

theorem coeff_recurrence_zero (p D n : ℕ) :
    ((n+2 : ℕ) : ℤ)*kernelCoeff p D (n+2) 0 =
      kernelCoeff p D (n+1) 1 +
      (2*(p : ℤ)-(D : ℤ)+(n : ℤ))*kernelCoeff p D n 0 := by
  by_cases hs : coefficientSupport D (n+2) 0
  · have heq : n+2=D+2*seriesIndex D (n+2) 0 := by
      have := support_equation D (n+2) 0 hs
      omega
    cases hj : seriesIndex D (n+2) 0 with
    | zero =>
        have hn : n+2=D := by omega
        have hz : ¬coefficientSupport D n 0 := by unfold coefficientSupport; omega
        rw [kernelCoeff_of_index p D (n+2) 0 0 (by omega),
          kernelCoeff_of_index p D (n+1) 1 0 (by omega),
          kernelCoeff_of_not_support p D n 0 hz]
        simp [hn]
    | succ j =>
        rw [kernelCoeff_of_index p D (n+2) 0 (j+1) (by omega),
          kernelCoeff_of_index p D (n+1) 1 (j+1) (by omega),
          kernelCoeff_of_index p D n 0 j (by omega)]
        have hm := congrArg (fun v : ℕ => (v : ℤ)) (multichoose_next p j)
        simp only [Nat.cast_mul, Nat.cast_add, Nat.cast_one] at hm
        have hnCast : (n : ℤ)=(D : ℤ)+2*(j : ℤ) := by omega
        simp only [Nat.choose_zero_right, Nat.choose_one_right, Nat.cast_one, one_mul,
          Nat.cast_add, Nat.cast_ofNat]
        rw [hnCast]
        nlinarith only [hm]
  · have h0 : ¬coefficientSupport D (n+1) 1 := by unfold coefficientSupport at *; omega
    have h1 : ¬coefficientSupport D n 0 := by unfold coefficientSupport at *; omega
    simp [kernelCoeff, hs, h0, h1]

/-- The index recurrence for the coefficient-defined finite kernel. -/
theorem kernel_index_recurrence (p D n : ℕ) :
    C ((n+2 : ℕ) : ℂ)*A p D (n+2) = vectorField D (A p D (n+1)) +
      C (2*(p : ℂ)-(D : ℂ)+(n : ℂ))*A p D n := by
  ext d
  rw [vectorField_eq, Polynomial.coeff_C_mul, Polynomial.coeff_add,
    Polynomial.coeff_add, Polynomial.coeff_C_mul]
  cases d with
  | zero =>
      simp only [Polynomial.coeff_X_mul_zero, add_zero, Polynomial.coeff_derivative,
        zero_add, Nat.cast_zero, mul_one, coeff_A, coeffA]
      have h := congrArg (fun v : ℤ => (v : ℂ)) (coeff_recurrence_zero p D n)
      push_cast at h
      simpa using h
  | succ k =>
      rw [Polynomial.coeff_derivative, Polynomial.coeff_X_mul, Polynomial.coeff_sub,
        Polynomial.coeff_C_mul, Schett.KernelEuler.coeff_X_derivative]
      simp only [coeff_A, coeffA]
      have h := congrArg (fun v : ℤ => (v : ℂ)) (coeff_recurrence_succ p D n k)
      push_cast at h ⊢
      convert h using 1; ring

theorem kernel_zero (p D : ℕ) : A (R:=ℂ) p D 0 = X^D := by
  ext d
  rw [coeff_A, Polynomial.coeff_X_pow]
  by_cases hd : d=D
  · subst d
    simp [coeffA, kernelCoeff, coefficientSupport, seriesIndex]
  · have hs : ¬coefficientSupport D 0 d := by unfold coefficientSupport; omega
    simp [coeffA, kernelCoeff, hs, hd]

theorem kernel_one (p D : ℕ) : A (R:=ℂ) p D 1 = (X^D).derivative := by
  ext d
  rw [coeff_A, Polynomial.coeff_derivative, Polynomial.coeff_X_pow]
  by_cases hd : d+1=D
  · subst D
    have heq : 1+d=d+1+2*0 := by omega
    rw [coeffA, kernelCoeff_of_index p (d+1) 1 d 0 heq]
    simp
  · have hs : ¬coefficientSupport D 1 d := by unfold coefficientSupport; omega
    simp [coeffA, kernelCoeff, hs, hd]

theorem vectorField_X_pow (D : ℕ) : vectorField D (X^D) = (X^D).derivative := by
  rw [vectorField_eq]
  have h : X*(X^D : ℂ[X]).derivative = C (D : ℂ)*X^D := by
    cases D with
    | zero => simp
    | succ D =>
        rw [Polynomial.derivative_X_pow_succ, pow_succ]
        push_cast
        ring
  rw [h, sub_self, mul_zero, add_zero]

theorem kernel_one_eq_vectorField (p D : ℕ) :
    A (R:=ℂ) p D 1 = vectorField D (A p D 0) := by
  rw [kernel_zero, kernel_one, vectorField_X_pow]

end Schett.KernelIndexRecurrence
