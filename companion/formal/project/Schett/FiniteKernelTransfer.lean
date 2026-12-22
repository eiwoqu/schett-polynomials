import Schett.FiniteSymbolTransfer
import Schett.KernelIndexRecurrence
import Schett.MeixnerSpectral

/-! Exact finite Meixner push-forward, proved from independently defined
spectral and binomial-coefficient recurrences. -/

namespace Schett.FiniteKernelTransfer

open Polynomial RealRooted Schett.KernelEuler Schett.KernelIndexRecurrence
open Schett.FiniteDifferentialTransfer Schett.FiniteSymbolTransfer
open Schett.MeixnerSpectral

theorem applySymbol_add (D : ℕ) (p q g : ℂ[X]) :
    applySymbol D (p+q) g = applySymbol D p g + applySymbol D q g := by
  simp [applySymbol]

theorem applySymbol_X (D : ℕ) (g : ℂ[X]) : applySymbol D X g = vectorField D g := by
  simp [applySymbol, vectorFieldLinear]

theorem vectorField_C_mul (D : ℕ) (c : ℂ) (g : ℂ[X]) :
    vectorField D (C c*g) = C c*vectorField D g := by
  simp only [vectorField, Polynomial.derivative_mul, Polynomial.derivative_C,
    zero_mul, zero_add]
  ring

theorem pushForward_R_eq_factorial_kernel (p D n : ℕ) :
    pushForward D (R (2*(p : ℝ)-(D : ℝ)) n) = C (n.factorial : ℂ)*A p D n := by
  change applySymbol D (R (2*(p : ℝ)-(D : ℝ)) n) (X^D) = _
  induction n using Nat.twoStepInduction with
  | zero => simp [kernel_zero]
  | one => simp [kernel_one_eq_vectorField, kernel_zero, applySymbol_X]
  | more n ih ih_succ =>
      rw [R_add_two, applySymbol_add, applySymbol_mul, applySymbol_X, ih_succ,
        vectorField_C_mul, applySymbol_mul, applySymbol_C, ih]
      have hfac1 : ((n+1).factorial : ℂ)=((n+1 : ℕ) : ℂ)*(n.factorial : ℂ) := by
        simp [Nat.factorial_succ]
      have hfac2 : ((n+2).factorial : ℂ)=((n+2 : ℕ) : ℂ)*((n+1).factorial : ℂ) := by
        rw [show n+2=(n+1)+1 by omega, Nat.factorial_succ]
        push_cast
        ring
      calc
        C ((n+1).factorial : ℂ)*vectorField D (A p D (n+1)) +
            C (((n+1 : ℕ) : ℂ)*((n : ℂ)+((2*(p : ℝ)-(D : ℝ) : ℝ) : ℂ)))*
              (C (n.factorial : ℂ)*A p D n) =
            C ((n+1).factorial : ℂ)*(vectorField D (A p D (n+1))+
              C (2*(p : ℂ)-(D : ℂ)+(n : ℂ))*A p D n) := by
          rw [hfac1]
          push_cast
          simp only [map_mul, map_add, map_sub]
          ring
        _ = C ((n+1).factorial : ℂ)*(C ((n+2 : ℕ) : ℂ)*A p D (n+2)) := by
          rw [kernel_index_recurrence]
        _ = C ((n+2).factorial : ℂ)*A p D (n+2) := by
          rw [hfac2]
          rw [Polynomial.C_mul]
          ring

/-- All extraction indices, including the critical degree D=2p. This is a
theorem about the original binomial-coefficient-defined kernel A. -/
theorem kernel_stable (p D n : ℕ) (hD : 0 < D) (hbound : D ≤ 2*p) :
    IsRightHalfPlaneStable (A (R:=ℂ) p D n) := by
  have hq : 0 ≤ 2*(p : ℝ)-(D : ℝ) := by
    have hb : (D : ℝ) ≤ 2*(p : ℝ) := by exact_mod_cast hbound
    linarith
  have hs := (pushForward_preserves_stability D hD _
    (spectral_stable (2*(p : ℝ)-(D : ℝ)) hq n)).1
  rw [pushForward_R_eq_factorial_kernel] at hs
  intro z hz
  have h := hs z hz
  simp only [Polynomial.eval_mul, Polynomial.eval_C] at h
  exact right_ne_zero_of_mul h

end Schett.FiniteKernelTransfer
