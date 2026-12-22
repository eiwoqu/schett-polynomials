import Schett.FiniteKernelTransfer
import Schett.MeixnerPositiveRatios

/-! Actual finite same-weight and cross-weight stable pairs, including
closed boundary values of the auxiliary parameter. -/

namespace Schett.KernelPairs

open Polynomial RealRooted Schett.KernelCoefficients Schett.KernelEuler
open Schett.FiniteSymbolTransfer Schett.FiniteKernelTransfer
open Schett.MeixnerSpectral Schett.MeixnerPositiveRatios

theorem Ckernel_succ (p D k : ℕ) : Ckernel (R:=ℂ) p D (k+1)=A (p+1) D k := by
  ext d
  simp [coeff_Ckernel, coeff_A, coeffC, coeffA]

theorem B_eq_A (p D n : ℕ) : B (R:=ℂ) p D n=A (p+1) D n := rfl

theorem pushForward_add (D : ℕ) (f g : ℂ[X]) :
    pushForward D (f+g)=pushForward D f+pushForward D g := applySymbol_add D f g _

theorem pushForward_C_mul (D : ℕ) (t : ℂ) (f : ℂ[X]) :
    pushForward D (C t*f)=C t*pushForward D f := by
  simp [pushForward, applySymbol_mul]

theorem same_weight_pushForward (p D k : ℕ) (t : ℂ) :
    pushForward D (R (2*(p : ℝ)-(D : ℝ)) (k+1)+
      C (t*((k+1 : ℕ) : ℂ))*R (2*(p : ℝ)-(D : ℝ)) k) =
      C ((k+1).factorial : ℂ)*(A p D (k+1)+C t*A p D k) := by
  rw [pushForward_add, pushForward_C_mul, pushForward_R_eq_factorial_kernel,
    pushForward_R_eq_factorial_kernel]
  rw [Nat.factorial_succ]
  push_cast
  simp only [map_mul, map_add]
  ring

theorem cross_weight_pushForward (p D k : ℕ) (t : ℂ) :
    pushForward D (R (2*(p : ℝ)-(D : ℝ)) (k+1)+
      C (t*((k+1 : ℕ) : ℂ))*R (2*(p : ℝ)-(D : ℝ)+2) k) =
      C ((k+1).factorial : ℂ)*(A p D (k+1)+C t*Ckernel p D (k+1)) := by
  have hq : 2*(p : ℝ)-(D : ℝ)+2=2*((p+1 : ℕ) : ℝ)-(D : ℝ) := by push_cast; ring
  rw [hq, pushForward_add, pushForward_C_mul, pushForward_R_eq_factorial_kernel,
    pushForward_R_eq_factorial_kernel, Ckernel_succ]
  rw [Nat.factorial_succ]
  push_cast
  simp only [map_mul, map_add]
  ring

theorem same_weight_kernel_pencil (p D k : ℕ) (hD : 0 < D) (hbound : D ≤ 2*p)
    (t : ℂ) (ht : 0 ≤ t.re) :
    IsRightHalfPlaneStable (A (R:=ℂ) p D (k+1)+C t*A p D k) := by
  have hq : 0 ≤ 2*(p : ℝ)-(D : ℝ) := by
    have hb : (D : ℝ) ≤ 2*(p : ℝ) := by exact_mod_cast hbound
    linarith
  have hs := (pushForward_preserves_stability D hD _
    (same_weight_spectral_pencil _ hq k t ht)).1
  rw [same_weight_pushForward] at hs
  intro z hz
  have h := hs z hz
  simp only [Polynomial.eval_mul, Polynomial.eval_C] at h
  exact right_ne_zero_of_mul h

theorem cross_weight_kernel_pencil (p D k : ℕ) (hD : 0 < D) (hbound : D ≤ 2*p)
    (t : ℂ) (ht : 0 ≤ t.re) :
    IsRightHalfPlaneStable (A (R:=ℂ) p D (k+1)+C t*Ckernel p D (k+1)) := by
  have hq : 0 ≤ 2*(p : ℝ)-(D : ℝ) := by
    have hb : (D : ℝ) ≤ 2*(p : ℝ) := by exact_mod_cast hbound
    linarith
  have hs := (pushForward_preserves_stability D hD _
    (cross_weight_spectral_pencil _ hq k t ht)).1
  rw [cross_weight_pushForward] at hs
  intro z hz
  have h := hs z hz
  simp only [Polynomial.eval_mul, Polynomial.eval_C] at h
  exact right_ne_zero_of_mul h

theorem BC_kernel_pencil (p D k : ℕ) (hD : 0 < D) (hbound : D ≤ 2*(p+1))
    (t : ℂ) (ht : 0 ≤ t.re) :
    IsRightHalfPlaneStable (B (R:=ℂ) p D (k+1)+C t*Ckernel p D (k+1)) := by
  rw [B_eq_A, Ckernel_succ]
  exact same_weight_kernel_pencil (p+1) D k hD hbound t ht

/-- Closed-parameter pencil stability forces strict positive real part. -/
theorem quotient_re_pos_of_closed_pencil (f g : ℂ[X])
    (hg : IsRightHalfPlaneStable g)
    (hpencil : ∀ t : ℂ, 0 ≤ t.re → IsRightHalfPlaneStable (f+C t*g))
    (z : ℂ) (hz : 0 < z.re) : 0 < (f.eval z/g.eval z).re := by
  by_contra hn
  have ht : 0 ≤ (-(f.eval z/g.eval z)).re := by
    rw [Complex.neg_re]
    exact neg_nonneg.mpr (le_of_not_gt hn)
  have h := hpencil (-(f.eval z/g.eval z)) ht z hz
  apply h
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C]
  field_simp [hg z hz]
  ring

theorem actual_ratios_re_pos (p D k : ℕ) (hD : 0 < D) (hbound : D ≤ 2*p)
    (z : ℂ) (hz : 0 < z.re) :
    0 < ((A p D (k+1)).eval z/(Ckernel p D (k+1)).eval z).re ∧
      0 < ((B p D (k+1)).eval z/(Ckernel p D (k+1)).eval z).re := by
  have hb : D ≤ 2*(p+1) := by omega
  have hC : IsRightHalfPlaneStable (Ckernel (R:=ℂ) p D (k+1)) := by
    rw [Ckernel_succ]
    exact kernel_stable (p+1) D k hD hb
  exact ⟨quotient_re_pos_of_closed_pencil _ _ hC
      (cross_weight_kernel_pencil p D k hD hbound) z hz,
    quotient_re_pos_of_closed_pencil _ _ hC (BC_kernel_pencil p D k hD hb) z hz⟩

end Schett.KernelPairs
