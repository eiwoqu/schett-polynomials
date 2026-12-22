import Schett.PolynomialSystemUniqueness
import Schett.KernelODE
import Schett.KernelInitialPositive
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases

/-! Nonvanishing of the actual three-component polynomial ODE at every
positive point, without assuming an ODE uniqueness result. -/

namespace Schett.KernelCommonZeros

open Polynomial Schett.KernelEuler Schett.KernelODE Schett.KernelInitialPositive

theorem actual_a_ne_zero (p D n : ℕ) (hp : 1 ≤ p) (hD : 1 ≤ D) :
    a (R:=ℝ) p D n ≠ 0 := by
  obtain ⟨ε, hε, hpos⟩ := kernel_ab_initial_positive p D n hp hD
  have h := hpos (ε/2) (by linarith) (by linarith)
  intro hz
  simp [hz] at h

theorem kernel_not_all_zero (p D n : ℕ) (hp : 1 ≤ p) (hD : 1 ≤ D)
    (x : ℝ) (hx : 0 < x) :
    ¬((a (R:=ℝ) p D n).eval x=0 ∧ (b p D n).eval x=0 ∧ (c p D n).eval x=0) := by
  let F : Fin 3 → ℝ[X] := ![a p D n, b p D n, c p D n]
  let lead : Fin 3 → ℝ[X] := ![X, X*(1+X^2), 1+X^2]
  let mat : Fin 3 → Fin 3 → ℝ[X] :=
    ![![-C (((2*p : ℕ) : ℝ)+(n : ℝ)-(D : ℝ)), C ((2*p : ℕ) : ℝ), 0],
      ![-C (((2*p : ℕ) : ℝ)+(n : ℝ)-(D : ℝ)),
        C ((2*p : ℕ) : ℝ)+C (D : ℝ)*X^2, C (D : ℝ)*X],
      ![-C (((2*p : ℕ) : ℝ)+(n : ℝ)-(D : ℝ)),
        C (((2*p : ℕ) : ℝ)-(D : ℝ)), C (D : ℝ)*X]]
  have hne : ∃ i, F i ≠ 0 := ⟨0, actual_a_ne_zero p D n hp hD⟩
  have hode : ∀ i, lead i*(F i).derivative=∑ j, mat i j*F j := by
    intro i
    fin_cases i
    · convert rotated_kernel_euler (R:=ℝ) p D n using 1 <;>
        simp [F, lead, mat, Fin.sum_univ_succ] <;> ring
    · convert rotated_b_ode (R:=ℝ) p D n using 1 <;>
        simp [F, lead, mat, Fin.sum_univ_succ] <;> ring
    · convert rotated_c_ode (R:=ℝ) p D n using 1 <;>
        simp [F, lead, mat, Fin.sum_univ_succ] <;> ring
  have hlead : ∀ i, (lead i).eval x ≠ 0 := by
    intro i
    fin_cases i
    · simpa [lead] using ne_of_gt hx
    · simpa [lead] using mul_ne_zero (ne_of_gt hx)
        (ne_of_gt (show 0<(1:ℝ)+x^2 by positivity))
    · simpa [lead] using ne_of_gt (show 0<(1:ℝ)+x^2 by positivity)
  have hno := PolynomialSystemUniqueness.no_common_root F lead mat hne hode x hlead
  intro ⟨ha, hb, hc⟩
  apply hno
  intro i
  fin_cases i
  · simpa [F, Polynomial.IsRoot.def] using ha
  · simpa [F, Polynomial.IsRoot.def] using hb
  · simpa [F, Polynomial.IsRoot.def] using hc

end Schett.KernelCommonZeros
