import Schett.PositiveSourceRecombination
import Schett.PositiveForestNormalization
import Schett.OriginalSliceEvaluation

/-! Exact original-Q endpoint of the finite forest source normalization.
The literal actualY bridge is supplied separately by source evaluation. -/
namespace Schett.PositiveOriginalIdentity

open Polynomial Schett.PhysicalParameters

noncomputable section

theorem original_parityLift_eval_eq_source_coefficient (rho : ℂ) (hrho : rho≠0) (a b i : ℕ)
    (ha : 0<a) (hb : 0<b) (hB : 1≤oddCount a b i) (hsupport : i+1≤(a+b)/2) :
    ((a:ℂ)*(oddCount a b i : ℂ)*2^(remaining a b i))*
      (parityLiftPolynomial (Q a b i) (epsilon a b)).eval rho=
      PowerSeries.coeff (extractIndex a b i)
        (PowerSeries.C ((oddCount a b i : ℂ)*2^(remaining a b i))*
          Schett.PositiveForestNormalization.forestSourceSeries rho a b i) := by
  rw [← Schett.OriginalSliceEvaluation.actual_slice_eq_parityLift_eval]
  exact Schett.PositiveForestNormalization.actual_slice_normalization rho hrho a b i ha hb hB hsupport

/-- Polynomial equality needs no special evaluation-at-zero case. -/
theorem polynomial_eq_of_nonzero_evaluations (P Q : ℂ[X])
    (h : ∀rho : ℂ,rho≠0→P.eval rho=Q.eval rho) : P=Q := by
  apply Polynomial.eq_of_infinite_eval_eq
  have hi : Set.Infinite ((Set.univ : Set ℂ) \ {0}) :=
    Set.infinite_univ.diff (Set.finite_singleton 0)
  apply hi.mono
  intro rho hrho
  exact h rho (by simpa using hrho.2)

/-- Exact positive-B identity with the original floor-indexed Q, retaining
the entire nonzero exterior factor. No symmetry or alternative model is used. -/
theorem original_Q_actualY (a b i : ℕ) (ha : 0<a) (hb : 0<b)
    (hB : 1≤oddCount a b i) (hsupport : i+1≤(a+b)/2) :
    Schett.ActualPhysicalOutput.actualY a b i=
      C ((a:ℂ)*(oddCount a b i : ℂ)*2^(remaining a b i))*
        parityLiftPolynomial (Q a b i) (epsilon a b) := by
  apply polynomial_eq_of_nonzero_evaluations
  intro rho hrho
  rw [Polynomial.eval_mul,Polynomial.eval_C]
  exact (Schett.PositiveSourceRecombination.actualY_eval_eq_forest_coefficient rho hrho a b i ha hB hsupport).trans
    (original_parityLift_eval_eq_source_coefficient rho hrho a b i ha hb hB hsupport).symm

 theorem exterior_factor_ne_zero (a b i : ℕ) (ha : 0<a) (hB : 1≤oddCount a b i) :
    (a:ℂ)*(oddCount a b i : ℂ)*2^(remaining a b i)≠0 := by
  apply mul_ne_zero
  · apply mul_ne_zero
    · exact_mod_cast (ne_of_gt ha)
    · exact_mod_cast (show oddCount a b i≠0 by omega)
  · exact pow_ne_zero _ (by norm_num)

/-- All stability premises are discharged for the actual original positive-B slice. -/
theorem positive_parityLift_stable (a b i : ℕ) (ha : 0<a) (hb : 0<b)
    (hB : 1≤oddCount a b i) (hsupport : i+1≤(a+b)/2) (hq : Q a b i≠0) :
    ParityLiftStable (Q a b i) (epsilon a b) := by
  have hYne : Schett.ActualPhysicalOutput.actualY a b i≠0 := by
    rw [original_Q_actualY a b i ha hb hB hsupport]
    exact mul_ne_zero (Polynomial.C_ne_zero.mpr (exterior_factor_ne_zero a b i ha hB))
      (parityLiftPolynomial_ne_zero hq)
  rcases Schett.ActualPhysicalOutput.actualY_stable_or_zero a b i ha hB hsupport with hzero | hstable
  · exact False.elim (hYne hzero)
  · intro rho hrho
    have hy := hstable rho hrho
    rw [original_Q_actualY a b i ha hb hB hsupport,Polynomial.eval_mul,Polynomial.eval_C] at hy
    have hp := (mul_ne_zero_iff.mp hy).2
    simpa only [parityLiftPolynomial_eval] using hp

/-- Real nonpositive roots of every supported nonzero original positive-B Q. -/
theorem positive_nonpositive_real_zeros (a b i : ℕ) (ha : 0<a) (hb : 0<b)
    (hB : 1≤oddCount a b i) (hsupport : i+1≤(a+b)/2) (hq : Q a b i≠0) :
    HasNonpositiveRealZeros (Q a b i) :=
  nonpositive_real_zeros_of_parity_lift_stable
    (positive_parityLift_stable a b i ha hb hB hsupport hq)

end
end Schett.PositiveOriginalIdentity
