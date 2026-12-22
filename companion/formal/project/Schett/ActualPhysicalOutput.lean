import Schett.ActualCorrelatedSource
import Schett.PhysicalMarkedOperator

/-! Stability of the actual positive-B marked operator output. This does not
assume or assert its still-separate normalization identity with original Q. -/
namespace Schett.ActualPhysicalOutput

open Polynomial RealRooted
open Schett.PhysicalParameters Schett.ActualCorrelatedSource
open Schett.PhysicalMarkedOperator Schett.FiniteCoefficientFunctional

noncomputable def actualA0 (a b i : Nat) : ℝ :=
  2*(removed a b i : ℝ)+1-(alpha a : ℝ)

noncomputable def actualOutput (a b i : Nat) : MvPolynomial (Fin 1) ℂ :=
  operatorMap (Schett.PhysicalParameters.weight a b i) (markerDegree a b i) (extractIndex a b i)
    (actualA0 a b i : ℂ) (physicalPencil a b i)

/-- The concrete polynomial obtained by applying the literal markedFull
operator to the actual correlated source, retaining its exact coefficients. -/
noncomputable def actualY (a b i : Nat) : ℂ[X] :=
  markedFull (Schett.PhysicalParameters.weight a b i) (markerDegree a b i) (extractIndex a b i)
    (actualA0 a b i : ℂ) (sourceToNested (physicalPencil a b i))

 theorem actual_source_strong_bound (a b i : Nat) (ha : 0 < a) (hsupport : i+1 ≤ (a+b)/2) :
    2*(markerDegree a b i+1) ≤ Schett.PhysicalParameters.weight a b i := by
  rcases original_parameter_identities a b i ha hsupport with
    ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,hstrong⟩
  exact hstrong

 theorem actual_source_degree (a b i : Nat) (ha : 0 < a) (hB : 1 ≤ oddCount a b i)
    (hsupport : i+1 ≤ (a+b)/2) :
    physicalPencil a b i∈MvPolynomial.degreeOfLE (Fin 3) ℂ
      (boxDegree (Schett.PhysicalParameters.weight a b i) (markerDegree a b i)) := by
  apply (MvPolynomial.mem_degreeOfLE_iff_degreeOf (physicalPencil a b i)).mpr
  intro q
  fin_cases q
  · simpa [boxDegree] using physicalPencil_rho_degree a b i ha hB hsupport
  · simpa [boxDegree] using physicalPencil_marker_degree a b i ha hB hsupport
  · simpa [boxDegree] using physicalPencil_y_degree a b i

/-- No source stability, degree-box, symbol, or coefficient-index hypothesis
remains: all are proved for the literal physical source and every c>=0. -/
theorem actualOutput_stable_or_zero (a b i : Nat) (ha : 0 < a) (hB : 1 ≤ oddCount a b i)
    (hsupport : i+1 ≤ (a+b)/2) : MvRightHalfPlaneStableOrZero (actualOutput a b i) :=
  marked_preserves_stability_all_indices _ _ _ (actual_source_strong_bound a b i ha hsupport)
    (actualA0 a b i) (Schett.PositiveMarkedSide.physical_a0_nonneg a b i)
    (physicalPencil a b i) (actual_source_degree a b i ha hB hsupport)
    (physicalPencil_stable a b i ha hB hsupport)

 theorem actualY_eq_operator_output (a b i : Nat) :
    MvPolynomial.uniqueAlgEquiv ℂ (Fin 1) (actualOutput a b i)=actualY a b i :=
  operatorMap_toPolynomial _ _ _ _ _

/-- Actual positive-B output is RHP stable or zero, before the separate
original-tree-to-output normalization is imposed. -/
theorem actualY_stable_or_zero (a b i : Nat) (ha : 0 < a) (hB : 1 ≤ oddCount a b i)
    (hsupport : i+1 ≤ (a+b)/2) :
    actualY a b i=0 ∨ IsRightHalfPlaneStable (actualY a b i) := by
  rcases actualOutput_stable_or_zero a b i ha hB hsupport with hzero | hstable
  · left
    have h := congrArg (MvPolynomial.uniqueAlgEquiv ℂ (Fin 1)) hzero
    simpa only [actualY_eq_operator_output,map_zero] using h
  · right
    intro z hz
    have h := hstable (fun _=>z) (fun _=>hz)
    change MvPolynomial.eval (fun _ : Fin 1=>z)
      (operatorMap _ _ _ _ (physicalPencil a b i))≠0 at h
    rw [eval_operatorMap] at h
    exact h

end Schett.ActualPhysicalOutput
