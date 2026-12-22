import Schett.OriginalSliceSeries

/-! Exact complex evaluation interface for the actual original slice. -/
namespace Schett.OriginalSliceEvaluation

open Polynomial

noncomputable section

theorem map_ZeCoeff {R S : Type*} [CommSemiring R] [CommSemiring S]
    (f : R→+*S) (u v w : R) (a b : ℕ) :
    f (ZeCoeff u v w a b)=ZeCoeff (f u) (f v) (f w) a b := by
  classical
  simp [ZeCoeff]

/-- Evaluation of the actual complex tree slice is exactly the original
floor-indexed Q parity lift, at every complex point and every index. -/
theorem actual_slice_eq_parityLift_eval (rho : ℂ) (a b i : ℕ) :
    (ZeCoeff (X : ℂ[X]) (C rho) 1 a b).coeff (PhysicalParameters.oddCount a b i)=
      (parityLiftPolynomial (Q a b i) (PhysicalParameters.epsilon a b)).eval rho := by
  let ψ : ℝ[X]→+*ℂ := (Polynomial.evalRingHom rho).comp
    (Polynomial.mapRingHom (algebraMap ℝ ℂ))
  have hm : (ZeCoeff (X : ℝ[X][X]) (C (X : ℝ[X])) 1 a b).map ψ=
      ZeCoeff (X : ℂ[X]) (C rho) 1 a b := by
    change (Polynomial.mapRingHom ψ) (ZeCoeff (X : ℝ[X][X]) (C (X : ℝ[X])) 1 a b)=_
    rw [map_ZeCoeff]
    simp [ψ]
  have hc := congrArg (fun p : ℂ[X]=>p.coeff (PhysicalParameters.oddCount a b i)) hm
  rw [Polynomial.coeff_map] at hc
  have hq := congrArg (fun p : ℂ[X]=>p.eval rho)
    (Schett.OriginalSliceSeries.original_Q_from_actual_series a b i)
  change ψ ((ZeCoeff (X : ℝ[X][X]) (C (X : ℝ[X])) 1 a b).coeff
    (PhysicalParameters.oddCount a b i))=_ at hq
  exact hc.symm.trans hq

end
end Schett.OriginalSliceEvaluation
