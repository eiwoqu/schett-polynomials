import Schett.PositiveForestSource

/-! Coefficient reassembly of the actual finite positive-B forest source. -/
namespace Schett.PositiveForestNormalization

open PowerSeries Schett.ForestGood Schett.PhysicalParameters
open Schett.MarkedSidePolynomial Schett.CorrelatedPhysicalSource
open Schett.PositiveForestSource

noncomputable section
set_option backward.isDefEq.respectTransparency false

/-- The finite, genuinely derived forest source series; all original side
coefficients and both correlated marked source coefficients are retained. -/
def forestSourceSeries (rho : ℂ) (a b i : ℕ) : PowerSeries ℂ :=
  ∑ell : Counts (remaining a b i),
    C (((originalSide a).coeff (ell.val 1) : ℂ)*((originalSide a).coeff (ell.val 2) : ℂ))*
      X^(ell.val 0)*(physicalLayer rho a b i ell*
        (C ((physicalPhi a b i).coeff (ell.val 0) : ℂ)+
          C ((physicalCompanion a b i).coeff (ell.val 0) : ℂ)*Schett.ForestQuadraticFlow.j rho))

/-- Coefficient extraction of the source series includes the exact ell>c zero convention. -/
theorem forestSourceSeries_coeff (rho : ℂ) (a b i : ℕ) :
    coeff (extractIndex a b i) (forestSourceSeries rho a b i)=
      ∑ell : Counts (remaining a b i),
        ((originalSide a).coeff (ell.val 1) : ℂ)*((originalSide a).coeff (ell.val 2) : ℂ)*
          if ell.val 0≤extractIndex a b i then
            coeff (extractIndex a b i-ell.val 0)
              (physicalLayer rho a b i ell*
                (C ((physicalPhi a b i).coeff (ell.val 0) : ℂ)+
                  C ((physicalCompanion a b i).coeff (ell.val 0) : ℂ)*Schett.ForestQuadraticFlow.j rho))
          else 0 := by
  classical
  rw [forestSourceSeries,map_sum]
  apply Finset.sum_congr rfl
  intro ell _
  rw [mul_assoc,coeff_C_mul,coeff_X_pow_mul']

/-- The exact actual-tree coefficient is the coefficient of the complete
finite physical source, before multiplying its exterior normalisation. -/
theorem actual_slice_eq_source_coefficient (rho : ℂ) (hrho : rho≠0) (a b i : ℕ)
    (ha : 0<a) (hb : 0<b) (hB : 1≤oddCount a b i) (hsupport : i+1≤(a+b)/2) :
    (a:ℂ)*(ZeCoeff (Polynomial.X : Polynomial ℂ) (Polynomial.C rho) 1 a b).coeff (oddCount a b i)=
      coeff (extractIndex a b i) (forestSourceSeries rho a b i) := by
  rw [forestSourceSeries_coeff]
  exact actual_slice_finite_source rho hrho a b i ha hb hB hsupport

/-- Exact scalar normalization ready for the literal source expansion.
This is a consequence of actual tree enumeration, not an assumed model identity. -/
theorem actual_slice_normalization (rho : ℂ) (hrho : rho≠0) (a b i : ℕ)
    (ha : 0<a) (hb : 0<b) (hB : 1≤oddCount a b i) (hsupport : i+1≤(a+b)/2) :
    ((a:ℂ)*(oddCount a b i : ℂ)*2^(remaining a b i))*
      (ZeCoeff (Polynomial.X : Polynomial ℂ) (Polynomial.C rho) 1 a b).coeff (oddCount a b i)=
      coeff (extractIndex a b i)
        (C ((oddCount a b i : ℂ)*2^(remaining a b i))*forestSourceSeries rho a b i) := by
  rw [coeff_C_mul,← actual_slice_eq_source_coefficient rho hrho a b i ha hb hB hsupport]
  ring

end
end Schett.PositiveForestNormalization
