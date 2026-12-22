import Schett.PhysicalCoefficientAssembly

/-! Marker degree caps for the literal bivariate physical source coordinates. -/
namespace Schett.PhysicalMarkerDegree

open Polynomial Schett.PhysicalSourceIdentity Schett.PhysicalCoefficientAssembly

/-- Changing the coefficient ring after singling out the actual marker cannot
increase its polynomial degree. -/
theorem bivarToMarker_natDegree_le (G : MvPolynomial Bivar ℂ) :
    (bivarToMarker G).natDegree≤G.degreeOf (some ()) := by
  rw [bivarToMarker_eq]
  apply Polynomial.natDegree_map_le.trans
  rw [MvPolynomial.natDegree_optionEquivLeft]
  have h := MvPolynomial.degreeOf_rename_of_injective (R:=ℂ) (p:=G)
    swapIndex_injective (some ())
  simpa only [swapIndex, Option.elim_some] using h.le

/-- The actual j-source obeys the same finite marker cap as h. -/
theorem physicalJ_marker_degree (a b i : ℕ) (ha : 0<a)
    (hB : 1≤Schett.PhysicalParameters.oddCount a b i) (hsupport : i+1≤(a+b)/2) :
    (Schett.ActualCorrelatedSource.physicalJ a b i).degreeOf (some ())≤
      Schett.PhysicalParameters.markerDegree a b i := by
  exact Schett.CorrelatedHomogeneousLift.j_marker_degree
    (Schett.PhysicalParameters.kappa a b i) (Schett.PhysicalParameters.gamma a b i)
    (Schett.PhysicalParameters.markerDegree a b i) (Schett.ActualCorrelatedSource.source a b i)
    (Schett.ActualCorrelatedSource.source_marker_degree a b i ha hB hsupport)

theorem physicalH_marker_natDegree (a b i : ℕ) (ha : 0<a)
    (hB : 1≤Schett.PhysicalParameters.oddCount a b i) (hsupport : i+1≤(a+b)/2) :
    (bivarToMarker (Schett.ActualCorrelatedSource.physicalH a b i)).natDegree≤
      Schett.PhysicalParameters.markerDegree a b i :=
  (bivarToMarker_natDegree_le _).trans
    (Schett.ActualCorrelatedSource.physicalH_marker_degree a b i ha hB hsupport)

theorem physicalJ_marker_natDegree (a b i : ℕ) (ha : 0<a)
    (hB : 1≤Schett.PhysicalParameters.oddCount a b i) (hsupport : i+1≤(a+b)/2) :
    (bivarToMarker (Schett.ActualCorrelatedSource.physicalJ a b i)).natDegree≤
      Schett.PhysicalParameters.markerDegree a b i :=
  (bivarToMarker_natDegree_le _).trans (physicalJ_marker_degree a b i ha hB hsupport)

end Schett.PhysicalMarkerDegree
