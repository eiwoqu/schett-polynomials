import Schett.ClearedRhoJTransport
import Schett.PhysicalMarkerDegree

/-! Actual physical output expressed in the cleared homogeneous source,
with all source and degree hypotheses proved from the original indices. -/
namespace Schett.ClearedPhysicalOutput
open Polynomial
open Schett.PhysicalParameters Schett.ActualCorrelatedSource
open Schett.PhysicalSourceIdentity Schett.PhysicalCoefficientAssembly
open Schett.ClearedSourceTransport Schett.ClearedRhoJTransport
open Schett.PhysicalMarkerDegree Schett.PhysicalOperatorSymbol

noncomputable def actualH (a b i : ℕ) : MarkerPoly := clearedH (kappa a b i) (source a b i)
noncomputable def actualJ (a b i : ℕ) : MarkerPoly := clearedJ (kappa a b i) (gamma a b i) (source a b i)

theorem actual_h_layers (a b i : ℕ) (ha : 0<a)
    (hB : 1 ≤ oddCount a b i) (hsupport : i+1 ≤ (a+b)/2) :
    layerTransform (weight a b i) (markerDegree a b i) (bivarToMarker (physicalH a b i))=
      actualH a b i :=
  h_layers_eq_clearedH (remaining a b i) (kappa a b i) (markerDegree a b i)
    (source a b i) (source_homogeneous a b i ha hB hsupport)
    (physicalH_marker_natDegree a b i ha hB hsupport)

theorem actual_j_layers (a b i : ℕ) (ha : 0<a)
    (hB : 1 ≤ oddCount a b i) (hsupport : i+1 ≤ (a+b)/2) :
    layerTransform (weight a b i-2) (markerDegree a b i) (bivarToMarker (physicalJ a b i))=
      actualJ a b i := by
  exact j_layers_eq_clearedJ (remaining a b i) (kappa a b i) (gamma a b i)
    (markerDegree a b i) (source a b i) (source_homogeneous a b i ha hB hsupport)
    (by unfold kappa; omega) (physicalJ_marker_natDegree a b i ha hB hsupport)

theorem actual_rhoj_layers (a b i : ℕ) (ha : 0<a)
    (hB : 1 ≤ oddCount a b i) (hsupport : i+1 ≤ (a+b)/2) :
    rhoLayerTransform (weight a b i) (markerDegree a b i) (bivarToMarker (physicalJ a b i))=
      N*actualJ a b i := by
  exact rho_j_layers_eq (remaining a b i) (kappa a b i) (gamma a b i)
    (markerDegree a b i) (source a b i) (source_homogeneous a b i ha hB hsupport)
    (by unfold kappa; omega) (physicalJ_marker_natDegree a b i ha hB hsupport)

theorem actualY_eq_cleared_coefficient (a b i : ℕ) (ha : 0<a)
    (hB : 1 ≤ oddCount a b i) (hsupport : i+1 ≤ (a+b)/2) :
    Schett.ActualPhysicalOutput.actualY a b i=
      C (oddCount a b i : ℂ)*L (weight a b i) (extractIndex a b i : ℤ) (actualH a b i)+
      X*L (weight a b i-1) (extractIndex a b i : ℤ) (actualJ a b i)-
      C 4*L (weight a b i+1) ((extractIndex a b i : ℤ)-2) (N*actualJ a b i) := by
  rw [actualY_eq_coefficient a b i ha hB hsupport,
    actual_h_layers a b i ha hB hsupport,actual_j_layers a b i ha hB hsupport,
    actual_rhoj_layers a b i ha hB hsupport]

end Schett.ClearedPhysicalOutput
