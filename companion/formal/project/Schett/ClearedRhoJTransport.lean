import Schett.ClearedSourceTransport
import Schett.HomogeneousRhoJTransport
import Schett.PhysicalCoefficientAssembly

/-! The third finite source transform is exactly N times the cleared j-source. -/
namespace Schett.ClearedRhoJTransport
open Polynomial Finset
open Schett.ClearedSourceTransport Schett.HomogeneousRhoJTransport
open Schett.PhysicalCoefficientAssembly Schett.PhysicalSourceIdentity

theorem rhoLayerTransform_eq (p m : ℕ) (P : MarkerPoly) :
    rhoLayerTransform p m P=clearedMarker p m (C X*P) := by
  simp only [rhoLayerTransform,clearedMarker,Polynomial.coeff_C_mul]

theorem rho_j_layers_eq (K κ γ m : ℕ) (F : MvPolynomial (Fin 3) ℂ)
    (hF : F.IsHomogeneous K) (hγ : κ=0→γ=0)
    (hm : (bivarToMarker (Schett.CorrelatedHomogeneousLift.j κ γ F)).natDegree ≤ m) :
    rhoLayerTransform (2*(K+κ)) m
      (bivarToMarker (Schett.CorrelatedHomogeneousLift.j κ γ F))=
      N*clearedJ κ γ F := by
  rw [rhoLayerTransform_eq]
  apply nested_ext_constants
  intro u
  rw [eval_clearedMarker _ _ _ ((Polynomial.natDegree_C_mul_le _ _).trans hm),
    Polynomial.eval_mul,Polynomial.eval_C,eval_bivarToMarker,markerEval_j,
    transport_rho_jPolynomial K κ γ F hF hγ,
    Polynomial.eval_mul,eval_clearedJ]
  simp [N,a,b]

end Schett.ClearedRhoJTransport
