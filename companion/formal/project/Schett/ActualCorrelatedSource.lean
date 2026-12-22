import Schett.CorrelatedPhysicalSource
import Schett.CorrelatedHomogeneousLift
import RealRooted.Mathlib.Algebra.MvPolynomial.Degrees

/-! The actual original-source correlated pencil, in canonical rho/lambda/y
variable order. Its source, stability and degree hypotheses are discharged. -/
namespace Schett.ActualCorrelatedSource

open MvPolynomial RealRooted
open Schett.PhysicalParameters Schett.MarkedSidePolynomial
open Schett.CorrelatedPhysicalSource Schett.ElementarySymmetricSource Schett.NegativeRootFactors
open Schett.FiniteCoefficientFunctional

noncomputable def source (a b i : Nat) : MvPolynomial (Fin 3) ℂ := complexifyMv (physicalF a b i)
noncomputable def physicalH (a b i : Nat) : MvPolynomial Schett.CorrelatedHomogeneousLift.Bivar ℂ :=
  Schett.CorrelatedHomogeneousLift.h (kappa a b i) (source a b i)
noncomputable def physicalJ (a b i : Nat) : MvPolynomial Schett.CorrelatedHomogeneousLift.Bivar ℂ :=
  Schett.CorrelatedHomogeneousLift.j (kappa a b i) (gamma a b i) (source a b i)
noncomputable def physicalL (a b i : Nat) : MvPolynomial Schett.CorrelatedHomogeneousLift.Bivar ℂ :=
  Schett.CorrelatedHomogeneousLift.L (remaining a b i) (kappa a b i) (gamma a b i) (source a b i)
noncomputable def physicalPencilOption (a b i : Nat) :
    MvPolynomial (Option Schett.CorrelatedHomogeneousLift.Bivar) ℂ :=
  rename some (physicalH a b i)+X none*rename some (physicalL a b i)

def pencilIndex : Option Schett.CorrelatedHomogeneousLift.Bivar→Fin 3
  | none => 2
  | some none => 0
  | some (some ()) => 1

noncomputable def physicalPencil (a b i : Nat) : MvPolynomial (Fin 3) ℂ :=
  rename pencilIndex (physicalPencilOption a b i)

 theorem source_homogeneous (a b i : Nat) (ha : 0 < a) (hB : 1 ≤ oddCount a b i)
    (hsupport : i+1 ≤ (a+b)/2) : (source a b i).IsHomogeneous (remaining a b i) :=
  (physicalF_isHomogeneous a b i ha hB hsupport).map Complex.ofRealHom

 theorem source_stable (a b i : Nat) (ha : 0 < a) (hB : 1 ≤ oddCount a b i)
    (hsupport : i+1 ≤ (a+b)/2) : MvRightHalfPlaneStable (source a b i) :=
  physicalF_right_stable a b i ha hB hsupport

 theorem weighted_colour_degree_le {τ σ : Type*} [Fintype τ] [DecidableEq σ]
    (K : Nat) (coeffs : τ→ℝ) (colour : τ→σ) (d : σ) :
    (weighted K coeffs colour).degreeOf d ≤ ∑q : τ, if colour q=d then 1 else 0 := by
  classical
  rw [weighted_eq_sum]
  apply (degreeOf_sum_le d _ _).trans
  apply Finset.sup_le
  intro s hs
  apply (degreeOf_prod_le d _ _).trans
  calc
    ∑q∈s, (C (coeffs q)*X (colour q)).degreeOf d ≤
        ∑q∈s, if colour q=d then 1 else 0 := by
      apply Finset.sum_le_sum
      intro q hq
      simpa only [degreeOf_X,eq_comm] using degreeOf_C_mul_le (X (colour q)) d (coeffs q)
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ s) (by intros; omega)

 theorem source_marker_degree (a b i : Nat) (ha : 0 < a) (hB : 1 ≤ oddCount a b i)
    (hsupport : i+1 ≤ (a+b)/2) : (source a b i).degreeOf 2 ≤ markerDegree a b i := by
  have hφ := Schett.PositiveMarkedSide.physicalPhi_splits a b i ha hB hsupport
  have hφneg := Schett.PositiveMarkedSide.physicalPhi_roots_neg a b i ha hB hsupport
  have hcount : (∑q : SourceIndex (originalSide a) (physicalPhi a b i),
      if sourceColour (originalSide a) (physicalPhi a b i) q=2 then 1 else 0)=
        (physicalPhi a b i).natDegree := by
    simp [SourceIndex,sourceColour,Fintype.sum_sum_type,rootIndex_card _ hφ]
  have hreal : (physicalF a b i).degreeOf 2 ≤ markerDegree a b i := by
    rw [physicalF,extraction_factorization _ _ (originalSide_splits a) hφ
      (originalSide_roots_neg a) hφneg]
    apply (degreeOf_C_mul_le _ _ _).trans
    have hw := weighted_colour_degree_le (remaining a b i)
      (sourceWeight (originalSide a) (physicalPhi a b i))
      (sourceColour (originalSide a) (physicalPhi a b i)) 2
    rw [hcount,Schett.PositiveMarkedSide.physicalPhi_natDegree a b i ha hB hsupport] at hw
    exact hw
  have hmap : (source a b i).degreeOf 2=(physicalF a b i).degreeOf 2 := by
    simp only [source,complexifyMv,degreeOf,degrees_map_of_injective _ Complex.ofRealHom.injective]
  rwa [hmap]

 theorem physical_radius_positive (a b i : Nat) (ha : 0 < a) (hsupport : i+1 ≤ (a+b)/2) :
    1 ≤ remaining a b i+kappa a b i := by
  have hpar := original_parameter_identities a b i ha hsupport
  have h1 := hpar.2.2.2.2.2.2.2.2.1
  have h2 := hpar.2.2.2.2.2.2.2.2.2.1
  omega

 theorem physicalJ_numerator (a b i : Nat) :
    Schett.CorrelatedHomogeneousLift.rho*physicalJ a b i=
      C (gamma a b i : ℂ)*physicalH a b i+
        Schett.CorrelatedHomogeneousLift.marker*pderiv (some ()) (physicalH a b i) :=
  Schett.CorrelatedHomogeneousLift.j_numerator_identity _ _ (alpha a) rfl _

 theorem physicalL_identity (a b i : Nat) :
    physicalL a b i=(1-Schett.CorrelatedHomogeneousLift.rho^2)*pderiv none (physicalH a b i)+
      C (Schett.PhysicalParameters.weight a b i : ℂ)*Schett.CorrelatedHomogeneousLift.rho*physicalH a b i-
        (Schett.CorrelatedHomogeneousLift.rho^2+1)*physicalJ a b i := rfl

 theorem physicalPencilOption_stable (a b i : Nat) (ha : 0 < a) (hB : 1 ≤ oddCount a b i)
    (hsupport : i+1 ≤ (a+b)/2) : MvRightHalfPlaneStable (physicalPencilOption a b i) :=
  Schett.CorrelatedHomogeneousLift.pencil_right_stable _ _ _ (alpha a) rfl _
    (source_homogeneous a b i ha hB hsupport) (source_stable a b i ha hB hsupport)

 theorem physicalPencil_stable (a b i : Nat) (ha : 0 < a) (hB : 1 ≤ oddCount a b i)
    (hsupport : i+1 ≤ (a+b)/2) : MvRightHalfPlaneStable (physicalPencil a b i) := by
  intro z hz
  rw [physicalPencil,eval_rename]
  exact physicalPencilOption_stable a b i ha hB hsupport (z∘pencilIndex) (fun q=>hz (pencilIndex q))

 theorem physicalH_rho_degree (a b i : Nat) (ha : 0 < a) (hB : 1 ≤ oddCount a b i)
    (hsupport : i+1 ≤ (a+b)/2) : (physicalH a b i).degreeOf none ≤ Schett.PhysicalParameters.weight a b i :=
  (Schett.CorrelatedHomogeneousLift.h_rho_degree _ _ _ (source_homogeneous a b i ha hB hsupport)).trans
    (by unfold Schett.PhysicalParameters.weight; omega)

 theorem physicalL_rho_degree (a b i : Nat) (ha : 0 < a) (hB : 1 ≤ oddCount a b i)
    (hsupport : i+1 ≤ (a+b)/2) : (physicalL a b i).degreeOf none ≤ Schett.PhysicalParameters.weight a b i :=
  Schett.CorrelatedHomogeneousLift.L_rho_degree _ _ _ (alpha a) rfl
    (physical_radius_positive a b i ha hsupport) _ (source_homogeneous a b i ha hB hsupport)

 theorem physicalH_marker_degree (a b i : Nat) (ha : 0 < a) (hB : 1 ≤ oddCount a b i)
    (hsupport : i+1 ≤ (a+b)/2) : (physicalH a b i).degreeOf (some ()) ≤ markerDegree a b i :=
  Schett.CorrelatedHomogeneousLift.h_marker_degree _ _ _ (source_marker_degree a b i ha hB hsupport)

 theorem physicalL_marker_degree (a b i : Nat) (ha : 0 < a) (hB : 1 ≤ oddCount a b i)
    (hsupport : i+1 ≤ (a+b)/2) : (physicalL a b i).degreeOf (some ()) ≤ markerDegree a b i :=
  Schett.CorrelatedHomogeneousLift.L_marker_degree _ _ _ _ _ (source_marker_degree a b i ha hB hsupport)

 theorem option_pencil_degree_some (H G : MvPolynomial Schett.CorrelatedHomogeneousLift.Bivar ℂ)
    (q : Schett.CorrelatedHomogeneousLift.Bivar) (n : Nat) (hH : H.degreeOf q ≤ n) (hG : G.degreeOf q ≤ n) :
    (rename some H+X none*rename some G).degreeOf (some q) ≤ n := by
  classical
  have h1 : (rename some H : MvPolynomial (Option Schett.CorrelatedHomogeneousLift.Bivar) ℂ).degreeOf (some q) ≤ n := by
    rwa [degreeOf_rename_of_injective (Option.some_injective _) q]
  have h2 : (rename some G : MvPolynomial (Option Schett.CorrelatedHomogeneousLift.Bivar) ℂ).degreeOf (some q) ≤ n := by
    rwa [degreeOf_rename_of_injective (Option.some_injective _) q]
  have hx : (X none : MvPolynomial (Option Schett.CorrelatedHomogeneousLift.Bivar) ℂ).degreeOf (some q)=0 := by
    simp [degreeOf_X]
  have hp : (X none*rename some G).degreeOf (some q) ≤ n := by
    apply (degreeOf_mul_le (some q) (X none) (rename some G)).trans
    rw [hx,zero_add]
    exact h2
  exact (degreeOf_add_le (some q) _ _).trans (max_le h1 hp)

 theorem option_pencil_degree_none (H G : MvPolynomial Schett.CorrelatedHomogeneousLift.Bivar ℂ) :
    (rename some H+X none*rename some G).degreeOf none ≤ 1 := by
  classical
  have h1 : (rename some H : MvPolynomial (Option Schett.CorrelatedHomogeneousLift.Bivar) ℂ).degreeOf none=0 :=
    degreeOf_rename_eq_zero_of_notMem_range _ _ (by simp)
  have h2 : (rename some G : MvPolynomial (Option Schett.CorrelatedHomogeneousLift.Bivar) ℂ).degreeOf none=0 :=
    degreeOf_rename_eq_zero_of_notMem_range _ _ (by simp)
  have hx : (X none : MvPolynomial (Option Schett.CorrelatedHomogeneousLift.Bivar) ℂ).degreeOf none=1 := by simp
  have hp : (X none*rename some G).degreeOf none ≤ 1 := by
    simpa only [hx,h2,Nat.add_zero] using degreeOf_mul_le none (X none) (rename some G)
  exact (degreeOf_add_le none _ _).trans (max_le (by rw [h1]; omega) hp)

 theorem pencilIndex_injective : Function.Injective pencilIndex := by
  intro i j hij
  rcases i with _ | (_ | ⟨⟩) <;> rcases j with _ | (_ | ⟨⟩) <;> simp_all [pencilIndex]

 theorem physicalPencil_rho_degree (a b i : Nat) (ha : 0 < a) (hB : 1 ≤ oddCount a b i)
    (hsupport : i+1 ≤ (a+b)/2) : (physicalPencil a b i).degreeOf 0 ≤ Schett.PhysicalParameters.weight a b i := by
  change (rename pencilIndex (physicalPencilOption a b i)).degreeOf (pencilIndex (some none)) ≤ _
  rw [degreeOf_rename_of_injective pencilIndex_injective]
  exact option_pencil_degree_some _ _ _ _ (physicalH_rho_degree a b i ha hB hsupport)
    (physicalL_rho_degree a b i ha hB hsupport)

 theorem physicalPencil_marker_degree (a b i : Nat) (ha : 0 < a) (hB : 1 ≤ oddCount a b i)
    (hsupport : i+1 ≤ (a+b)/2) : (physicalPencil a b i).degreeOf 1 ≤ markerDegree a b i := by
  change (rename pencilIndex (physicalPencilOption a b i)).degreeOf (pencilIndex (some (some ()))) ≤ _
  rw [degreeOf_rename_of_injective pencilIndex_injective]
  exact option_pencil_degree_some _ _ _ _ (physicalH_marker_degree a b i ha hB hsupport)
    (physicalL_marker_degree a b i ha hB hsupport)

 theorem physicalPencil_y_degree (a b i : Nat) : (physicalPencil a b i).degreeOf 2 ≤ 1 := by
  change (rename pencilIndex (physicalPencilOption a b i)).degreeOf (pencilIndex none) ≤ _
  rw [degreeOf_rename_of_injective pencilIndex_injective]
  exact option_pencil_degree_none _ _

theorem physical_radius_identity (a b i : Nat) (ha : 0 < a) (hsupport : i+1 ≤ (a+b)/2) :
    radiusDegree a b i=remaining a b i+kappa a b i := by
  rcases original_parameter_identities a b i ha hsupport with
    ⟨_,_,_,_,_,_,_,_,_,_,_,_,hR,_,_,_⟩
  exact hR

theorem physicalH_eval_formula (a b i : Nat) (r t : ℂ) :
    eval (fun q=>Option.elim q r (fun _=>t)) (physicalH a b i)=
      r^(kappa a b i)*eval ![r^2,1,2*t*r] (source a b i) := by
  rw [physicalH,Schett.CorrelatedHomogeneousLift.h,map_mul,eval_pow]
  simp only [Schett.CorrelatedHomogeneousLift.rho,eval_X,Option.elim_none]
  rw [Schett.CorrelatedHomogeneousLift.eval_pullback]

theorem physicalH_eval_homogeneous (a b i : Nat) (ha : 0 < a) (hB : 1 ≤ oddCount a b i)
    (hsupport : i+1 ≤ (a+b)/2) (r t : ℂ) (hr : r≠0) :
    eval (fun q=>Option.elim q r (fun _=>t)) (physicalH a b i)=
      r^(radiusDegree a b i)*eval (Schett.CorrelatedHomogeneousLift.point r t) (source a b i) := by
  rw [physical_radius_identity a b i ha hsupport]
  exact Schett.CorrelatedHomogeneousLift.eval_h_homogeneous _ _ _
    (source_homogeneous a b i ha hB hsupport) r t hr

end Schett.ActualCorrelatedSource
