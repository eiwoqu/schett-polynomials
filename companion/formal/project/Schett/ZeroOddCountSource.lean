import Schett.CorrelatedPhysicalSource
import Schett.HomogeneousMobiusSource

/-! The actual unmarked source in the zero odd-count branch. No negative
order derivative is used: its literal finite marking equals originalF. -/
namespace Schett.ZeroOddCountSource

open Polynomial RealRooted
open Schett.PhysicalParameters Schett.MarkedSidePolynomial Schett.NegativeRootFactors
open Schett.CorrelatedPhysicalSource Schett.FiniteCoefficientFunctional

theorem remaining_zero (a b : ℕ) : remaining a b 0=halfA a := by
  simp [remaining,removed]

theorem physicalPhi_eq_originalF (a b : ℕ) (hB : oddCount a b 0=0) :
    physicalPhi a b 0=originalF a := by
  unfold physicalPhi
  simp only [hB,Nat.zero_sub,removed]
  ext j
  rw [phi_coeff _ _ _ _ _ (by simp)]
  simp

theorem physicalF_eq_extraction (a b : ℕ) (hB : oddCount a b 0=0) :
    physicalF a b 0=extraction (originalSide a) (originalF a) (halfA a) := by
  rw [physicalF,remaining_zero,physicalPhi_eq_originalF a b hB]

theorem physicalF_stable (a b : ℕ) (ha : 0<a) (hB : oddCount a b 0=0) :
    MvRightHalfPlaneStable (complexifyMv (physicalF a b 0)) := by
  rw [physicalF_eq_extraction a b hB]
  apply extraction_right_stable _ _ (originalSide_splits a) (originalF_splits a)
    (originalSide_roots_neg a) (originalF_roots_neg a ha) (originalSide_coeff_zero_pos a)
    (originalF_coeff_pos a 0 ha (Nat.zero_le _))
  simp only [SourceIndex,Fintype.card_sum,rootIndex_card _ (originalSide_splits a),
    rootIndex_card _ (originalF_splits a),originalSide_natDegree]
  omega

theorem physicalF_homogeneous (a b : ℕ) (ha : 0<a) (hB : oddCount a b 0=0) :
    (complexifyMv (physicalF a b 0)).IsHomogeneous (halfA a) := by
  rw [physicalF_eq_extraction a b hB]
  exact (extraction_isHomogeneous _ _ (originalSide_splits a) (originalF_splits a)
    (originalSide_roots_neg a) (originalF_roots_neg a ha) (halfA a)).map (algebraMap ℝ ℂ)

theorem physical_seed_stable (a b : ℕ) (ha : 0<a) (hB : oddCount a b 0=0) :
    MvRightHalfPlaneStable
      (Schett.HomogeneousMobiusSource.seed (complexifyMv (physicalF a b 0))) :=
  Schett.HomogeneousMobiusSource.seed_stable (halfA a) _
    (physicalF_homogeneous a b ha hB) (physicalF_stable a b ha hB)

theorem physical_seed_degree (a b : ℕ) (ha : 0<a) (hB : oddCount a b 0=0) :
    (Schett.HomogeneousMobiusSource.seed (complexifyMv (physicalF a b 0))).degreeOf none≤
      3*halfA a+2 :=
  Schett.HomogeneousMobiusSource.seed_degree (halfA a) _ (physicalF_homogeneous a b ha hB)

theorem actual_contraction_stable_or_zero (a b : ℕ) (ha : 0<a)
    (hB : oddCount a b 0=0) :
    MvRightHalfPlaneStableOrZero
      (Schett.ZeroOddCountContraction.contraction (halfA a) (halfTail a b)
        (Schett.HomogeneousMobiusSource.seed (complexifyMv (physicalF a b 0)))) :=
  Schett.HomogeneousMobiusSource.seed_contraction_stable_or_zero (halfA a) (halfTail a b) _
    (physicalF_homogeneous a b ha hB) (physicalF_stable a b ha hB)

theorem zero_oddCount_iff (a b i : ℕ) : oddCount a b i=0 ↔ i=0 ∧ epsilon a b=1 := by
  unfold oddCount epsilon
  omega

theorem zero_extraction_boundary (a b : ℕ) (hb : 0<b) (hB : oddCount a b 0=0)
    (hC : halfTail a b=0) : alpha a=0 ∧ b=1 := by
  simp only [halfTail,alpha,oddCount,epsilon] at *
  omega

end Schett.ZeroOddCountSource
