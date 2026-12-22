import Schett.PositiveMarkedSide
import Schett.NegativeRootFactors
import Schett.ElementarySymmetricSource
import Schett.RightHalfPlaneLogDerivative
import RealRooted.Mathlib.RingTheory.MvPolynomial.EulerIdentity

/-! The original correlated homogeneous source, with literal coefficient
extraction from the original side polynomial and actual marked phi. -/
namespace Schett.CorrelatedPhysicalSource

open Polynomial RealRooted
open Schett.SidePolynomials Schett.MarkedSidePolynomial Schett.PhysicalParameters
open Schett.NegativeRootFactors Schett.ElementarySymmetricSource
open Schett.FiniteCoefficientFunctional

abbrev Three := Fin 3
noncomputable def u : MvPolynomial Three ℝ := MvPolynomial.X 0
noncomputable def v : MvPolynomial Three ℝ := MvPolynomial.X 1
noncomputable def w : MvPolynomial Three ℝ := MvPolynomial.X 2

noncomputable def originalSide (a : Nat) : ℝ[X] :=
  if alpha a=0 then evenSide (halfA a) else oddSide (halfA a)

 theorem originalSide_splits (a : Nat) : (originalSide a).Splits := by
  unfold originalSide
  split_ifs
  · exact evenSide_splits _
  · exact oddSide_splits _

 theorem originalSide_natDegree (a : Nat) : (originalSide a).natDegree=halfA a := by
  unfold originalSide
  split_ifs <;> simp only [evenSide_natDegree, oddSide_natDegree]

 theorem originalSide_roots_neg (a : Nat) (x : ℝ) (hx : (originalSide a).IsRoot x) : x < 0 := by
  unfold originalSide at hx
  split_ifs at hx
  · exact evenSide_roots_neg _ x hx
  · exact oddSide_roots_neg _ x hx

 theorem originalSide_coeff_zero_pos (a : Nat) : 0 < (originalSide a).coeff 0 := by
  rw [Polynomial.coeff_zero_eq_eval_zero]
  unfold originalSide
  split_ifs
  · linarith [(evenSide_eval_ge_two 0 (le_refl _) (halfA a)).1]
  · linarith [(oddSide_eval_ge_one 0 (le_refl _) (halfA a)).1]

/-- Literal substitution p(V z), over the polynomial coefficient ring. -/
noncomputable def scaleInZ (p : ℝ[X]) (V : MvPolynomial Three ℝ) :
    (MvPolynomial Three ℝ)[X] :=
  Polynomial.eval₂ (Polynomial.C.comp MvPolynomial.C) (Polynomial.C V*X) p

/-- The actual product from paper §3, before extracting z^K. -/
noncomputable def generating (P φ : ℝ[X]) : (MvPolynomial Three ℝ)[X] :=
  scaleInZ φ w*scaleInZ P (MvPolynomial.C 2*u)*scaleInZ P (MvPolynomial.C 2*v)

noncomputable def extraction (P φ : ℝ[X]) (K : Nat) : MvPolynomial Three ℝ :=
  (generating P φ).coeff K

noncomputable def physicalF (a b i : Nat) : MvPolynomial Three ℝ :=
  extraction (originalSide a) (physicalPhi a b i) (remaining a b i)

 theorem scaleInZ_factorization (p : ℝ[X]) (hp : p.Splits)
    (hneg : ∀x, p.IsRoot x → x < 0) (V : MvPolynomial Three ℝ) :
    scaleInZ p V=Polynomial.C (MvPolynomial.C (p.coeff 0))*
      ∏i : RootIndex p, (1+Polynomial.C (MvPolynomial.C (weight p i)*V)*X) := by
  have h := congrArg (fun q : ℝ[X] => scaleInZ q V) (normalized_factorization p hp hneg)
  simp only [scaleInZ, Polynomial.eval₂_mul, Polynomial.eval₂_C,
    Polynomial.eval₂_finsetProd, Polynomial.eval₂_add, Polynomial.eval₂_one,
    Polynomial.eval₂_X, RingHom.comp_apply] at h
  change Polynomial.eval₂ (Polynomial.C.comp MvPolynomial.C) (Polynomial.C V*X) p=_
  rw [h]
  apply congrArg (fun q : (MvPolynomial Three ℝ)[X] =>
    Polynomial.C (MvPolynomial.C (p.coeff 0))*q)
  apply Finset.prod_congr rfl
  intro i hi
  rw [← mul_assoc, ← Polynomial.C_mul]

 theorem scaleInZ_two_factorization (p : ℝ[X]) (hp : p.Splits)
    (hneg : ∀x, p.IsRoot x → x < 0) (j : Three) :
    scaleInZ p (MvPolynomial.C 2*MvPolynomial.X j)=Polynomial.C (MvPolynomial.C (p.coeff 0))*
      ∏i : RootIndex p, (1+Polynomial.C (MvPolynomial.C (2*weight p i)*MvPolynomial.X j)*X) := by
  rw [scaleInZ_factorization p hp hneg]
  apply congrArg (fun q : (MvPolynomial Three ℝ)[X] =>
    Polynomial.C (MvPolynomial.C (p.coeff 0))*q)
  apply Finset.prod_congr rfl
  intro i hi
  simp only [map_mul]
  ring

abbrev SourceIndex (P φ : ℝ[X]) := RootIndex φ ⊕ (RootIndex P ⊕ RootIndex P)

noncomputable def sourceWeight (P φ : ℝ[X]) : SourceIndex P φ→ℝ
  | .inl i => weight φ i
  | .inr (.inl i) => 2*weight P i
  | .inr (.inr i) => 2*weight P i

def sourceColour (P φ : ℝ[X]) : SourceIndex P φ→Three
  | .inl _ => 2
  | .inr (.inl _) => 0
  | .inr (.inr _) => 1

 theorem sourceWeight_pos (P φ : ℝ[X]) (hP : ∀x, P.IsRoot x → x < 0)
    (hφ : ∀x, φ.IsRoot x → x < 0) (i : SourceIndex P φ) :
    0 < sourceWeight P φ i := by
  rcases i with i | i
  · exact weight_pos φ hφ i
  · rcases i with i | i <;> exact mul_pos (by norm_num) (weight_pos P hP i)

 theorem generating_factorization (P φ : ℝ[X]) (hPs : P.Splits) (hφs : φ.Splits)
    (hP : ∀x, P.IsRoot x → x < 0) (hφ : ∀x, φ.IsRoot x → x < 0) :
    generating P φ=Polynomial.C (MvPolynomial.C (φ.coeff 0*(P.coeff 0)^2))*
      ∏i : SourceIndex P φ,
        (1+Polynomial.C (MvPolynomial.C (sourceWeight P φ i)*MvPolynomial.X (sourceColour P φ i))*X) := by
  rw [generating, scaleInZ_factorization φ hφs hφ,
    show MvPolynomial.C 2*u=MvPolynomial.C 2*MvPolynomial.X 0 from rfl,
    scaleInZ_two_factorization P hPs hP 0,
    show MvPolynomial.C 2*v=MvPolynomial.C 2*MvPolynomial.X 1 from rfl,
    scaleInZ_two_factorization P hPs hP 1]
  simp only [w, Fintype.prod_sum_type, sourceWeight, sourceColour, map_mul, map_pow]
  ring

 theorem extraction_factorization (P φ : ℝ[X]) (hPs : P.Splits) (hφs : φ.Splits)
    (hP : ∀x, P.IsRoot x → x < 0) (hφ : ∀x, φ.IsRoot x → x < 0) (K : Nat) :
    extraction P φ K=MvPolynomial.C (φ.coeff 0*(P.coeff 0)^2)*
      weighted K (sourceWeight P φ) (sourceColour P φ) := by
  rw [extraction, generating_factorization P φ hPs hφs hP hφ,
    Polynomial.coeff_C_mul, coefficient_product_weighted]

theorem extraction_isHomogeneous (P φ : ℝ[X]) (hPs : P.Splits) (hφs : φ.Splits)
    (hP : ∀x, P.IsRoot x → x < 0) (hφ : ∀x, φ.IsRoot x → x < 0) (K : Nat) :
    (extraction P φ K).IsHomogeneous K := by
  rw [extraction_factorization P φ hPs hφs hP hφ]
  simpa only [zero_add] using (MvPolynomial.isHomogeneous_C _ _).mul
    (weighted_isHomogeneous K (sourceWeight P φ) (sourceColour P φ))

theorem extraction_nonneg (P φ : ℝ[X]) (hPs : P.Splits) (hφs : φ.Splits)
    (hP : ∀x, P.IsRoot x → x < 0) (hφ : ∀x, φ.IsRoot x → x < 0)
    (hP0 : 0 < P.coeff 0) (hφ0 : 0 < φ.coeff 0) (K : Nat) :
    MvPolynomial.HasNonnegCoeffs (extraction P φ K) := by
  rw [extraction_factorization P φ hPs hφs hP hφ]
  exact (MvPolynomial.HasNonnegCoeffs.C (mul_pos hφ0 (sq_pos_of_pos hP0)).le).mul
    (weighted_nonneg K (sourceWeight P φ) (fun i=>(sourceWeight_pos P φ hP hφ i).le)
      (sourceColour P φ))

theorem extraction_right_stable (P φ : ℝ[X]) (hPs : P.Splits) (hφs : φ.Splits)
    (hP : ∀x, P.IsRoot x → x < 0) (hφ : ∀x, φ.IsRoot x → x < 0)
    (hP0 : 0 < P.coeff 0) (hφ0 : 0 < φ.coeff 0) (K : Nat)
    (hK : K ≤ Fintype.card (SourceIndex P φ)) :
    MvRightHalfPlaneStable (complexifyMv (extraction P φ K)) := by
  have hw := weighted_right_stable K hK (sourceWeight P φ) (sourceWeight_pos P φ hP hφ)
    (sourceColour P φ)
  rw [extraction_factorization P φ hPs hφs hP hφ]
  have heq : complexifyMv (MvPolynomial.C (φ.coeff 0*(P.coeff 0)^2)*
        weighted K (sourceWeight P φ) (sourceColour P φ))=
      MvPolynomial.C ((φ.coeff 0*(P.coeff 0)^2 : ℝ) : ℂ)*
        weighted K (fun j=>(sourceWeight P φ j : ℂ)) (sourceColour P φ) := by
    rw [complexifyMv, map_mul, MvPolynomial.map_C]
    change _=MvPolynomial.C _*_
    rw [← complexifyMv, complexify_weighted]
    rfl
  rw [heq]
  intro z hz
  rw [MvPolynomial.eval_mul, MvPolynomial.eval_C]
  exact mul_ne_zero (by exact_mod_cast (mul_pos hφ0 (sq_pos_of_pos hP0)).ne') (hw z hz)

theorem physical_source_card_bound (a b i : Nat) (ha : 0 < a)
    (hB : 1 ≤ oddCount a b i) (hsupport : i+1 ≤ (a+b)/2) :
    remaining a b i ≤ Fintype.card (SourceIndex (originalSide a) (physicalPhi a b i)) := by
  simp only [SourceIndex, Fintype.card_sum,
    rootIndex_card _ (originalSide_splits a),
    rootIndex_card _ (Schett.PositiveMarkedSide.physicalPhi_splits a b i ha hB hsupport),
    originalSide_natDegree]
  unfold remaining
  omega

/-- Actual coefficient source F, with no stability premise on F or its factors. -/
theorem physicalF_right_stable (a b i : Nat) (ha : 0 < a)
    (hB : 1 ≤ oddCount a b i) (hsupport : i+1 ≤ (a+b)/2) :
    MvRightHalfPlaneStable (complexifyMv (physicalF a b i)) := by
  apply extraction_right_stable _ _ (originalSide_splits a)
    (Schett.PositiveMarkedSide.physicalPhi_splits a b i ha hB hsupport)
    (originalSide_roots_neg a) (Schett.PositiveMarkedSide.physicalPhi_roots_neg a b i ha hB hsupport)
    (originalSide_coeff_zero_pos a)
    (Schett.PositiveMarkedSide.physicalPhi_coeff_zero_pos a b i ha hB hsupport)
  exact physical_source_card_bound a b i ha hB hsupport

theorem physicalF_nonneg (a b i : Nat) (ha : 0 < a)
    (hB : 1 ≤ oddCount a b i) (hsupport : i+1 ≤ (a+b)/2) :
    MvPolynomial.HasNonnegCoeffs (physicalF a b i) :=
  extraction_nonneg _ _ (originalSide_splits a)
    (Schett.PositiveMarkedSide.physicalPhi_splits a b i ha hB hsupport)
    (originalSide_roots_neg a) (Schett.PositiveMarkedSide.physicalPhi_roots_neg a b i ha hB hsupport)
    (originalSide_coeff_zero_pos a)
    (Schett.PositiveMarkedSide.physicalPhi_coeff_zero_pos a b i ha hB hsupport) _

theorem physicalF_isHomogeneous (a b i : Nat) (ha : 0 < a)
    (hB : 1 ≤ oddCount a b i) (hsupport : i+1 ≤ (a+b)/2) :
    (physicalF a b i).IsHomogeneous (remaining a b i) :=
  extraction_isHomogeneous _ _ (originalSide_splits a)
    (Schett.PositiveMarkedSide.physicalPhi_splits a b i ha hB hsupport)
    (originalSide_roots_neg a) (Schett.PositiveMarkedSide.physicalPhi_roots_neg a b i ha hB hsupport) _

end Schett.CorrelatedPhysicalSource
