import Schett.FiniteCoefficientFunctional
import RealRooted.Polarization
import RealRooted.Mathlib.RingTheory.MvPolynomial.Symmetric.Homogeneous
import RealRooted.Mathlib.Algebra.MvPolynomial.Homogenize
import Mathlib.RingTheory.Polynomial.Vieta

/-! Weighted elementary symmetric extraction from literal finite products. -/
namespace Schett.ElementarySymmetricSource

open Polynomial RealRooted
open Schett.FiniteCoefficientFunctional

/-- Elementary symmetric stability follows directly from the already checked
polarization theorem applied to X^K. -/
theorem esymm_upper_stable (N K : Nat) (hK : K ≤ N) :
    MvUpperHalfPlaneStable (MvPolynomial.esymm (Fin N) ℂ K) := by
  have hpow : ∀ z : ℂ, 0 < z.im → (Polynomial.X^K : ℂ[X]).eval z≠0 := by
    simp only [Polynomial.eval_pow, Polynomial.eval_X]
    intro z hz
    apply pow_ne_zero
    intro h
    simp only [h, Complex.zero_im] at hz
    linarith
  have h := mvUpperHalfPlaneStable_polarization
    (p := (Polynomial.X^K : ℂ[X])) (by simpa using hK) hpow
  rw [polarization_X_pow hK] at h
  intro z hz hzero
  apply h z hz
  simp only [MvPolynomial.eval_mul, MvPolynomial.eval_C]
  rw [hzero, mul_zero]

theorem esymm_right_stable (N K : Nat) (hK : K ≤ N) :
    MvRightHalfPlaneStable (MvPolynomial.esymm (Fin N) ℂ K) := by
  intro z hz
  have h := esymm_upper_stable N K hK (fun i=>Complex.I*z i)
    (fun i=>by
      change 0 < (Complex.I*z i).im
      simpa only [Complex.mul_im, Complex.I_re, Complex.I_im,
        zero_mul, one_mul, zero_add] using hz i)
  rw [(MvPolynomial.isHomogeneous_esymm K).eval_smul] at h
  exact right_ne_zero_of_mul h

theorem esymm_right_stable_any (τ : Type*) [Fintype τ] (K : Nat)
    (hK : K ≤ Fintype.card τ) :
    MvRightHalfPlaneStable (MvPolynomial.esymm τ ℂ K) := by
  classical
  let e : τ≃Fin (Fintype.card τ) := Fintype.equivFin τ
  intro z hz
  have h := esymm_right_stable (Fintype.card τ) K hK (fun i=>z (e.symm i))
    (fun i=>hz (e.symm i))
  rw [← MvPolynomial.rename_esymm τ ℂ K e, MvPolynomial.eval_rename] at h
  simpa only [Function.comp_def, Equiv.symm_apply_apply] using h

noncomputable def weighted {R τ σ : Type*} [CommSemiring R] [Fintype τ]
    (K : Nat) (w : τ→R) (colour : τ→σ) : MvPolynomial σ R :=
  MvPolynomial.bind₁ (fun i=>MvPolynomial.C (w i)*MvPolynomial.X (colour i))
    (MvPolynomial.esymm (τ) R K)

 theorem weighted_isHomogeneous {R τ σ : Type*} [CommSemiring R] [Fintype τ]
    (K : Nat) (w : τ→R) (colour : τ→σ) :
    (weighted K w colour).IsHomogeneous K := by
  change (MvPolynomial.aeval
    (fun i=>MvPolynomial.C (w i)*MvPolynomial.X (colour i))
      (MvPolynomial.esymm (τ) R K)).IsHomogeneous K
  simpa only [one_mul] using (MvPolynomial.isHomogeneous_esymm K).aeval
    (fun i=>MvPolynomial.C (w i)*MvPolynomial.X (colour i))
    (fun i=>MvPolynomial.isHomogeneous_C_mul_X (w i) (colour i))

 theorem eval_weighted {R τ σ : Type*} [CommSemiring R] [Fintype τ]
    (K : Nat) (w : τ→R) (colour : τ→σ) (z : σ→R) :
    MvPolynomial.eval z (weighted K w colour)=
      MvPolynomial.eval (fun i=>w i*z (colour i)) (MvPolynomial.esymm (τ) R K) := by
  change MvPolynomial.eval z (MvPolynomial.eval₂ MvPolynomial.C
    (fun i=>MvPolynomial.C (w i)*MvPolynomial.X (colour i))
      (MvPolynomial.esymm (τ) R K))=_
  have he := (MvPolynomial.eval_assoc
    (fun i=>MvPolynomial.C (w i)*MvPolynomial.X (colour i)) z
      (MvPolynomial.esymm (τ) R K)).symm
  have hfun : (fun i=>w i*z (colour i))=
      (MvPolynomial.eval z∘(fun i=>MvPolynomial.C (w i)*MvPolynomial.X (colour i))) := by
    funext i
    dsimp only [Function.comp_def]
    rw [map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X]
  rw [hfun]
  exact he


 theorem weighted_right_stable {τ σ : Type*} [Fintype τ] (K : Nat) (hK : K ≤ Fintype.card τ)
    (w : τ→ℝ) (hw : ∀i, 0 < w i) (colour : τ→σ) :
    MvRightHalfPlaneStable (weighted K (fun i=>(w i : ℂ)) colour) := by
  intro z hz
  rw [eval_weighted]
  apply esymm_right_stable_any τ K hK
  intro i
  simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  exact mul_pos (hw i) (hz (colour i))

/-- Literal [z^K] extraction of a finite product of (1+a_i z) is its
weighted elementary symmetric value, with no stability hypothesis. -/
theorem coeff_product_one_add {R τ : Type*} [CommSemiring R] [Fintype τ] (K : Nat) (a : τ→R) :
    (∏i : τ, (1+Polynomial.C (a i)*Polynomial.X)).coeff K=
      MvPolynomial.eval a (MvPolynomial.esymm (τ) R K) := by
  classical
  rw [Finset.prod_one_add, Polynomial.finsetSum_coeff]
  simp only [MvPolynomial.esymm, MvPolynomial.eval_sum,
    Finset.powersetCard_eq_filter, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro s hs
  have hprod : (∏i∈s, Polynomial.C (a i)*Polynomial.X : R[X])=
      Polynomial.C (∏i∈s, a i)*Polynomial.X^s.card := by
    rw [Finset.prod_mul_distrib, ← map_prod, Finset.prod_const]
  rw [hprod, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
  by_cases hcard : s.card=K
  · simp only [hcard, ite_true, eq_self, mul_one]
    symm
    rw [map_prod]
    simp only [MvPolynomial.eval_X]
  · simp only [hcard, Ne.symm hcard, ite_false, mul_zero]
    exact (map_zero (MvPolynomial.eval a)).symm

theorem weighted_eq_sum {R τ σ : Type*} [CommSemiring R] [Fintype τ]
    (K : Nat) (w : τ→R) (colour : τ→σ) :
    weighted K w colour=∑s∈Finset.univ.powersetCard K, ∏i∈s,
      MvPolynomial.C (w i)*MvPolynomial.X (colour i) := by
  classical
  simp only [weighted, MvPolynomial.esymm, map_sum, map_prod, MvPolynomial.bind₁_X_right]

theorem eval_esymm {R τ : Type*} [CommSemiring R] [Fintype τ]
    (K : Nat) (a : τ→R) :
    MvPolynomial.eval a (MvPolynomial.esymm τ R K)=
      ∑s∈Finset.univ.powersetCard K, ∏i∈s, a i := by
  classical
  unfold MvPolynomial.esymm
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro s hs
  rw [map_prod]
  simp only [MvPolynomial.eval_X]

theorem coefficient_product_weighted {R τ σ : Type*} [CommSemiring R] [Fintype τ]
    (K : Nat) (w : τ→R) (colour : τ→σ) :
    (∏i : τ, (1+Polynomial.C (MvPolynomial.C (w i)*MvPolynomial.X (colour i))*Polynomial.X)).coeff K=
      weighted K w colour := by
  rw [coeff_product_one_add, eval_esymm, weighted_eq_sum]

theorem complexify_weighted {τ σ : Type*} [Fintype τ]
    (K : Nat) (w : τ→ℝ) (colour : τ→σ) :
    complexifyMv (weighted K w colour)=weighted K (fun i=>(w i : ℂ)) colour := by
  simp only [complexifyMv, weighted, MvPolynomial.map_bind₁, MvPolynomial.map_esymm,
    map_mul, MvPolynomial.map_C, MvPolynomial.map_X, Complex.ofRealHom_eq_coe]

theorem weighted_nonneg {τ σ : Type*} [Fintype τ]
    (K : Nat) (w : τ→ℝ) (hw : ∀i, 0 ≤ w i) (colour : τ→σ) :
    MvPolynomial.HasNonnegCoeffs (weighted K w colour) := by
  classical
  rw [weighted_eq_sum]
  apply MvPolynomial.HasNonnegCoeffs.sum
  intro s hs
  apply MvPolynomial.HasNonnegCoeffs.prod
  intro i hi
  exact (MvPolynomial.HasNonnegCoeffs.C (hw i)).mul (MvPolynomial.HasNonnegCoeffs.X (colour i))

end Schett.ElementarySymmetricSource
