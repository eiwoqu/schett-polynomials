import Schett.RHPFiniteSymbolTransfer
import RealRooted.Polarization

/-! Strict functional transfer to products of arbitrary right-half-plane
linear factors. The finite symbol is polarized without a zero alternative. -/
namespace Schett.FunctionalPolarization

open Polynomial Finset RealRooted
open Schett.FiniteCoefficientFunctional

theorem eval_polarization_scale (D : ℕ) (f : ℂ[X]) (c : ℂ) (z : Fin D→ℂ) :
    MvPolynomial.eval z (polarization D (f.comp (C c*X)))=
      MvPolynomial.eval (fun i=>c*z i) (polarization D f) := by
  rw [eval_polarization,eval_polarization]
  apply Finset.sum_congr rfl
  intro k hk
  rw [comp_C_mul_X_coeff]
  have he : (Finset.univ.val.map (fun i=>c*z i)).esymm k=
      c^k*(Finset.univ.val.map z).esymm k := by
    simpa only [smul_eq_mul,Multiset.map_map,Function.comp_def] using
      (Multiset.pow_smul_esymm c k (Finset.univ.val.map z)).symm
  rw [he]
  ring

theorem polarization_RHP (D : ℕ) (f : ℂ[X]) (hdegree : f.natDegree≤D)
    (hf : IsRightHalfPlaneStable f) : MvRightHalfPlaneStable (polarization D f) := by
  have hd : (f.comp (C (-Complex.I)*X)).natDegree≤D := by
    calc
      _ ≤ f.natDegree*(C (-Complex.I)*X).natDegree := natDegree_comp_le
      _ ≤ f.natDegree*1 := Nat.mul_le_mul_left _ ((natDegree_C_mul_le _ _).trans natDegree_X_le)
      _ ≤ D := by simpa using hdegree
  have hs : ∀w:ℂ, 0<w.im → (f.comp (C (-Complex.I)*X)).eval w≠0 := by
    intro w hw
    simp only [eval_comp,eval_mul,eval_C,eval_X]
    apply hf
    simpa [Complex.mul_re] using hw
  intro z hz
  have h := mvUpperHalfPlaneStable_polarization hd hs
    (fun i=>Complex.I*z i) (fun i=>by simpa [Complex.mul_im] using hz i)
  rw [eval_polarization_scale] at h
  simpa [← mul_assoc] using h

noncomputable def symbol (D : ℕ) (T : ℂ[X]→ₗ[ℂ]ℂ) : ℂ[X] :=
  ∑ d ∈ range (D+1), monomial d ((D.choose d : ℂ)*T (X^(D-d)))

theorem symbol_coeff (D : ℕ) (T : ℂ[X]→ₗ[ℂ]ℂ) (d : ℕ) (hd : d≤D) :
    (symbol D T).coeff d=(D.choose d : ℂ)*T (X^(D-d)) := by
  simp [symbol,finsetSum_coeff,coeff_monomial,mem_range,hd]

theorem symbol_natDegree_le (D : ℕ) (T : ℂ[X]→ₗ[ℂ]ℂ) :
    (symbol D T).natDegree≤D := by
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro d hd
  simp [symbol,finsetSum_coeff,coeff_monomial,mem_range,show ¬d<D+1 by omega]

theorem eval_polarization_symbol (D : ℕ) (T : ℂ[X]→ₗ[ℂ]ℂ) (z : Fin D→ℂ) :
    MvPolynomial.eval z (polarization D (symbol D T))=
      T (∏ i, (X+C (z i))) := by
  have he : (∏ i, (X+C (z i)))=
      ∑ k ∈ range (D+1), C ((Finset.univ.val.map z).esymm k)*X^(D-k) := by
    simpa only [Multiset.map_map,Function.comp_def,Finset.prod_map_val,
      Multiset.card_map,Finset.card_val,Finset.card_univ,Fintype.card_fin] using
      Multiset.prod_X_add_C_eq_sum_esymm (Finset.univ.val.map z)
  rw [eval_polarization,he,map_sum]
  apply Finset.sum_congr rfl
  intro k hk
  have hkD : k≤D := by simpa only [mem_range,Nat.lt_succ_iff] using hk
  rw [symbol_coeff D T k hkD,mul_div_cancel_left₀ _ (Nat.cast_choose_ne_zero hkD)]
  rw [← smul_eq_C_mul,map_smul]
  simp only [smul_eq_mul]
  ring

theorem functional_product_ne_zero (D : ℕ) (T : ℂ[X]→ₗ[ℂ]ℂ)
    (hs : IsRightHalfPlaneStable (symbol D T)) (z : Fin D→ℂ)
    (hz : ∀i, 0<(z i).re) : T (∏ i, (X+C (z i)))≠0 := by
  rw [← eval_polarization_symbol]
  exact polarization_RHP D (symbol D T) (symbol_natDegree_le D T) hs z hz

theorem functional_product_ne_zero_fintype {ι : Type*} [Fintype ι]
    (T : ℂ[X]→ₗ[ℂ]ℂ) (hs : IsRightHalfPlaneStable (symbol (Fintype.card ι) T))
    (z : ι→ℂ) (hz : ∀i, 0<(z i).re) : T (∏ i, (X+C (z i)))≠0 := by
  classical
  have h := functional_product_ne_zero (Fintype.card ι) T hs
    (fun i=>z ((Fintype.equivFin ι).symm i)) (fun i=>hz _)
  rwa [(Fintype.equivFin ι).symm.prod_comp (fun i=>X+C (z i))] at h

theorem re_inv_pos (z : ℂ) (hz : 0<z.re) : 0<z⁻¹.re := by
  rw [Complex.inv_re]
  exact div_pos hz (Complex.normSq_pos.mpr (by intro h; simpa [h] using hz))

theorem functional_one_add_product_ne_zero {ι : Type*} [Fintype ι]
    (T : ℂ[X]→ₗ[ℂ]ℂ) (hs : IsRightHalfPlaneStable (symbol (Fintype.card ι) T))
    (z : ι→ℂ) (hz : ∀i, 0<(z i).re) : T (∏ i, (1+C (z i)*X))≠0 := by
  classical
  have hzn : ∀i,z i≠0 := fun i h=>by simpa [h] using hz i
  have he : (∏ i, (1+C (z i)*X))=(∏ i,z i) • (∏ i,(X+C (z i)⁻¹)) := by
    rw [smul_eq_C_mul,map_prod,← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro i hi
    simp [mul_add,← map_mul,hzn i,add_comm]
  rw [he,map_smul]
  apply mul_ne_zero (Finset.prod_ne_zero_iff.mpr (fun i hi=>hzn i))
  exact functional_product_ne_zero_fintype T hs (fun i=>(z i)⁻¹)
    (fun i=>re_inv_pos _ (hz i))

end Schett.FunctionalPolarization
