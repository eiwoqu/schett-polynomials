import Schett.FiniteCoefficientFunctional

/-! A right-half-plane form of the full degree-box finite-symbol theorem. -/

namespace Schett.RHPFiniteSymbolTransfer

open RealRooted RealRooted.BorceaBranden Schett.FiniteCoefficientFunctional

theorem scale_monomial {σ : Type*} (c : ℂ) (m : σ→₀ℕ) (a : ℂ) :
    scale c (MvPolynomial.monomial m a)=
      MvPolynomial.monomial m (a*m.prod (fun _ k=>c^k)) := by
  classical
  rw [scale,MvPolynomial.aeval_monomial]
  change MvPolynomial.C a*m.prod (fun j k=>(MvPolynomial.C c*MvPolynomial.X j)^k)=_
  simp only [Finsupp.prod,mul_pow,Finset.prod_mul_distrib,MvPolynomial.monomial_eq,
    map_mul,map_prod,map_pow]
  ring

theorem scale_mem_degreeOfLE {σ : Type*} (c : ℂ) (κ : σ→ℕ)
    (F : MvPolynomial σ ℂ) (hF : F∈MvPolynomial.degreeOfLE σ ℂ κ) :
    scale c F∈MvPolynomial.degreeOfLE σ ℂ κ := by
  classical
  have hs := (MvPolynomial.mem_degreeOfLE F).mp hF
  rw [MvPolynomial.as_sum F,map_sum]
  apply Submodule.sum_mem
  intro m hm
  rw [scale_monomial,MvPolynomial.monomial_mem_degreeOfLE]
  exact Or.inl (hs m hm)

theorem scale_scale {σ : Type*} (c d : ℂ) (F : MvPolynomial σ ℂ) :
    scale c (scale d F)=scale (c*d) F := by
  have heq : (scale c).comp (scale d)=(scale (c*d) : MvPolynomial σ ℂ→ₐ[ℂ] _) := by
    apply MvPolynomial.algHom_ext
    intro i
    simp [scale,map_mul]
    ring
  exact DFunLike.congr_fun heq F

theorem scale_one {σ : Type*} (F : MvPolynomial σ ℂ) : scale 1 F=F := by
  have heq : (scale 1 : MvPolynomial σ ℂ→ₐ[ℂ] _)=AlgHom.id ℂ _ := by
    apply MvPolynomial.algHom_ext
    intro i
    simp [scale]
  exact DFunLike.congr_fun heq F

theorem scale_I_shiftedBox {ι : Type*} [Fintype ι] (κ : ι→ℕ) (w : ι→ℂ) :
    scale Complex.I (shiftedBoxPolynomial κ w).1=
      (Complex.I^(∑i,κ i)) • (shiftedBoxPolynomial κ (fun i=>-Complex.I*w i)).1 := by
  classical
  rw [shiftedBoxPolynomial_eq_prod,shiftedBoxPolynomial_eq_prod]
  simp only [map_prod,map_pow,map_add]
  have hterm : ∀i, scale Complex.I (MvPolynomial.X i+MvPolynomial.C (w i))=
      MvPolynomial.C Complex.I*(MvPolynomial.X i+MvPolynomial.C (-Complex.I*w i)) := by
    intro i
    simp [scale,map_mul,mul_add]
    rw [←mul_assoc,←map_mul,Complex.I_mul_I]
    simp
  have hprod : (∏i, (MvPolynomial.C Complex.I*
      (MvPolynomial.X i+MvPolynomial.C (-Complex.I*w i)))^κ i)=
      MvPolynomial.C (Complex.I^(∑i,κ i))*
        ∏i, (MvPolynomial.X i+MvPolynomial.C (-Complex.I*w i))^κ i := by
    simp only [mul_pow,Finset.prod_mul_distrib,←map_pow,←map_prod,
      Finset.prod_pow_eq_pow_sum]
  simp only [←map_add,hterm]
  rw [hprod]
  rw [MvPolynomial.smul_eq_C_mul]

noncomputable def rotatedLinear {ι σ : Type*}
    (T : MvPolynomial ι ℂ→ₗ[ℂ] MvPolynomial σ ℂ) :
    MvPolynomial ι ℂ→ₗ[ℂ] MvPolynomial σ ℂ :=
  (scale (-Complex.I)).toLinearMap.comp (T.comp (scale Complex.I).toLinearMap)

theorem rotated_symbol_stable {ι σ : Type*} [Fintype ι] [Fintype σ]
    (κ : ι→ℕ) (T : MvPolynomial ι ℂ→ₗ[ℂ] MvPolynomial σ ℂ)
    (hSymbol : ∀x:σ→ℂ, (∀j,0<(x j).re) → ∀w:ι→ℂ, (∀j,0<(w j).re) →
      MvPolynomial.eval x (T (shiftedBoxPolynomial κ w).1)≠0) :
    MvUpperHalfPlaneStable (MvPolynomial.algebraicSymbol κ
      ((rotatedLinear T).comp (MvPolynomial.degreeOfLE ι ℂ κ).subtype)) := by
  classical
  intro z hz
  let x : σ→ℂ := fun j=>z (Sum.inl j)
  let w : ι→ℂ := fun j=>z (Sum.inr j)
  have heq : z=Sum.elim x w := by ext j; cases j <;> rfl
  rw [heq,eval_algebraicSymbol_eq_eval_shiftedBoxPolynomial]
  change MvPolynomial.eval x (scale (-Complex.I) (T (scale Complex.I
    (shiftedBoxPolynomial κ w).1)))≠0
  rw [scale_I_shiftedBox,map_smul,map_smul]
  rw [MvPolynomial.smul_eq_C_mul,map_mul,MvPolynomial.eval_C]
  rw [eval_scale]
  apply mul_ne_zero (pow_ne_zero _ Complex.I_ne_zero)
  apply hSymbol
  · intro j
    simpa [Complex.mul_re,x] using hz (Sum.inl j)
  · intro j
    simpa [Complex.mul_re,w] using hz (Sum.inr j)

theorem finiteSymbol_preserves_RHP {ι σ : Type*} [Fintype ι] [Fintype σ]
    (κ : ι→ℕ) (T : MvPolynomial ι ℂ→ₗ[ℂ] MvPolynomial σ ℂ)
    (hSymbol : ∀x:σ→ℂ, (∀j,0<(x j).re) → ∀w:ι→ℂ, (∀j,0<(w j).re) →
      MvPolynomial.eval x (T (shiftedBoxPolynomial κ w).1)≠0)
    (F : MvPolynomial ι ℂ) (hdegree : F∈MvPolynomial.degreeOfLE ι ℂ κ)
    (hF : MvRightHalfPlaneStable F) : MvRightHalfPlaneStableOrZero (T F) := by
  let G := scale (-Complex.I) F
  have hG : G∈MvPolynomial.degreeOfLE ι ℂ κ := scale_mem_degreeOfLE _ κ F hdegree
  have hs := finiteSymbol_preserves_stability_general κ
    ((rotatedLinear T).comp (MvPolynomial.degreeOfLE ι ℂ κ).subtype)
    (rotated_symbol_stable κ T hSymbol) ⟨G,hG⟩ (scale_negI_upper F hF)
  have hid : rotatedLinear T G=scale (-Complex.I) (T F) := by
    change scale (-Complex.I) (T (scale Complex.I (scale (-Complex.I) F)))=_
    rw [scale_scale]
    simp only [mul_neg,Complex.I_mul_I,neg_neg,scale_one]
  change MvUpperHalfPlaneStableOrZero (rotatedLinear T G) at hs
  rw [hid] at hs
  rcases hs with hzero | hstable
  · left
    have h := congrArg (fun P=>scale Complex.I P) hzero
    rw [scale_scale] at h
    simpa only [mul_neg,Complex.I_mul_I,neg_neg,scale_one,map_zero] using h
  · exact Or.inr (right_of_scale_negI_upper (T F) hstable)

end Schett.RHPFiniteSymbolTransfer
