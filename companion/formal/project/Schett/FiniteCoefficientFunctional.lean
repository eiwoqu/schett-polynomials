import Schett.FiniteKernelTransfer
import RealRooted.BorceaBranden.Applications.GeneralDegreeBoxPolarization
import RealRooted.BorceaBranden.FiniteSymbolClassification

/-! The actual coefficient functional and its finite binomial symbol. -/
namespace Schett.FiniteCoefficientFunctional

open Polynomial Finset RealRooted
open Schett.KernelCoefficients Schett.KernelEuler

/-- Coefficient of z^n in z^k/(1-z²)^p, including p=0. -/
def weight (p n k : ℕ) : ℕ :=
  if k ≤ n ∧ (n-k)%2=0 then Nat.multichoose p ((n-k)/2) else 0

@[simp] theorem weight_above (p n k : ℕ) (h : n < k) : weight p n k=0 := by
  simp [weight, show ¬k≤n by omega]

/-- The functional on the coefficient ring itself; it retains arbitrary
polynomial parameters in that ring. -/
noncomputable def apply (p n : ℕ) {R : Type*} [CommRing R] (f : R[X]) : R :=
  ∑ k ∈ range (n+1), (weight p n k : R)*f.coeff k

theorem apply_eq_sum (p n D : ℕ) {R : Type*} [CommRing R] (f : R[X])
    (hf : f.natDegree ≤ D) :
    apply p n f=∑ k ∈ range (D+1), (weight p n k : R)*f.coeff k := by
  classical
  unfold apply
  by_cases h : n≤D
  · apply Finset.sum_subset (Finset.range_mono (by omega))
    intro k hk hkn
    have hn : n<k := by simp only [mem_range] at *; omega
    simp [weight_above p n k hn]
  · symm
    apply Finset.sum_subset (Finset.range_mono (by omega))
    intro k hk hkD
    have hd : D<k := by simp only [mem_range] at *; omega
    rw [coeff_eq_zero_of_natDegree_lt (by omega), mul_zero]

/-- The coefficient identity connecting the independently defined functional
weights with the independently defined kernel. -/
theorem kernelCoeff_eq_weight (p D n d : ℕ) (hd : d≤D) :
    kernelCoeff p D n d = (D.choose d : ℤ)*(weight p n (D-d) : ℤ) := by
  rw [kernelCoeff_finite_formula]
  simp only [weight]
  split_ifs <;> simp_all

/-- The actual binomial symbol L((z+w)^D), written in the surviving variable w. -/
noncomputable def binomialSymbol (p D n : ℕ) {R : Type*} [CommRing R] : R[X] :=
  ∑ d ∈ range (D+1), monomial d ((D.choose d : R)*(weight p n (D-d) : R))

theorem binomialSymbol_eq_kernel (p D n : ℕ) {R : Type*} [CommRing R] :
    binomialSymbol (R:=R) p D n=A p D n := by
  classical
  ext d
  by_cases hd : d≤D
  · have h := congrArg (fun a : ℤ => (a : R)) (kernelCoeff_eq_weight p D n d hd)
    push_cast at h
    simpa [binomialSymbol, finsetSum_coeff, coeff_monomial,
      Finset.mem_range, Nat.lt_succ_iff, hd, coeffA] using h.symm
  · have hz := kernelCoeff_above_degree p D n d (by omega)
    simp [binomialSymbol, finsetSum_coeff, coeff_monomial,
      Finset.mem_range, hd, coeffA, hz]

@[simp] theorem apply_C (p n : ℕ) {R : Type*} [CommRing R] (a : R) :
    apply p n (C a)=(weight p n 0 : R)*a := by
  rw [apply_eq_sum p n 0 _ (by simp)]
  simp

@[simp] theorem apply_monomial (p n k : ℕ) {R : Type*} [CommRing R] (a : R) :
    apply p n (monomial k a)=(weight p n k : R)*a := by
  classical
  by_cases hk : k≤n
  · simp [apply, coeff_monomial, Finset.mem_range, hk]
  · have hnk : n<k := by omega
    simp [apply, coeff_monomial, Finset.mem_range, hk,
      weight_above p n k hnk]

/-- A scalar change of the extracted coordinate. -/
noncomputable def phaseApply (p n : ℕ) {R : Type*} [CommRing R]
    (c : R) (f : R[X]) : R :=
  ∑ k ∈ range (n+1), (weight p n k : R)*c^k*f.coeff k

@[simp] theorem phaseApply_one (p n : ℕ) {R : Type*} [CommRing R] (f : R[X]) :
    phaseApply p n 1 f=apply p n f := by simp [phaseApply, apply]

theorem phaseApply_eq_sum (p n D : ℕ) {R : Type*} [CommRing R] (c : R)
    (f : R[X]) (hf : f.natDegree≤D) :
    phaseApply p n c f=∑ k ∈ range (D+1), (weight p n k : R)*c^k*f.coeff k := by
  classical
  unfold phaseApply
  by_cases h : n≤D
  · apply Finset.sum_subset (Finset.range_mono (by omega))
    intro k hk hkn
    have hn : n<k := by simp only [mem_range] at *; omega
    simp [weight_above p n k hn]
  · symm
    apply Finset.sum_subset (Finset.range_mono (by omega))
    intro k hk hkD
    have hd : D<k := by simp only [mem_range] at *; omega
    rw [coeff_eq_zero_of_natDegree_lt (by omega), mul_zero]

@[simp] theorem phaseApply_add (p n : ℕ) {R : Type*} [CommRing R]
    (c : R) (f g : R[X]) :
    phaseApply p n c (f+g)=phaseApply p n c f+phaseApply p n c g := by
  simp [phaseApply, mul_add, Finset.sum_add_distrib]

@[simp] theorem phaseApply_C_mul (p n : ℕ) {R : Type*} [CommRing R]
    (c a : R) (f : R[X]) : phaseApply p n c (C a*f)=a*phaseApply p n c f := by
  simp only [phaseApply, coeff_C_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k hk
  ring

theorem map_phaseApply (p n : ℕ) {R S : Type*} [CommRing R] [CommRing S]
    (φ : R→+*S) (c : R) (f : R[X]) :
    φ (phaseApply p n c f)=phaseApply p n (φ c) (f.map φ) := by
  simp [phaseApply]

theorem natDegree_shifted_pow_le {R : Type*} [CommRing R] (w : R) (D : ℕ) :
    ((X+C w)^D).natDegree≤D := by
  apply natDegree_le_of_degree_le
  apply (degree_le_iff_coeff_zero _ _).mpr
  intro k hk
  have hD : D<k := by exact_mod_cast hk
  simp [coeff_X_add_C_pow, Nat.choose_eq_zero_of_lt hD]

theorem phaseApply_binomial (p D n : ℕ) {R : Type*} [CommRing R] (c w : R) :
    phaseApply p n c ((X+C w)^D)=
      ∑ d ∈ range (D+1), (D.choose d : R)*(weight p n (D-d) : R)*c^(D-d)*w^d := by
  classical
  rw [phaseApply_eq_sum p n D _ _ (natDegree_shifted_pow_le w D)]
  rw [← Finset.sum_range_reflect]
  apply Finset.sum_congr rfl
  intro d hd
  have hdD : d≤D := by simpa only [Finset.mem_range, Nat.lt_succ_iff] using hd
  have hsub : D+1-1-d=D-d := by omega
  simp only [hsub, coeff_X_add_C_pow, Nat.sub_sub_self hdD, Nat.choose_symm hdD]
  ring

/-- Literal application to (z+w)^D, over a polynomial coefficient ring. -/
theorem apply_binomial (p D n : ℕ) {R : Type*} [CommRing R] :
    apply p n ((X+C (X : R[X]))^D)=A (R:=R) p D n := by
  classical
  rw [apply_eq_sum p n D _ (natDegree_shifted_pow_le (X : R[X]) D)]
  rw [← binomialSymbol_eq_kernel]
  rw [← Finset.sum_range_reflect]
  apply Finset.sum_congr rfl
  intro d hd
  have hdD : d≤D := by simpa only [Finset.mem_range, Nat.lt_succ_iff] using hd
  have hsub : D+1-1-d=D-d := by omega
  simp only [hsub, coeff_X_add_C_pow, Nat.sub_sub_self hdD, Nat.choose_symm hdD]
  rw [← C_mul_X_pow_eq_monomial]
  simp only [map_mul, C_eq_natCast]
  ring

theorem I_pow_reflect (D d : ℕ) (hd : d≤D) :
    Complex.I^D*(-Complex.I)^d=Complex.I^(D-d) := by
  calc
    Complex.I^D*(-Complex.I)^d =
        (Complex.I^(D-d)*Complex.I^d)*(-Complex.I)^d := by
          rw [← pow_add, Nat.sub_add_cancel hd]
    _ = Complex.I^(D-d)*(Complex.I*(-Complex.I))^d := by rw [mul_pow]; ring
    _ = Complex.I^(D-d) := by simp

/-- The upper-half-plane symbol of the conjugated functional, with the
complete rotation phase. -/
theorem phaseApply_binomial_I (p D n : ℕ) (w : ℂ) :
    phaseApply p n Complex.I ((X+C w)^D)=
      Complex.I^D*(A (R:=ℂ) p D n).eval (-Complex.I*w) := by
  rw [phaseApply_binomial]
  simp only [A, finitePolynomial_eval, Finset.mul_sum, mul_pow]
  apply Finset.sum_congr rfl
  intro d hd
  have hdD : d≤D := by simpa only [Finset.mem_range, Nat.lt_succ_iff] using hd
  simp only [coeffA, kernelCoeff_eq_weight p D n d hdD, Int.cast_mul, Int.cast_natCast]
  rw [show Complex.I^(D-d)=Complex.I^D*(-Complex.I)^d from (I_pow_reflect D d hdD).symm]
  ring

theorem phaseApply_binomial_I_ne_zero (p D n : ℕ) (hD : 0<D)
    (hbound : D≤2*p) (w : ℂ) (hw : 0<w.im) :
    phaseApply p n Complex.I ((X+C w)^D)≠0 := by
  rw [phaseApply_binomial_I]
  apply mul_ne_zero (pow_ne_zero _ Complex.I_ne_zero)
  apply Schett.FiniteKernelTransfer.kernel_stable p D n hD hbound
  simpa [Complex.mul_re] using hw

/-- Extract the distinguished variable and retain all spectator variables.
The phase I^k is the coordinate conjugation from right to upper half-plane. -/
noncomputable def phaseCoefficient {σ : Type*} (p n : ℕ)
    (F : MvPolynomial (Option σ) ℂ) : MvPolynomial σ ℂ :=
  phaseApply p n (MvPolynomial.C Complex.I) (MvPolynomial.optionEquivLeft ℂ σ F)

noncomputable def phaseCoefficientLinear {σ : Type*} (p n : ℕ)
    (κ : Option σ→ℕ) :
    MvPolynomial.degreeOfLE (Option σ) ℂ κ→ₗ[ℂ] MvPolynomial σ ℂ where
  toFun F := phaseCoefficient p n F.1
  map_add' F G := by simp [phaseCoefficient]
  map_smul' c F := by
    simp only [phaseCoefficient, phaseApply, Submodule.coe_smul, map_smul,
      Polynomial.coeff_smul, Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro k hk
    simp only [Algebra.smul_def, RingHom.id_apply]
    ring

open RealRooted.BorceaBranden

theorem phaseCoefficient_shiftedBox {σ : Type*} [Fintype σ]
    (p n : ℕ) (κ : Option σ→ℕ) (W : Option σ→ℂ) :
    phaseCoefficient p n (shiftedBoxPolynomial κ W).1 =
      (∏ i, (MvPolynomial.X i+MvPolynomial.C (W (some i)))^κ (some i)) *
        MvPolynomial.C (phaseApply p n Complex.I ((X+C (W none))^κ none)) := by
  classical
  unfold phaseCoefficient
  rw [shiftedBoxPolynomial_eq_prod, map_prod, Fintype.prod_option]
  simp only [map_pow, map_add, MvPolynomial.optionEquivLeft_X_none,
    MvPolynomial.optionEquivLeft_X_some, MvPolynomial.optionEquivLeft_C]
  rw [show (∏ i, (C (MvPolynomial.X i)+C (MvPolynomial.C (W (some i))))^κ (some i)) =
      C (∏ i, (MvPolynomial.X i+MvPolynomial.C (W (some i)))^κ (some i)) by
        simp only [map_prod, map_pow, map_add]]
  rw [mul_comm, phaseApply_C_mul]
  congr 1
  simp only [phaseApply, map_sum, coeff_X_add_C_pow, map_mul, map_pow, map_natCast]

/-- The finite algebraic symbol remains jointly stable in all output and
spectator source variables. This is a genuine multivariate symbol assertion. -/
theorem phaseCoefficient_symbol_stable {σ : Type*} [Fintype σ]
    (p D n : ℕ) (hD : 0<D) (hbound : D≤2*p) (κ : Option σ→ℕ)
    (hκ : κ none=D) :
    MvUpperHalfPlaneStable (MvPolynomial.algebraicSymbol κ
      (phaseCoefficientLinear p n κ)) := by
  classical
  intro u hu
  let x : σ→ℂ := fun i=>u (Sum.inl i)
  let W : Option σ→ℂ := fun i=>u (Sum.inr i)
  have heq : u=Sum.elim x W := by ext i; cases i <;> rfl
  rw [heq, eval_algebraicSymbol_eq_eval_shiftedBoxPolynomial]
  change MvPolynomial.eval x (phaseCoefficient p n (shiftedBoxPolynomial κ W).1)≠0
  rw [phaseCoefficient_shiftedBox]
  simp only [map_mul, MvPolynomial.eval_prod, map_pow, map_add,
    MvPolynomial.eval_X, MvPolynomial.eval_C]
  apply mul_ne_zero
  · apply Finset.prod_ne_zero_iff.mpr
    intro i hi
    apply pow_ne_zero
    have hpos : 0<(x i+W (some i)).im := by
      simp only [Complex.add_im]
      exact add_pos (hu (Sum.inl i)) (hu (Sum.inr (some i)))
    intro hz
    rw [hz] at hpos
    exact (lt_irrefl 0) hpos
  · rw [hκ]
    exact phaseApply_binomial_I_ne_zero p D n hD hbound (W none) (hu (Sum.inr none))

/-- Applying the functional retains all spectators jointly, by the stable
finite algebraic symbol theorem on a complete degree box. -/
theorem phaseCoefficient_stable_or_zero {σ : Type*} [Fintype σ]
    (p D n : ℕ) (hD : 0<D) (hbound : D≤2*p)
    (F : MvPolynomial (Option σ) ℂ) (hdegree : F.degreeOf none≤D)
    (hF : MvUpperHalfPlaneStable F) :
    MvUpperHalfPlaneStableOrZero (phaseCoefficient p n F) := by
  classical
  let κ : Option σ→ℕ := fun i=>Option.elim i D (fun j=>F.degreeOf (some j))
  have hmem : F∈MvPolynomial.degreeOfLE (Option σ) ℂ κ := by
    apply (MvPolynomial.mem_degreeOfLE_iff_degreeOf F).mpr
    intro i
    cases i with
    | none => exact hdegree
    | some i => exact le_rfl
  exact finiteSymbol_preserves_stability_general κ (phaseCoefficientLinear p n κ)
    (phaseCoefficient_symbol_stable p D n hD hbound κ rfl) ⟨F,hmem⟩ hF

/-- The original coefficient functional on a distinguished variable, retaining
all spectator variables as polynomial coefficients. -/
noncomputable def coefficient {σ : Type*} (p n : ℕ)
    (F : MvPolynomial (Option σ) ℂ) : MvPolynomial σ ℂ :=
  apply p n (MvPolynomial.optionEquivLeft ℂ σ F)

/-- Exact action on every monomial, including its spectator exponents. -/
@[simp] theorem coefficient_monomial {σ : Type*} (p n : ℕ)
    (m : Option σ→₀ℕ) (a : ℂ) :
    coefficient p n (MvPolynomial.monomial m a)=
      MvPolynomial.monomial m.some ((weight p n (m none) : ℂ)*a) := by
  rw [coefficient, MvPolynomial.optionEquivLeft_monomial, apply_monomial]
  rw [show (weight p n (m none) : MvPolynomial σ ℂ)=
    MvPolynomial.C (weight p n (m none) : ℂ) by simp, MvPolynomial.C_mul_monomial]

/-- Simultaneous coordinate scaling. -/
noncomputable def scale {σ : Type*} (c : ℂ) :
    MvPolynomial σ ℂ→ₐ[ℂ] MvPolynomial σ ℂ :=
  MvPolynomial.aeval (fun i=>MvPolynomial.C c*MvPolynomial.X i)

theorem eval_scale {σ : Type*} (c : ℂ) (F : MvPolynomial σ ℂ) (z : σ→ℂ) :
    MvPolynomial.eval z (scale c F)=MvPolynomial.eval (fun i=>c*z i) F := by
  have h : (MvPolynomial.eval z).comp (scale c).toRingHom =
      MvPolynomial.eval (fun i=>c*z i) := by
    apply MvPolynomial.ringHom_ext
    · intro a
      simp [scale]
    · intro i
      simp [scale]
  exact congrArg (fun φ=>φ F) h

theorem optionEquivLeft_scale {σ : Type*} (c : ℂ)
    (F : MvPolynomial (Option σ) ℂ) :
    MvPolynomial.optionEquivLeft ℂ σ (scale c F)=
      ((MvPolynomial.optionEquivLeft ℂ σ F).map (scale c).toRingHom).comp
        (C (MvPolynomial.C c)*X) := by
  have h : (MvPolynomial.optionEquivLeft ℂ σ).toRingHom.comp (scale c).toRingHom =
      (Polynomial.compRingHom (C (MvPolynomial.C c)*X)).comp
        ((Polynomial.mapRingHom (scale c).toRingHom).comp
          (MvPolynomial.optionEquivLeft ℂ σ).toRingHom) := by
    apply MvPolynomial.ringHom_ext
    · intro a
      simp [scale]
    · intro i
      cases i <;> simp [scale]
  exact congrArg (fun φ=>φ F) h

theorem phaseApply_comp_scale (p n : ℕ) {R : Type*} [CommRing R]
    (c d : R) (f : R[X]) :
    phaseApply p n c (f.comp (C d*X))=phaseApply p n (c*d) f := by
  simp only [phaseApply, comp_C_mul_X_coeff, mul_pow]
  apply Finset.sum_congr rfl
  intro k hk
  ring

theorem map_apply (p n : ℕ) {R S : Type*} [CommRing R] [CommRing S]
    (φ : R→+*S) (f : R[X]) : φ (apply p n f)=apply p n (f.map φ) := by
  simpa using map_phaseApply p n φ 1 f

theorem phaseCoefficient_scale_negI {σ : Type*} (p n : ℕ)
    (F : MvPolynomial (Option σ) ℂ) :
    phaseCoefficient p n (scale (-Complex.I) F)=scale (-Complex.I) (coefficient p n F) := by
  unfold phaseCoefficient coefficient
  rw [optionEquivLeft_scale, phaseApply_comp_scale]
  have hc : (MvPolynomial.C Complex.I : MvPolynomial σ ℂ)*MvPolynomial.C (-Complex.I)=1 := by
    rw [← map_mul]
    simp
  rw [hc, phaseApply_one]
  exact (map_apply p n (scale (-Complex.I)).toRingHom _).symm

theorem degreeOf_none_scale_le {σ : Type*} (c : ℂ)
    (F : MvPolynomial (Option σ) ℂ) : (scale c F).degreeOf none≤F.degreeOf none := by
  rw [← MvPolynomial.natDegree_optionEquivLeft, optionEquivLeft_scale,
    ← MvPolynomial.natDegree_optionEquivLeft]
  calc
    _ ≤ ((MvPolynomial.optionEquivLeft ℂ σ F).map (scale c).toRingHom).natDegree*
        (C (MvPolynomial.C c)*X).natDegree := natDegree_comp_le
    _ ≤ ((MvPolynomial.optionEquivLeft ℂ σ F).map (scale c).toRingHom).natDegree*1 :=
      Nat.mul_le_mul_left _ ((natDegree_C_mul_le _ _).trans natDegree_X_le)
    _ ≤ (MvPolynomial.optionEquivLeft ℂ σ F).natDegree := by
      simpa only [mul_one] using (natDegree_map_le
        (p:=MvPolynomial.optionEquivLeft ℂ σ F) (f:=(scale c).toRingHom))

/-- Joint right-half-plane stability, with the original variables retained. -/
def MvRightHalfPlaneStable {σ : Type*} (F : MvPolynomial σ ℂ) : Prop :=
  ∀ z : σ→ℂ, (∀ i, 0<(z i).re)→MvPolynomial.eval z F≠0

def MvRightHalfPlaneStableOrZero {σ : Type*} (F : MvPolynomial σ ℂ) : Prop :=
  F=0 ∨ MvRightHalfPlaneStable F

theorem scale_negI_upper {σ : Type*} (F : MvPolynomial σ ℂ)
    (hF : MvRightHalfPlaneStable F) : MvUpperHalfPlaneStable (scale (-Complex.I) F) := by
  intro z hz
  rw [eval_scale]
  apply hF
  intro i
  simpa [Complex.mul_re] using hz i

theorem right_of_scale_negI_upper {σ : Type*} (F : MvPolynomial σ ℂ)
    (hF : MvUpperHalfPlaneStable (scale (-Complex.I) F)) : MvRightHalfPlaneStable F := by
  intro z hz
  have h := hF (fun i=>Complex.I*z i) (fun i=>by simpa [Complex.mul_im] using hz i)
  rw [eval_scale] at h
  simpa [← mul_assoc] using h

/-- Joint stability preservation for the actual functional in positive bounded
degree; no hypothesis concerning the functional's symbol occurs here. -/
theorem coefficient_stable_or_zero_pos {σ : Type*} [Fintype σ]
    (p D n : ℕ) (hD : 0<D) (hbound : D≤2*p)
    (F : MvPolynomial (Option σ) ℂ) (hdegree : F.degreeOf none≤D)
    (hF : MvRightHalfPlaneStable F) : MvRightHalfPlaneStableOrZero (coefficient p n F) := by
  have h := phaseCoefficient_stable_or_zero p D n hD hbound (scale (-Complex.I) F)
    ((degreeOf_none_scale_le _ F).trans hdegree) (scale_negI_upper F hF)
  rw [phaseCoefficient_scale_negI] at h
  rcases h with hz | hs
  · left
    apply MvPolynomial.funext
    intro z
    have he := congrArg (MvPolynomial.eval (fun i=>Complex.I*z i)) hz
    rw [eval_scale] at he
    simpa [← mul_assoc] using he
  · exact Or.inr (right_of_scale_negI_upper _ hs)

/-- Degree zero is handled directly: the polynomial is independent of the
extracted variable, and the functional multiplies it by its actual zeroth weight. -/
theorem coefficient_stable_or_zero_zero {σ : Type*}
    (p n : ℕ) (F : MvPolynomial (Option σ) ℂ) (hdegree : F.degreeOf none≤0)
    (hF : MvRightHalfPlaneStable F) : MvRightHalfPlaneStableOrZero (coefficient p n F) := by
  let a := (MvPolynomial.optionEquivLeft ℂ σ F).coeff 0
  have hpoly : MvPolynomial.optionEquivLeft ℂ σ F=C a := by
    apply eq_C_of_natDegree_le_zero
    simpa only [MvPolynomial.natDegree_optionEquivLeft] using hdegree
  have ha : MvRightHalfPlaneStable a := by
    intro z hz
    have hz' : ∀ i : Option σ, 0<(Option.elim i (1 : ℂ) z).re := by
      intro i
      cases i <;> simp_all
    have h := hF (fun i=>Option.elim i (1 : ℂ) z) hz'
    rw [MvPolynomial.optionEquivLeft_elim_eval] at h
    simpa only [hpoly, Polynomial.map_C, Polynomial.eval_C] using h
  have heq : coefficient p n F=(weight p n 0 : MvPolynomial σ ℂ)*a := by
    simp only [coefficient, hpoly, apply_C]
  rw [heq]
  by_cases hw : weight p n 0=0
  · exact Or.inl (by simp [hw])
  · right
    intro z hz
    simp only [map_mul, map_natCast]
    exact mul_ne_zero (by exact_mod_cast hw) (ha z hz)

/-- The actual coefficient functional preserves joint right-half-plane
stability (or gives the zero polynomial), for every extraction index and every
source degree D≤2p, including D=0 and the critical boundary D=2p. -/
theorem coefficient_stable_or_zero {σ : Type*} [Fintype σ]
    (p D n : ℕ) (hbound : D≤2*p)
    (F : MvPolynomial (Option σ) ℂ) (hdegree : F.degreeOf none≤D)
    (hF : MvRightHalfPlaneStable F) : MvRightHalfPlaneStableOrZero (coefficient p n F) := by
  by_cases hD : 0<D
  · exact coefficient_stable_or_zero_pos p D n hD hbound F hdegree hF
  · have hzero : D=0 := by omega
    subst D
    exact coefficient_stable_or_zero_zero p n F hdegree hF

end Schett.FiniteCoefficientFunctional
