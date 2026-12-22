import Schett.FiniteDifferentialTransfer

/-!
Functional calculus for the finite vector field. A stable polynomial in the
spectral variable acts by a product of stable first-order factors. The
spectral polynomial has no degree cap; the acted-on polynomial has degree ≤D.
-/

namespace Schett.FiniteSymbolTransfer

open Polynomial RealRooted Schett.FiniteDifferentialTransfer

noncomputable def vectorFieldLinear (D : ℕ) : Module.End ℂ ℂ[X] where
  toFun := vectorField D
  map_add' f g := by simp [vectorField, mul_add]; ring
  map_smul' c f := by
    change vectorField D (c • f) = c • vectorField D f
    simp only [vectorField, smul_add,
      Polynomial.smul_eq_C_mul]
    simp only [Polynomial.derivative_mul, Polynomial.derivative_C, zero_mul, zero_add]
    ring

noncomputable def applySymbol (D : ℕ) (p g : ℂ[X]) : ℂ[X] :=
  (Polynomial.aeval (vectorFieldLinear D) p) g

@[simp] theorem applySymbol_one (D : ℕ) (g : ℂ[X]) : applySymbol D 1 g = g := by
  simp [applySymbol]

@[simp] theorem applySymbol_C (D : ℕ) (c : ℂ) (g : ℂ[X]) :
    applySymbol D (C c) g = C c*g := by
  simp [applySymbol, Polynomial.smul_eq_C_mul]

theorem applySymbol_mul (D : ℕ) (p q g : ℂ[X]) :
    applySymbol D (p*q) g = applySymbol D p (applySymbol D q g) := by
  simp only [applySymbol, Polynomial.aeval_mul, Module.End.mul_apply]

theorem applySymbol_X_sub_C (D : ℕ) (r : ℂ) (g : ℂ[X]) :
    applySymbol D (X-C r) g = shifted D (-r) g := by
  simp [applySymbol, shifted, vectorFieldLinear, Polynomial.smul_eq_C_mul, sub_eq_add_neg]

theorem applySymbol_root_product (D : ℕ) (hD : 0 < D) (s : Multiset ℂ)
    (hs : ∀ r ∈ s, r.re ≤ 0) (g : ℂ[X]) (hg : IsRightHalfPlaneStable g)
    (hdeg : g.natDegree ≤ D) :
    IsRightHalfPlaneStable (applySymbol D (s.map (fun r => X-C r)).prod g) ∧
      (applySymbol D (s.map (fun r => X-C r)).prod g).natDegree ≤ D := by
  induction s using Multiset.induction_on with
  | empty => simpa using And.intro hg hdeg
  | @cons r s ih =>
      have hr : r.re ≤ 0 := hs r (by simp)
      have hs' : ∀ t ∈ s, t.re ≤ 0 := fun t ht => hs t (by simp [ht])
      obtain ⟨hstable, hdegree⟩ := ih hs'
      simp only [Multiset.map_cons, Multiset.prod_cons, applySymbol_mul,
        applySymbol_X_sub_C]
      exact ⟨shifted_preserves_stability_of_nonneg D hD (-r) (by simpa using hr)
        _ hdegree hstable, shifted_degree_le D (-r) _ hdegree⟩

/-- Full spectral-polynomial preservation, with all closed boundary roots
included and no bound on the spectral polynomial degree. -/
theorem applySymbol_preserves_stability (D : ℕ) (hD : 0 < D) (p g : ℂ[X])
    (hp : IsRightHalfPlaneStable p) (hg : IsRightHalfPlaneStable g)
    (hdeg : g.natDegree ≤ D) :
    IsRightHalfPlaneStable (applySymbol D p g) ∧ (applySymbol D p g).natDegree ≤ D := by
  have hpne : p ≠ 0 := by
    intro h
    have hn := hp 1 (by simp)
    simp [h] at hn
  have hc : p.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hpne
  have hr : ∀ r ∈ p.roots, r.re ≤ 0 := by
    intro r hr
    exact le_of_not_gt fun h => hp r h (Polynomial.isRoot_of_mem_roots hr)
  obtain ⟨hstable, hdegree⟩ := applySymbol_root_product D hD p.roots hr g hg hdeg
  rw [(IsAlgClosed.splits p).eq_prod_roots, applySymbol_mul, applySymbol_C]
  constructor
  · intro z hz
    simp only [Polynomial.eval_mul, Polynomial.eval_C]
    exact mul_ne_zero hc (hstable z hz)
  · exact (Polynomial.natDegree_C_mul_le _ _).trans hdegree

/-- The actual finite push-forward used for the mother kernel. -/
noncomputable def pushForward (D : ℕ) (p : ℂ[X]) : ℂ[X] :=
  applySymbol D p (X^D)

theorem pushForward_preserves_stability (D : ℕ) (hD : 0 < D) (p : ℂ[X])
    (hp : IsRightHalfPlaneStable p) :
    IsRightHalfPlaneStable (pushForward D p) ∧ (pushForward D p).natDegree ≤ D := by
  apply applySymbol_preserves_stability D hD p (X^D) hp
  · intro z hz
    simp only [Polynomial.eval_pow, Polynomial.eval_X]
    apply pow_ne_zero
    intro heq
    simp [heq] at hz
  · simp

end Schett.FiniteSymbolTransfer
