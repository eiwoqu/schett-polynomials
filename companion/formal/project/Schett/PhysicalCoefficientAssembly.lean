import Schett.GeneralPhysicalFlow
import Schett.PhysicalSourceIdentity

/-! Exact assembly of finite physical marker layers under the literal
coefficient functional; actual source degree bounds are discharged. -/
namespace Schett.PhysicalCoefficientAssembly

open Polynomial Finset
open Schett.PhysicalOperatorSymbol Schett.PhysicalMarkedOperator
open Schett.PhysicalSourceIdentity Schett.GeneralPhysicalFlow

/-- Moving an actual power of the flow variable changes only the signed
coefficient index, including negative indices. -/
theorem L_X_pow_mul {S : Type*} [CommRing S] (β : ℕ) (n : ℤ) (k : ℕ) (f : S[X]) :
    L β n (X^k*f)=L β (n-(k : ℤ)) f := by
  induction k generalizing n with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', mul_assoc, L_X_mul, ih]
    congr 1
    omega

noncomputable def layerTransform (p m : ℕ) (h : MarkerPoly) : MarkerPoly :=
  ∑ k∈range (m+1), X^k*clearedTransform p (h.coeff k)

noncomputable def rhoLayerTransform (p m : ℕ) (j : MarkerPoly) : MarkerPoly :=
  ∑ k∈range (m+1), X^k*clearedTransform p (X*j.coeff k)

/-- Exact coefficient assembly for arbitrary finite marker layers. Only the
actual polynomial degree caps occur as hypotheses. -/
theorem Y_layers_eq_coefficient (p m c : ℕ) (hp : 2≤p) (B : ℂ) (h j : MarkerPoly)
    (hh : ∀ k∈range (m+1), (h.coeff k).natDegree≤p)
    (hj : ∀ k∈range (m+1), (j.coeff k).natDegree≤p-2) :
    Y_layers p m c B h j=
      C B*L p (c : ℤ) (layerTransform p m h)+
      X*L (p-1) (c : ℤ) (layerTransform (p-2) m j)-
      C 4*L (p+1) ((c : ℤ)-2) (rhoLayerTransform p m j) := by
  unfold Y_layers layerTransform rhoLayerTransform
  rw [L_sum, L_sum, L_sum]
  simp only [L_X_pow_mul, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro k hk
  rw [flow_same_weight_signed p _ _ (hh k hk),
    flow_lower_weight_signed p hp _ _ (hj k hk)]
  have hxj : (X*j.coeff k : ℂ[X]).natDegree≤p := by
    apply (natDegree_mul_le (p:=X) (q:=j.coeff k)).trans
    have h := hj k hk
    simp only [natDegree_X]
    omega
  rw [flow_shifted_weight_signed p _ _ hxj]
  congr 2
  congr 1
  omega

def swapIndex (q : Bivar) : Bivar := Option.elim q (some ()) (fun _=>none)

theorem swapIndex_injective : Function.Injective swapIndex := by
  intro x y hxy
  cases x with
  | none => cases y with
    | none => rfl
    | some u => cases u; cases hxy
  | some u => cases u; cases y with
    | none => cases hxy
    | some u => cases u; rfl

/-- The marker-coordinate polynomial is the standard option polynomial
isomorphism with the two variables interchanged. -/
theorem bivarToMarker_eq (G : MvPolynomial Bivar ℂ) :
    bivarToMarker G=
      ((MvPolynomial.optionEquivLeft ℂ Unit) (MvPolynomial.rename swapIndex G)).map
        (MvPolynomial.uniqueAlgEquiv ℂ Unit).toRingHom := by
  induction G using MvPolynomial.induction_on with
  | C a => simp [bivarToMarker, Polynomial.algebraMap_apply]
  | add G H hG hH => simp only [map_add, Polynomial.map_add, hG, hH]
  | mul_X G i hG =>
    simp only [map_mul, MvPolynomial.rename_X, hG]
    cases i with
    | none => simp [swapIndex]
    | some u => cases u; simp [swapIndex]

/-- Every literal marker layer obeys the actual rho degree of its source. -/
theorem layer_natDegree_le (G : MvPolynomial Bivar ℂ) (k : ℕ) :
    ((bivarToMarker G).coeff k).natDegree≤G.degreeOf none := by
  rw [bivarToMarker_eq, Polynomial.coeff_map]
  apply Polynomial.natDegree_le_iff_coeff_eq_zero.mpr
  intro d hd
  change ((MvPolynomial.uniqueAlgEquiv ℂ Unit)
    (((MvPolynomial.optionEquivLeft ℂ Unit) (MvPolynomial.rename swapIndex G)).coeff k)).coeff d=0
  rw [MvPolynomial.coeff_uniqueAlgEquiv]
  let s : Bivar→₀ℕ := (Finsupp.single () d).optionElim k
  have hsnone : s none=k := by simp [s]
  have hssome : s.some=Finsupp.single () d := by simp [s]
  rw [← hssome, ← hsnone,
    MvPolynomial.optionEquivLeft_coeff_some_coeff_none]
  apply (MvPolynomial.notMem_support_iff).mp
  apply MvPolynomial.notMem_support_of_degreeOf_lt (some ())
  have hdeg := MvPolynomial.degreeOf_rename_of_injective
    (R:=ℂ) (p:=G) swapIndex_injective none
  simpa only [swapIndex, Option.elim_none, s, Finsupp.optionElim_apply_some,
    Finsupp.single_eq_same] using (hdeg ▸ hd)

theorem physicalJ_rho_degree (a b i : ℕ) (ha : 0<a)
    (hB : 1≤Schett.PhysicalParameters.oddCount a b i) (hsupport : i+1≤(a+b)/2) :
    (Schett.ActualCorrelatedSource.physicalJ a b i).degreeOf none≤
      Schett.PhysicalParameters.weight a b i-2 := by
  simpa only [Schett.ActualCorrelatedSource.physicalJ, Schett.PhysicalParameters.weight] using
    Schett.CorrelatedHomogeneousLift.j_rho_degree
      (Schett.PhysicalParameters.remaining a b i) (Schett.PhysicalParameters.kappa a b i)
      (Schett.PhysicalParameters.gamma a b i) (Schett.PhysicalParameters.alpha a) rfl
      (Schett.ActualCorrelatedSource.physical_radius_positive a b i ha hsupport)
      (Schett.ActualCorrelatedSource.source a b i)
      (Schett.ActualCorrelatedSource.source_homogeneous a b i ha hB hsupport)

theorem physicalH_layer_degree (a b i k : ℕ) (ha : 0<a)
    (hB : 1≤Schett.PhysicalParameters.oddCount a b i) (hsupport : i+1≤(a+b)/2) :
    ((bivarToMarker (Schett.ActualCorrelatedSource.physicalH a b i)).coeff k).natDegree≤
      Schett.PhysicalParameters.weight a b i :=
  (layer_natDegree_le _ k).trans
    (Schett.ActualCorrelatedSource.physicalH_rho_degree a b i ha hB hsupport)

theorem physicalJ_layer_degree (a b i k : ℕ) (ha : 0<a)
    (hB : 1≤Schett.PhysicalParameters.oddCount a b i) (hsupport : i+1≤(a+b)/2) :
    ((bivarToMarker (Schett.ActualCorrelatedSource.physicalJ a b i)).coeff k).natDegree≤
      Schett.PhysicalParameters.weight a b i-2 :=
  (layer_natDegree_le _ k).trans (physicalJ_rho_degree a b i ha hB hsupport)

/-- Actual physical output as three literal coefficient functionals on the
finite cleared source transforms. Source layer degree caps are fully proved. -/
theorem actualY_eq_coefficient (a b i : ℕ) (ha : 0<a)
    (hB : 1≤Schett.PhysicalParameters.oddCount a b i) (hsupport : i+1≤(a+b)/2) :
    Schett.ActualPhysicalOutput.actualY a b i=
      C (Schett.PhysicalParameters.oddCount a b i : ℂ)*
        L (Schett.PhysicalParameters.weight a b i) (Schett.PhysicalParameters.extractIndex a b i : ℤ)
          (layerTransform (Schett.PhysicalParameters.weight a b i)
            (Schett.PhysicalParameters.markerDegree a b i)
            (bivarToMarker (Schett.ActualCorrelatedSource.physicalH a b i)))+
      X*L (Schett.PhysicalParameters.weight a b i-1) (Schett.PhysicalParameters.extractIndex a b i : ℤ)
          (layerTransform (Schett.PhysicalParameters.weight a b i-2)
            (Schett.PhysicalParameters.markerDegree a b i)
            (bivarToMarker (Schett.ActualCorrelatedSource.physicalJ a b i)))-
      C 4*L (Schett.PhysicalParameters.weight a b i+1) ((Schett.PhysicalParameters.extractIndex a b i : ℤ)-2)
          (rhoLayerTransform (Schett.PhysicalParameters.weight a b i)
            (Schett.PhysicalParameters.markerDegree a b i)
            (bivarToMarker (Schett.ActualCorrelatedSource.physicalJ a b i))) := by
  rw [actualY_eq_Y_layers a b i ha hsupport]
  have hp : 2≤Schett.PhysicalParameters.weight a b i := by
    have hR := Schett.ActualCorrelatedSource.physical_radius_positive a b i ha hsupport
    unfold Schett.PhysicalParameters.weight
    omega
  apply Y_layers_eq_coefficient _ _ _ hp
  · intro k hk
    exact physicalH_layer_degree a b i k ha hB hsupport
  · intro k hk
    exact physicalJ_layer_degree a b i k ha hB hsupport

end Schett.PhysicalCoefficientAssembly
