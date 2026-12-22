import Schett.PositiveForestParameters
import Schett.ForestPowerNormalization
import Schett.ForestCoreReindex

/-! Actual positive-B slice to the forced physical marked source. -/
namespace Schett.PositiveForestSource

open Polynomial Finset Schett.ForestGood Schett.ForestCoreReindex
open Schett.PhysicalParameters Schett.MarkedSidePolynomial Schett.CorrelatedPhysicalSource
open Schett.ForestJacobianCompression Schett.ForestBinetContraction
open Schett.PositiveForestParameters

noncomputable section
attribute [local instance] Classical.propDecidable
set_option backward.isDefEq.respectTransparency false

/-- Removing a forced first source order preserves the other two original side indices. -/
def rootShiftEquiv (A r : ℕ) (hr : r≤A) :
    {j : Counts A // r≤j.val 0} ≃ Counts (A-r) where
  toFun j := ⟨![j.val.val 0-r,j.val.val 1,j.val.val 2], (mem_counts_iff _ _).mpr (by
    have hj := total_counts j.val
    change j.val.val 0+j.val.val 1+j.val.val 2=A at hj
    have hp := j.property
    change j.val.val 0-r+j.val.val 1+j.val.val 2=A-r
    omega)⟩
  invFun j := ⟨⟨![r+j.val 0,j.val 1,j.val 2], (mem_counts_iff _ _).mpr (by
    have hj := total_counts j
    change j.val 0+j.val 1+j.val 2=A-r at hj
    change r+j.val 0+j.val 1+j.val 2=A
    omega)⟩,by change r≤r+j.val 0; omega⟩
  left_inv j := by
    apply Subtype.ext
    apply Subtype.ext
    funext i
    fin_cases i
    · change r+(j.val.val 0-r)=j.val.val 0
      have h := j.property
      omega
    · rfl
    · rfl
  right_inv j := by
    apply Subtype.ext
    funext i
    fin_cases i
    · change r+j.val 0-r=j.val 0
      omega
    · rfl
    · rfl

theorem sum_root_shift {S : Type*} [AddCommMonoid S] (A r : ℕ) (hr : r≤A)
    (W : Counts A→S) (hzero : ∀j, j.val 0<r→W j=0) :
    (∑j : Counts A,W j)=∑ell : Counts (A-r),W ((rootShiftEquiv A r hr).symm ell).val := by
  calc
    _ = ∑j : Counts A,if r≤j.val 0 then W j else 0 := by
      apply Finset.sum_congr rfl
      intro j _
      split_ifs with h
      · rfl
      · exact hzero j (by omega)
    _ = ∑j : {j : Counts A // r≤j.val 0},W j.val := by
      rw [← Finset.sum_filter]
      exact Finset.sum_subtype _ (by intro j; simp) _
    _ = _ := ((rootShiftEquiv A r hr).symm.sum_comp _).symm

/-- The exact finite univariate slice kernel, with untruncated root flow. -/
def forestKernel (rho : ℂ) (b B : ℕ) (l : Triple) : ℂ :=
  ∑t : Counts b, if l 0+b=B+2*t.val 0 then
    (completeKernel (t.val 0) B (l 1+t.val 0+t.val 2) (l 2+t.val 0+t.val 1) (t.val 1) (t.val 2) : ℂ)*
      rho^(l 1+b-2*t.val 1)
    else 0

theorem sum_core_reindex_complex (a : ℕ) (W : Counts a→ℂ) :
    ∑r : Counts a,(good (singletonRoots 0) r.val : ℂ)*W r=
      ∑j : Counts (halfA a),(good (singletonRoots 0) (coreComplement a j).val : ℂ)*W (coreComplement a j) := by
  calc
    _ = ∑r : Counts a,if CoreSupport a r then (good (singletonRoots 0) r.val : ℂ)*W r else 0 := by
      apply Finset.sum_congr rfl
      intro r _
      split_ifs with h
      · rfl
      · simp [good_zero_outside a r h]
    _ = ∑r : {r : Counts a // CoreSupport a r},(good (singletonRoots 0) r.val.val : ℂ)*W r.val := by
      rw [← Finset.sum_filter]
      exact Finset.sum_subtype _ (by intro r; simp) _
    _ = _ := ((coreIndexEquiv a).symm.sum_comp _).symm

theorem sum_core_source_complex (a : ℕ) (ha : 0<a) (W : Counts a→ℂ) :
    (a:ℂ)*(∑r : Counts a,(good (singletonRoots 0) r.val : ℂ)*W r)=
      ∑j : Counts (halfA a),((originalF a).coeff (j.val 0) : ℂ)*
        ((originalSide a).coeff (j.val 1) : ℂ)*((originalSide a).coeff (j.val 2) : ℂ)*W (coreComplement a j) := by
  rw [sum_core_reindex_complex,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [← mul_assoc]
  have hs := total_counts j
  unfold total at hs
  have h := Schett.OriginalCoreFactorization.original_core a (j.val 0) (j.val 1) (j.val 2) ha hs
  have hc := congrArg (algebraMap ℝ ℂ) h
  push_cast at hc
  change (a:ℂ)*(Schett.ThreeTypeGood.count 1 0 0
    (halfA a+alpha a-j.val 0) (halfA a-j.val 1) (halfA a-j.val 2) : ℂ)*_= _
  rw [hc]
  rfl

/-- The original a-normalised slice with literal original side coefficients, over ℂ. -/
theorem actual_slice_source_complex (rho : ℂ) (a b B : ℕ) (ha : 0<a) :
    (a:ℂ)*(ZeCoeff (X : ℂ[X]) (C rho) 1 a b).coeff B=
      ∑j : Counts (halfA a),((originalF a).coeff (j.val 0) : ℂ)*
        ((originalSide a).coeff (j.val 1) : ℂ)*((originalSide a).coeff (j.val 2) : ℂ)*
        forestKernel rho b B ![2*j.val 0+1-alpha a,2*j.val 1+alpha a,2*j.val 2+alpha a] := by
  have h := actual_slice_completeKernel rho (1 : ℂ) a b B
  simp only [one_pow,mul_one,map_one] at h
  rw [h,sum_core_source_complex a ha]
  apply Finset.sum_congr rfl
  intro j _
  rw [coreComplement_leaves]
  unfold forestKernel
  congr 1
  apply Finset.sum_congr rfl
  intro t _
  simp only [forestKernel,leafExponent,total_counts,Matrix.cons_val_zero,Matrix.cons_val_one,
    Matrix.cons_val_two,Fin.reduceFinMk]

/-- Exact forced-source reindex of the original slice. Neither side source
changes degree or coefficients when the marked source order is removed. -/
theorem actual_slice_forced_source (rho : ℂ) (a b i : ℕ) (ha : 0<a)
    (hsupport : i+1≤(a+b)/2) :
    (a:ℂ)*(ZeCoeff (X : ℂ[X]) (C rho) 1 a b).coeff (oddCount a b i)=
      ∑ell : Counts (remaining a b i),
        ((originalF a).coeff (removed a b i+ell.val 0) : ℂ)*
        ((originalSide a).coeff (ell.val 1) : ℂ)*((originalSide a).coeff (ell.val 2) : ℂ)*
        forestKernel rho b (oddCount a b i)
          ![2*(removed a b i+ell.val 0)+1-alpha a,2*ell.val 1+alpha a,2*ell.val 2+alpha a] := by
  rw [actual_slice_source_complex rho a b _ ha]
  have hr := (original_parameter_identities a b i ha hsupport).2.2.2.2.2.1
  have hz : ∀j : Counts (halfA a),j.val 0<removed a b i→
      ((originalF a).coeff (j.val 0) : ℂ)*((originalSide a).coeff (j.val 1) : ℂ)*
      ((originalSide a).coeff (j.val 2) : ℂ)*
        forestKernel rho b (oddCount a b i)
          ![2*j.val 0+1-alpha a,2*j.val 1+alpha a,2*j.val 2+alpha a]=0 := by
    intro j hj
    have hk : forestKernel rho b (oddCount a b i)
        ![2*j.val 0+1-alpha a,2*j.val 1+alpha a,2*j.val 2+alpha a]=0 := by
      apply Finset.sum_eq_zero
      intro t _
      exact if_neg (no_root_flow_before_forced a b i (j.val 0) (t.val 0) hj)
    rw [hk,mul_zero]
  have hs := sum_root_shift (halfA a) (removed a b i) hr _ hz
  exact hs

/-- Generic root-flow guard to the frozen exact fixed-first forest contraction. -/
theorem forestKernel_binet (rho : ℂ) (hrho : rho≠0) (l₀ l₁ l₂ b B d m : ℕ)
    (hb : 0<b) (hs : b=d+m) (hf : l₀+b=B+2*d) (hrow : 0<d+B) :
    forestKernel rho b B ![l₀,l₁,l₂]=
      PowerSeries.coeff m (Schett.ForestQuadraticFlow.lam₁ rho^(l₁+d+m+1)*
        Schett.ForestQuadraticFlow.lam₂ rho^(l₂+d+m+1)*
        (Schett.ForestQuadraticFlow.phi rho)⁻¹^(m+1)*
        (PowerSeries.C (Schett.ThreeTypeGood.markedChoose (d+B) B : ℂ)+
          PowerSeries.C ((d+B-1).choose B : ℂ)*Schett.ForestQuadraticFlow.j rho)) := by
  subst b
  unfold forestKernel
  have he : ∀t : Counts (d+m), l₀+(d+m)=B+2*t.val 0 ↔ t.val 0=d := by
    intro t
    omega
  change (∑t : Counts (d+m),if l₀+(d+m)=B+2*t.val 0 then
    (completeKernel (t.val 0) B (l₁+t.val 0+t.val 2) (l₂+t.val 0+t.val 1) (t.val 1) (t.val 2) : ℂ)*
      rho^(l₁+(d+m)-2*t.val 1) else 0)=_
  simp_rw [he]
  calc
    _ = ∑t : Counts (d+m),if t.val 0=d then
      (completeKernel d B (l₁+t.val 0+t.val 2) (l₂+t.val 0+t.val 1) (t.val 1) (t.val 2) : ℂ)*
        rho^(l₁+(d+m)-2*t.val 1) else 0 := by
      apply Finset.sum_congr rfl
      intro t _
      by_cases ht : t.val 0=d <;> simp [ht]
    _ = _ := fixed_forest_binet rho hrho d m B l₁ l₂ hb hrow

/-- The exact physical layer after forced source removal and both side contractions. -/
def physicalLayer (rho : ℂ) (a b i : ℕ) (ell : Counts (remaining a b i)) : PowerSeries ℂ :=
  (PowerSeries.C rho+PowerSeries.X)^(2*ell.val 1)*
    (1+PowerSeries.C rho*PowerSeries.X)^(2*ell.val 2)*
    Schett.ForestQuadraticFlow.N rho^(kappa a b i+ell.val 0)*
    Schett.ForestQuadraticFlow.gInv^(Schett.PhysicalParameters.weight a b i)

/-- One actual forced source summand, with its inseparable marked/companion pair. -/
theorem forced_source_term (rho : ℂ) (hrho : rho≠0) (a b i : ℕ) (ha : 0<a) (hb : 0<b)
    (hB : 1≤oddCount a b i) (hsupport : i+1≤(a+b)/2) (ell : Counts (remaining a b i)) :
    ((originalF a).coeff (removed a b i+ell.val 0) : ℂ)*
      forestKernel rho b (oddCount a b i)
        ![2*(removed a b i+ell.val 0)+1-alpha a,2*ell.val 1+alpha a,2*ell.val 2+alpha a]=
      if ell.val 0≤extractIndex a b i then
        PowerSeries.coeff (extractIndex a b i-ell.val 0)
          (physicalLayer rho a b i ell*
            (PowerSeries.C ((physicalPhi a b i).coeff (ell.val 0) : ℂ)+
              PowerSeries.C ((physicalCompanion a b i).coeff (ell.val 0) : ℂ)*
                Schett.ForestQuadraticFlow.j rho))
      else 0 := by
  have hflow := root_flow a b i (ell.val 0)
  have hsize := forest_size_split a b i
  by_cases he : ell.val 0≤extractIndex a b i
  · rw [if_pos he]
    have hdm : b=(gamma a b i+ell.val 0)+(extractIndex a b i-ell.val 0) := by omega
    rw [forestKernel_binet rho hrho _ _ _ _ _ _ _ hb hdm hflow (by omega)]
    have hm : extractIndex a b i-ell.val 0≤b+alpha a := by omega
    have hn₁ : (2*ell.val 1+alpha a)+(gamma a b i+ell.val 0)+
        (extractIndex a b i-ell.val 0)+1=b+alpha a+2*ell.val 1+1 := by omega
    have hn₂ : (2*ell.val 2+alpha a)+(gamma a b i+ell.val 0)+
        (extractIndex a b i-ell.val 0)+1=b+alpha a+2*ell.val 2+1 := by omega
    rw [hn₁,hn₂,Schett.ForestPowerNormalization.lambda_phi_powers rho hrho b (alpha a)
      (ell.val 1) (ell.val 2) (extractIndex a b i-ell.val 0) hm]
    have hN : b+alpha a-(extractIndex a b i-ell.val 0)=kappa a b i+ell.val 0 := by
      unfold kappa
      omega
    have ht := total_counts ell
    unfold total at ht
    have hg : 2*(b+alpha a+ell.val 1+ell.val 2-(extractIndex a b i-ell.val 0))=Schett.PhysicalParameters.weight a b i := by
      unfold Schett.PhysicalParameters.weight kappa
      omega
    rw [hN,hg]
    change ((originalF a).coeff (removed a b i+ell.val 0) : ℂ)*
      PowerSeries.coeff (extractIndex a b i-ell.val 0)
        (physicalLayer rho a b i ell*
          (PowerSeries.C (Schett.ThreeTypeGood.markedChoose
            (gamma a b i+ell.val 0+oddCount a b i) (oddCount a b i) : ℂ)+
            PowerSeries.C ((gamma a b i+ell.val 0+oddCount a b i-1).choose (oddCount a b i) : ℂ)*
              Schett.ForestQuadraticFlow.j rho))=_
    rw [← PowerSeries.coeff_C_mul]
    congr 1
    have hs : (Schett.ThreeTypeGood.markedChoose
        (gamma a b i+ell.val 0+oddCount a b i) (oddCount a b i) : ℂ)*
        ((originalF a).coeff (removed a b i+ell.val 0) : ℂ)=
        ((physicalPhi a b i).coeff (ell.val 0) : ℂ) := by
      exact_mod_cast (marked_row_source a b i (ell.val 0) ha hB hsupport)
    have hp : ((gamma a b i+ell.val 0+oddCount a b i-1).choose (oddCount a b i) : ℂ)*
        ((originalF a).coeff (removed a b i+ell.val 0) : ℂ)=
        ((physicalCompanion a b i).coeff (ell.val 0) : ℂ) := by
      exact_mod_cast (companion_row_source a b i (ell.val 0) ha hB hsupport)
    calc
      _ = physicalLayer rho a b i ell*
          (PowerSeries.C ((Schett.ThreeTypeGood.markedChoose
            (gamma a b i+ell.val 0+oddCount a b i) (oddCount a b i) : ℂ)*
            ((originalF a).coeff (removed a b i+ell.val 0) : ℂ))+
            PowerSeries.C (((gamma a b i+ell.val 0+oddCount a b i-1).choose (oddCount a b i) : ℂ)*
              ((originalF a).coeff (removed a b i+ell.val 0) : ℂ))*Schett.ForestQuadraticFlow.j rho) := by
        simp only [map_mul]
        ring
      _ = _ := by rw [hs,hp]
  · rw [if_neg he]
    have hk : forestKernel rho b (oddCount a b i)
        ![2*(removed a b i+ell.val 0)+1-alpha a,2*ell.val 1+alpha a,2*ell.val 2+alpha a]=0 := by
      apply Finset.sum_eq_zero
      intro t _
      have ht := counts_component_le t 0
      apply if_neg
      change (2*(removed a b i+ell.val 0)+1-alpha a)+b≠oddCount a b i+2*t.val 0
      omega
    rw [hk,mul_zero]

/-- Finite physical-source coefficient formula for the actual original slice.
It retains original side coefficients and the complete correlated companion. -/
theorem actual_slice_finite_source (rho : ℂ) (hrho : rho≠0) (a b i : ℕ)
    (ha : 0<a) (hb : 0<b) (hB : 1≤oddCount a b i) (hsupport : i+1≤(a+b)/2) :
    (a:ℂ)*(ZeCoeff (X : ℂ[X]) (C rho) 1 a b).coeff (oddCount a b i)=
      ∑ell : Counts (remaining a b i),
        ((originalSide a).coeff (ell.val 1) : ℂ)*((originalSide a).coeff (ell.val 2) : ℂ)*
          if ell.val 0≤extractIndex a b i then
            PowerSeries.coeff (extractIndex a b i-ell.val 0)
              (physicalLayer rho a b i ell*
                (PowerSeries.C ((physicalPhi a b i).coeff (ell.val 0) : ℂ)+
                  PowerSeries.C ((physicalCompanion a b i).coeff (ell.val 0) : ℂ)*
                    Schett.ForestQuadraticFlow.j rho))
          else 0 := by
  rw [actual_slice_forced_source rho a b i ha hsupport]
  apply Finset.sum_congr rfl
  intro ell _
  have ht := forced_source_term rho hrho a b i ha hb hB hsupport ell
  calc
    _ = (((originalSide a).coeff (ell.val 1) : ℂ)*((originalSide a).coeff (ell.val 2) : ℂ))*
      (((originalF a).coeff (removed a b i+ell.val 0) : ℂ)*
        forestKernel rho b (oddCount a b i)
          ![2*(removed a b i+ell.val 0)+1-alpha a,2*ell.val 1+alpha a,2*ell.val 2+alpha a]) := by ring
    _ = _ := by rw [ht]

end
end Schett.PositiveForestSource
