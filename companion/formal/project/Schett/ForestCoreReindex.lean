import Schett.ForestJacobianCompression
import Schett.OriginalCoreFactorization

/-! Exact complementary core-index bijection, before any forest transform. -/
namespace Schett.ForestCoreReindex

open Finset Polynomial Schett.ForestGood Schett.PhysicalParameters
open Schett.CorrelatedPhysicalSource Schett.MarkedSidePolynomial

noncomputable section
attribute [local instance] Classical.propDecidable

def CoreSupport (a : ℕ) (r : Counts a) : Prop :=
  r.val 0≤halfA a+alpha a ∧ r.val 1≤halfA a ∧ r.val 2≤halfA a

def coreComplement (a : ℕ) (j : Counts (halfA a)) : Counts a := by
  refine ⟨![halfA a+alpha a-j.val 0,halfA a-j.val 1,halfA a-j.val 2], ?_⟩
  apply (mem_counts_iff _ _).mpr
  have h0 := counts_component_le j 0
  have h1 := counts_component_le j 1
  have h2 := counts_component_le j 2
  have hs := total_counts j
  have ha : 2*halfA a+alpha a=a := by unfold halfA alpha; omega
  change (halfA a+alpha a-j.val 0)+(halfA a-j.val 1)+(halfA a-j.val 2)=a
  unfold total at hs
  omega

@[simp] theorem coreComplement_zero (a : ℕ) (j : Counts (halfA a)) :
    (coreComplement a j).val 0=halfA a+alpha a-j.val 0 := rfl
@[simp] theorem coreComplement_one (a : ℕ) (j : Counts (halfA a)) :
    (coreComplement a j).val 1=halfA a-j.val 1 := rfl
@[simp] theorem coreComplement_two (a : ℕ) (j : Counts (halfA a)) :
    (coreComplement a j).val 2=halfA a-j.val 2 := rfl

theorem coreComplement_support (a : ℕ) (j : Counts (halfA a)) : CoreSupport a (coreComplement a j) := by
  simp only [CoreSupport,coreComplement_zero,coreComplement_one,coreComplement_two]
  omega

def coreUncomplement (a : ℕ) (r : {r : Counts a // CoreSupport a r}) : Counts (halfA a) := by
  refine ⟨![halfA a+alpha a-r.val.val 0,halfA a-r.val.val 1,halfA a-r.val.val 2], ?_⟩
  apply (mem_counts_iff _ _).mpr
  have hs := total_counts r.val
  have ha : 2*halfA a+alpha a=a := by unfold halfA alpha; omega
  rcases r.property with ⟨h0,h1,h2⟩
  change (halfA a+alpha a-r.val.val 0)+(halfA a-r.val.val 1)+(halfA a-r.val.val 2)=halfA a
  unfold total at hs
  omega

/-- The supported internal-count indices are exactly the original side triple indices. -/
def coreIndexEquiv (a : ℕ) : {r : Counts a // CoreSupport a r} ≃ Counts (halfA a) where
  toFun := coreUncomplement a
  invFun j := ⟨coreComplement a j,coreComplement_support a j⟩
  left_inv r := by
    apply Subtype.ext
    apply Subtype.ext
    funext i
    rcases r.property with ⟨h0,h1,h2⟩
    fin_cases i
    · change (halfA a+alpha a)-(halfA a+alpha a-r.val.val 0)=r.val.val 0
      omega
    · change halfA a-(halfA a-r.val.val 1)=r.val.val 1
      omega
    · change halfA a-(halfA a-r.val.val 2)=r.val.val 2
      omega
  right_inv j := by
    apply Subtype.ext
    funext i
    have h0 := counts_component_le j 0
    have h1 := counts_component_le j 1
    have h2 := counts_component_le j 2
    fin_cases i
    · change (halfA a+alpha a)-(halfA a+alpha a-j.val 0)=j.val 0
      omega
    · change halfA a-(halfA a-j.val 1)=j.val 1
      omega
    · change halfA a-(halfA a-j.val 2)=j.val 2
      omega

theorem good_zero_outside (a : ℕ) (r : Counts a) (h : ¬CoreSupport a r) :
    good (singletonRoots 0) r.val=0 := by
  have hs := total_counts r
  unfold total at hs
  have hout : halfA a+alpha a<r.val 0 ∨ halfA a<r.val 1 ∨ halfA a<r.val 2 := by
    unfold CoreSupport at h
    omega
  change Schett.ThreeTypeGood.count 1 0 0 (r.val 0) (r.val 1) (r.val 2)=0
  exact Schett.OriginalCoreFactorization.original_core_zero_outside a _ _ _ hs hout

/-- Reindex any weighted actual core sum; unsupported terms vanish by the proved Good support. -/
theorem sum_core_reindex (a : ℕ) (W : Counts a→ℝ) :
    ∑ r : Counts a, (good (singletonRoots 0) r.val : ℝ)*W r =
      ∑ j : Counts (halfA a), (good (singletonRoots 0) (coreComplement a j).val : ℝ)*W (coreComplement a j) := by
  classical
  calc
    _ = ∑ r : Counts a, if CoreSupport a r then (good (singletonRoots 0) r.val : ℝ)*W r else 0 := by
      apply Finset.sum_congr rfl
      intro r _
      split_ifs with h
      · rfl
      · rw [good_zero_outside a r h]
        simp
    _ = ∑ r : {r : Counts a // CoreSupport a r}, (good (singletonRoots 0) r.val.val : ℝ)*W r.val := by
      rw [← Finset.sum_filter]
      exact Finset.sum_subtype _ (by intro r; simp) _
    _ = _ := ((coreIndexEquiv a).symm.sum_comp _).symm

/-- Original a-indexed scalar normalization, with no replacement side source. -/
theorem sum_core_original_source (a : ℕ) (ha : 0<a) (W : Counts a→ℝ) :
    (a:ℝ)*(∑ r : Counts a, (good (singletonRoots 0) r.val : ℝ)*W r)=
      ∑ j : Counts (halfA a),
        (originalF a).coeff (j.val 0)*(originalSide a).coeff (j.val 1)*
          (originalSide a).coeff (j.val 2)*W (coreComplement a j) := by
  rw [sum_core_reindex,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [← mul_assoc]
  have hs := total_counts j
  unfold total at hs
  have hc := Schett.OriginalCoreFactorization.original_core a (j.val 0) (j.val 1) (j.val 2) ha hs
  change (a:ℝ)*(Schett.ThreeTypeGood.count 1 0 0
    (halfA a+alpha a-j.val 0) (halfA a-j.val 1) (halfA a-j.val 2) : ℝ)*_= _
  rw [hc]

/-- Exact leaf exponents of each surviving complementary core index. -/
theorem coreComplement_leaves (a : ℕ) (j : Counts (halfA a)) :
    leafExponent (singletonRoots 0) (coreComplement a j).val =
      ![2*j.val 0+1-alpha a,2*j.val 1+alpha a,2*j.val 2+alpha a] := by
  have ha : 2*halfA a+alpha a=a := by unfold halfA alpha; omega
  have hα : alpha a≤1 := by unfold alpha; omega
  have h0 := counts_component_le j 0
  have h1 := counts_component_le j 1
  have h2 := counts_component_le j 2
  have ht := total_counts (coreComplement a j)
  funext i
  unfold leafExponent
  rw [ht]
  fin_cases i
  · change 1+a-2*(halfA a+alpha a-j.val 0)=2*j.val 0+1-alpha a
    omega
  · change 0+a-2*(halfA a-j.val 1)=2*j.val 1+alpha a
    omega
  · change 0+a-2*(halfA a-j.val 2)=2*j.val 2+alpha a
    omega

/-- The actual original series slice, with both original side polynomials
and the exact first-row Jacobian kernel. No analytic normalization is assumed. -/
theorem actual_slice_original_source (v w : ℝ) (a b B : ℕ) (ha : 0<a) :
    (a:ℝ)*(ZeCoeff (X : ℝ[X]) (C v) (C w) a b).coeff B=
      ∑ j : Counts (halfA a),
        (originalF a).coeff (j.val 0)*(originalSide a).coeff (j.val 1)*
          (originalSide a).coeff (j.val 2)*
        ∑ t : Counts b,
          if (2*j.val 0+1-alpha a)+b=B+2*t.val 0 then
            (Schett.ForestJacobianCompression.completeKernel (t.val 0) B
              (2*j.val 1+alpha a+t.val 0+t.val 2)
              (2*j.val 2+alpha a+t.val 0+t.val 1)
              (t.val 1) (t.val 2) : ℝ)*
              v^(2*j.val 1+alpha a+b-2*t.val 1)*
              w^(2*j.val 2+alpha a+b-2*t.val 2)
          else 0 := by
  rw [Schett.ForestJacobianCompression.actual_slice_completeKernel,
    sum_core_original_source a ha]
  apply Finset.sum_congr rfl
  intro j _
  rw [coreComplement_leaves]
  congr 1
  apply Finset.sum_congr rfl
  intro t _
  simp only [leafExponent,total_counts,Matrix.cons_val_zero,Matrix.cons_val_one,
    Matrix.cons_val_two,Fin.reduceFinMk]
  rfl

end
end Schett.ForestCoreReindex
