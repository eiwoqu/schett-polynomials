import Schett.TreeDepthParity
import Schett.TreeCoreCoefficients
import Schett.RootTransfer
import Schett.PhysicalParameters

/-! Exact extraction of the original floor-indexed tree polynomial from
the actual generating series, including both parity classes. -/
namespace Schett.OriginalSliceSeries

open Polynomial Finset

theorem ee_iff_slice {a b i : ℕ} (T : WeakTree a b) :
    T.val.ee=2*i+(a+b+1)%2 ↔ T.val.sliceIndex=i := by
  have h := T.val.ee_exact_index
  omega

theorem oe_eq {a b : ℕ} (T : WeakTree a b) :
    T.val.oe=2*T.val.tpower+(a+b)%2 := by
  simpa using T.val.oe_exact_index

theorem oddCount_eq (a b i : ℕ) :
    PhysicalParameters.oddCount a b i=2*i+(a+b+1)%2 := by
  unfold PhysicalParameters.oddCount PhysicalParameters.epsilon
  omega

theorem Q_eq_slice_powers (a b i : ℕ) :
    Q a b i=∑ T∈sliceTrees a b i,(X:ℝ[X])^T.val.tpower := by
  simp [Q,QNat,Polynomial.map_sum,monomial_one_right_eq_X_pow]

noncomputable def extractedSlice (a b i : ℕ) : ℝ[X] :=
  (ZeCoeff (X:ℝ[X][X]) (C (X:ℝ[X])) 1 a b).coeff (PhysicalParameters.oddCount a b i)

theorem extractedSlice_eq_sum (a b i : ℕ) :
    extractedSlice a b i=∑T∈sliceTrees a b i,(X:ℝ[X])^T.val.oe := by
  classical
  unfold extractedSlice
  rw [oddCount_eq]
  simp only [ZeCoeff,finsetSum_coeff,one_pow,mul_one,← map_pow,coeff_mul_C,coeff_X_pow]
  rw [sliceTrees,Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro T hT
  by_cases he : T.val.sliceIndex=i
  · have hee := (ee_iff_slice T).mpr he
    simp [he,hee]
  · have hee := mt (ee_iff_slice T).mp he
    simp [he,Ne.symm hee]

theorem extractedSlice_eq_parity_lift (a b i : ℕ) :
    extractedSlice a b i=X^((a+b)%2)*(Q a b i).comp (X^2) := by
  rw [extractedSlice_eq_sum,Q_eq_slice_powers,Polynomial.sum_comp,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro T hT
  rw [oe_eq T,X_pow_comp,← pow_mul,← pow_add]
  congr 1
  omega

theorem extractedSlice_map_eq_parityLiftPolynomial (a b i : ℕ) :
    (extractedSlice a b i).map (algebraMap ℝ ℂ)=
      parityLiftPolynomial (Q a b i) ((a+b)%2) := by
  simp [extractedSlice_eq_parity_lift,parityLiftPolynomial,Polynomial.map_comp]

theorem original_Q_from_actual_series (a b i : ℕ) :
    ((ZeCoeff (X:ℝ[X][X]) (C (X:ℝ[X])) 1 a b).coeff
      (PhysicalParameters.oddCount a b i)).map (algebraMap ℝ ℂ)=
      parityLiftPolynomial (Q a b i) (PhysicalParameters.epsilon a b) :=
  extractedSlice_map_eq_parityLiftPolynomial a b i

end Schett.OriginalSliceSeries
