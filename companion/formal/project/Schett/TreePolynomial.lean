import Schett.TreeParity
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Algebra.Polynomial.Eval.Coeff
import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Polynomial.Degree.Lemmas

/-!
# Original tree-enumeration polynomial

`QNat` is a finite sum over actual weakly increasing plane trees.
`Q` changes its natural coefficients to real coefficients. Neither
polynomial is defined by the analytic formula whose correspondence is
to be proved separately. The coefficient theorem counts each canonical
ordered labelled tree once, including repeated labels and leaves.
-/
namespace Schett

open Polynomial

noncomputable def sliceTrees (a b i : ℕ) : Finset (WeakTree a b) := by
  classical
  exact Finset.univ.filter fun T => T.val.sliceIndex = i

noncomputable def QNat (a b i : ℕ) : Polynomial ℕ :=
  ∑ T ∈ sliceTrees a b i, Polynomial.monomial T.val.tpower 1

/-- The original Schett slice with real coefficients. -/
noncomputable def Q (a b i : ℕ) : Polynomial ℝ :=
  (QNat a b i).map (Nat.castRingHom ℝ)

/-- Coefficients are cardinalities of the specified tree classes. -/
theorem QNat_coeff_eq_card (a b i j : ℕ) :
    (QNat a b i).coeff j =
      ((sliceTrees a b i).filter fun T => T.val.tpower = j).card := by
  classical
  simp [QNat, Polynomial.coeff_monomial, eq_comm]

theorem QNat_coeff_pos_iff (a b i j : ℕ) :
    0 < (QNat a b i).coeff j ↔
      ∃ T : WeakTree a b, T.val.sliceIndex = i ∧ T.val.tpower = j := by
  classical
  rw [QNat_coeff_eq_card, Finset.card_pos]
  simp [Finset.Nonempty, sliceTrees, and_assoc]

theorem Q_coeff_eq_natCast (a b i j : ℕ) :
    (Q a b i).coeff j = ((QNat a b i).coeff j : ℝ) := by
  simp [Q]

theorem Q_coeff_nonneg (a b i j : ℕ) : 0 ≤ (Q a b i).coeff j := by
  rw [Q_coeff_eq_natCast]
  exact Nat.cast_nonneg _

/-- No slice above the finite vertex bound occurs. -/
theorem sliceTrees_eq_empty_of_gt (a b i : ℕ) (hi : (a + b + 1) / 2 < i) :
    sliceTrees a b i = ∅ := by
  classical
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro T hT
  have he : T.val.sliceIndex = i := (Finset.mem_filter.mp hT).2
  have hle := T.val.sliceIndex_le
  omega

theorem QNat_eq_zero_of_gt (a b i : ℕ) (hi : (a + b + 1) / 2 < i) :
    QNat a b i = 0 := by
  simp [QNat, sliceTrees_eq_empty_of_gt a b i hi]

theorem Q_eq_zero_of_gt (a b i : ℕ) (hi : (a + b + 1) / 2 < i) :
    Q a b i = 0 := by
  simp [Q, QNat_eq_zero_of_gt a b i hi]

/-- Both exponent restrictions follow from disjoint depth parity classes. -/
theorem QNat_coeff_eq_zero_of_add_gt (a b i j : ℕ)
    (hij : (a + b + 1) / 2 < i + j) : (QNat a b i).coeff j = 0 := by
  classical
  rw [QNat_coeff_eq_card]
  apply Finset.card_eq_zero.mpr
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro T hT
  have hj : T.val.tpower = j := (Finset.mem_filter.mp hT).2
  have hi : T.val.sliceIndex = i :=
    (Finset.mem_filter.mp (Finset.mem_filter.mp hT).1).2
  have hle := T.val.sliceIndex_add_tpower_le
  omega

theorem Q_coeff_eq_zero_of_add_gt (a b i j : ℕ)
    (hij : (a + b + 1) / 2 < i + j) : (Q a b i).coeff j = 0 := by
  simp [Q_coeff_eq_natCast, QNat_coeff_eq_zero_of_add_gt a b i j hij]

/-- The original exact support bound, including the root parity correction. -/
theorem QNat_coeff_eq_zero_of_sharp_gt (a b i j : ℕ)
    (hij : (a + b) / 2 < i + j) : (QNat a b i).coeff j = 0 := by
  classical
  rw [QNat_coeff_eq_card]
  apply Finset.card_eq_zero.mpr
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro T hT
  have hj : T.val.tpower = j := (Finset.mem_filter.mp hT).2
  have hi : T.val.sliceIndex = i :=
    (Finset.mem_filter.mp (Finset.mem_filter.mp hT).1).2
  have hle : T.val.sliceIndex + T.val.tpower ≤ (a + b) / 2 := by
    simpa only [Nat.add_sub_cancel] using T.val.sliceIndex_add_tpower_le_sharp
  omega

theorem Q_coeff_eq_zero_of_sharp_gt (a b i j : ℕ)
    (hij : (a + b) / 2 < i + j) : (Q a b i).coeff j = 0 := by
  simp [Q_coeff_eq_natCast, QNat_coeff_eq_zero_of_sharp_gt a b i j hij]

theorem QNat_eq_zero_of_sharp_gt (a b i : ℕ) (hi : (a + b) / 2 < i) :
    QNat a b i = 0 := by
  apply Polynomial.ext
  intro j
  rw [Polynomial.coeff_zero]
  exact QNat_coeff_eq_zero_of_sharp_gt a b i j (by omega)

theorem Q_eq_zero_of_sharp_gt (a b i : ℕ) (hi : (a + b) / 2 < i) :
    Q a b i = 0 := by
  simp [Q, QNat_eq_zero_of_sharp_gt a b i hi]

/-- A nonzero original slice has a supported index. -/
theorem Q_nonzero_index_le (a b i : ℕ) (hQ : Q a b i ≠ 0) : i ≤ (a + b) / 2 := by
  by_contra hi
  exact hQ (Q_eq_zero_of_sharp_gt a b i (Nat.lt_of_not_ge hi))

/-- Zero polynomials and constant slices are included in the degree bound. -/
theorem Q_natDegree_le (a b i : ℕ) : (Q a b i).natDegree ≤ (a + b) / 2 - i := by
  apply Polynomial.natDegree_le_iff_coeff_eq_zero.mpr
  intro j hj
  exact Q_coeff_eq_zero_of_sharp_gt a b i j (by omega)

/-- A basic finite support bound; this does not assert the sharper analytic degree. -/
theorem QNat_coeff_eq_zero_of_gt (a b i j : ℕ)
    (hj : (a + b + 1) / 2 < j) : (QNat a b i).coeff j = 0 := by
  classical
  rw [QNat_coeff_eq_card]
  apply Finset.card_eq_zero.mpr
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro T hT
  have he : T.val.tpower = j := (Finset.mem_filter.mp hT).2
  have hle := T.val.tpower_le
  omega

theorem Q_coeff_eq_zero_of_gt (a b i j : ℕ)
    (hj : (a + b + 1) / 2 < j) : (Q a b i).coeff j = 0 := by
  simp [Q_coeff_eq_natCast, QNat_coeff_eq_zero_of_gt a b i j hj]

end Schett
