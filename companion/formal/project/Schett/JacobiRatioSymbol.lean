import RealRooted.Jacobi
import RealRooted.Hadamard.SchurSzegoSigns

/-!
The finite rising-factorial-ratio multiplier used by the coefficient
functional proof. The symbol is defined by its coefficients and then identified
with a shifted Jacobi polynomial; real-rootedness is not a definition.
-/

namespace Schett.JacobiRatioSymbol

open Polynomial RealRooted

noncomputable def weight (p q : ℝ) (j : ℕ) : ℝ :=
  Ring.choose (p+j-1) j / Ring.choose (q+j-1) j

noncomputable def symbol (m : ℕ) (p q : ℝ) : Polynomial ℝ :=
  ∑ j ∈ Finset.range (m+1), monomial j ((m.choose j : ℝ)*weight p q j)

theorem coeff_symbol (m j : ℕ) (p q : ℝ) :
    (symbol m p q).coeff j = if j ≤ m then (m.choose j : ℝ)*weight p q j else 0 := by
  classical
  simp [symbol, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial,
    Finset.mem_range]

theorem choose_rising_pos (q : ℝ) (hq : 0 < q) (j : ℕ) :
    0 < Ring.choose (q+j-1) j := Polynomial.ring_choose_pos (by linarith)

theorem weight_pos (p q : ℝ) (hp : 0 < p) (hq : 0 < q) (j : ℕ) :
    0 < weight p q j := div_pos (choose_rising_pos p hp j) (choose_rising_pos q hq j)

theorem normalization_pos (m : ℕ) (q : ℝ) (hq : 0 < q) :
    0 < Ring.choose (m+q-1) m := Polynomial.ring_choose_pos (by linarith)

theorem choose_factorization (m j : ℕ) (q : ℝ) (hj : j ≤ m) :
    (m.choose j : ℝ)*Ring.choose (m+q-1) m =
      Ring.choose (m+q-1) (m-j)*Ring.choose (q+j-1) j := by
  have h := Ring.choose_smul_choose ((m : ℝ)+q-1) (n := m) (k := m-j) (Nat.sub_le m j)
  have harg : (m : ℝ)+q-1-((m-j : ℕ) : ℝ) = q+j-1 := by
    rw [Nat.cast_sub hj]
    ring
  rw [Nat.sub_sub_self hj, Nat.choose_symm hj, nsmul_eq_mul, harg] at h
  exact h

/-- Exact finite coefficient identity, including every index outside the degree. -/
theorem symbol_eq_jacobi (m : ℕ) (p q : ℝ) (hq : 0 < q) :
    C (Ring.choose (m+q-1) m)*symbol m p q =
      (shiftedJacobi m (q-1) (p-m-q)).comp (-X) := by
  ext j
  rw [coeff_C_mul, coeff_symbol]
  rw [show (-X : ℝ[X]) = C (-1)*X by simp, Polynomial.comp_C_mul_X_coeff,
    coeff_shiftedJacobi]
  by_cases hj : j ≤ m
  · rw [ite_eq_left hj, ite_eq_left hj]
    have harg1 : (m : ℝ)+(q-1) = m+q-1 := by ring
    have harg2 : (m : ℝ)+q-1+(p-m-q)+j = p+j-1 := by ring
    rw [harg1, harg2]
    have hphase : ((-1 : ℝ)^j)^2 = 1 := by
      rw [← pow_mul, mul_comm j 2, pow_mul]
      norm_num
    rw [show (-1 : ℝ)^j*Ring.choose (m+q-1) (m-j)*Ring.choose (p+j-1) j*(-1)^j =
      ((-1 : ℝ)^j)^2*(Ring.choose (m+q-1) (m-j)*Ring.choose (p+j-1) j) by ring,
      hphase, one_mul]
    have hden : Ring.choose (q+j-1) j ≠ 0 := (choose_rising_pos q hq j).ne'
    have hfactor := congrArg (fun z : ℝ => z*Ring.choose (p+j-1) j)
      (choose_factorization m j q hj)
    unfold weight
    field_simp [hden]
    nlinarith only [hfactor]
  · simp [hj]

theorem degree_bound (m : ℕ) (p q : ℝ) : (symbol m p q).natDegree ≤ m := by
  apply Polynomial.natDegree_le_iff_coeff_eq_zero.mpr
  intro j hj
  simp [coeff_symbol, not_le.mpr hj]

theorem symbol_splits (m : ℕ) (p q : ℝ) (hq : 0 < q)
    (hbound : (m : ℝ)+q-1 < p) : (symbol m p q).Splits := by
  have hs := (RealRooted.shiftedJacobi_splits m (by linarith : -1 < q-1)
    (by linarith : -1 < p-m-q)).comp_neg_X
  rw [← symbol_eq_jacobi m p q hq] at hs
  exact (Polynomial.splits_mul_iff_right
    (Polynomial.C_ne_zero.mpr (normalization_pos m q hq).ne') (Polynomial.Splits.C _)).mp hs

theorem symbol_roots_neg (m : ℕ) (p q : ℝ) (hq : 0 < q)
    (hbound : (m : ℝ)+q-1 < p) :
    ∀ r ∈ (symbol m p q).roots, r < 0 := by
  intro r hr
  have hroot := Polynomial.isRoot_of_mem_roots hr
  have heval := congrArg (fun f : ℝ[X] => f.eval r) (symbol_eq_jacobi m p q hq)
  simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_comp,
    Polynomial.eval_neg, Polynomial.eval_X] at heval
  rw [Polynomial.IsRoot.def] at hroot
  rw [hroot, mul_zero] at heval
  have hloc := RealRooted.shiftedJacobi_isRoot_mem_Ioo m
    (by linarith : -1 < q-1) (by linarith : -1 < p-m-q)
    (show (shiftedJacobi m (q-1) (p-m-q)).IsRoot (-r) from heval.symm)
  linarith [hloc.1]

theorem symbol_isPF (m : ℕ) (p q : ℝ) (hp : 0 < p) (hq : 0 < q)
    (hbound : (m : ℝ)+q-1 < p) : IsPFPolynomial (symbol m p q) := by
  apply IsPFPolynomial.of_realRooted_nonneg ?_ (symbol_splits m p q hq hbound)
  intro j
  rw [coeff_symbol]
  split_ifs
  · exact mul_nonneg (Nat.cast_nonneg _) (weight_pos p q hp hq j).le
  · exact le_rfl

/-- A finite multiplier conclusion with the exact coefficient-defined symbol. -/
theorem multiplier_splits (m : ℕ) (p q : ℝ) (hq : 0 < q)
    (hbound : (m : ℝ)+q-1 < p) {f : Polynomial ℝ}
    (hfdeg : f.natDegree ≤ m) (hf : f.Splits) :
    (schurSzegoComp m f (symbol m p q)).Splits :=
  splits_schurSzegoComp_of_roots_neg hfdeg hf (degree_bound m p q)
    (symbol_splits m p q hq hbound) (symbol_roots_neg m p q hq hbound)

end Schett.JacobiRatioSymbol
