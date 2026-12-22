import RealRooted.VeroneseMatrix
import RealRooted.PFPolynomial

/-!
Exact even/odd binomial coefficient sections. The coefficient-defined
polynomial is identified with a Veronese section of `(1 + X)^D`; splitting
and strict negative roots are conclusions of the checked section theorem.
-/

namespace Schett.FiniteBinomialBase

open Polynomial RealRooted

noncomputable def binomialSection (D e : ℕ) : ℝ[X] :=
  ∑ j ∈ Finset.range (D + 1), monomial j (D.choose (2 * j + e) : ℝ)

theorem coeff_binomialSection (D e j : ℕ) :
    (binomialSection D e).coeff j = (D.choose (2 * j + e) : ℝ) := by
  classical
  simp only [binomialSection, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial]
  by_cases hj : j < D + 1
  · simp [hj]
  · have hDj : D < 2 * j + e := by omega
    simp [hj, Nat.choose_eq_zero_of_lt hDj]

theorem hasNonnegCoeffs_binomialSection (D e : ℕ) :
    HasNonnegCoeffs (binomialSection D e) := by
  intro j
  rw [coeff_binomialSection]
  exact Nat.cast_nonneg _

/-- The finite sum is exactly the appropriate section, not a root-defined proxy. -/
theorem binomialSection_eq_veronese (D e : ℕ) :
    binomialSection D e = veroneseSectionPolynomial 2 e ((1 + X : ℝ[X]) ^ D) := by
  ext j
  rw [coeff_binomialSection, coeff_veroneseSectionPolynomial (by norm_num),
    Polynomial.coeff_one_add_X_pow]
  simp only [Nat.add_comm]

theorem binomialSection_splits (D e : ℕ) (he : e < 2) :
    (binomialSection D e).Splits := by
  have hp : HasNonnegCoeffs ((1 + X : ℝ[X]) ^ D) := by
    intro j
    rw [Polynomial.coeff_one_add_X_pow]
    exact Nat.cast_nonneg _
  have hs : ((1 + X : ℝ[X]) ^ D).Splits := by
    apply Polynomial.Splits.pow
    exact Polynomial.Splits.of_natDegree_le_one (by compute_degree!)
  rw [binomialSection_eq_veronese]
  rcases veroneseSectionPolynomial_eq_zero_or_splits he hp hs with hz | hs
  · rw [hz]
    exact Polynomial.Splits.zero
  · exact hs

theorem binomialSection_isPF (D e : ℕ) (he : e < 2) :
    IsPFPolynomial (binomialSection D e) :=
  IsPFPolynomial.of_realRooted_nonneg (hasNonnegCoeffs_binomialSection D e)
    (binomialSection_splits D e he)

theorem coeff_zero_pos (D e : ℕ) (he : e ≤ D) :
    0 < (binomialSection D e).coeff 0 := by
  rw [coeff_binomialSection]
  simpa using (show (0 : ℝ) < (D.choose e : ℝ) by exact_mod_cast Nat.choose_pos he)

theorem binomialSection_ne_zero (D e : ℕ) (he : e ≤ D) :
    binomialSection D e ≠ 0 := by
  intro hz
  have h := coeff_zero_pos D e he
  rw [hz, coeff_zero] at h
  exact (lt_irrefl 0) h

theorem binomialSection_roots_neg (D e : ℕ) (he : e < 2) (hD : e ≤ D) :
    ∀ r ∈ (binomialSection D e).roots, r < 0 := by
  intro r hr
  have hle := (binomialSection_isPF D e he).roots_nonpos r hr
  have hne : r ≠ 0 := by
    intro hz
    have hroot := Polynomial.isRoot_of_mem_roots hr
    rw [Polynomial.IsRoot.def, hz, ← Polynomial.coeff_zero_eq_eval_zero] at hroot
    exact (coeff_zero_pos D e hD).ne' hroot
  exact lt_of_le_of_ne hle hne

/-- The natural degree and upper summation index are the physical half-degree. -/
theorem natDegree_binomialSection (D e : ℕ) (he : e ≤ D) :
    (binomialSection D e).natDegree = (D - e) / 2 := by
  apply Polynomial.natDegree_eq_of_le_of_coeff_ne_zero
  · apply Polynomial.natDegree_le_iff_coeff_eq_zero.mpr
    intro j hj
    rw [coeff_binomialSection, Nat.choose_eq_zero_of_lt]
    · simp
    · omega
  · rw [coeff_binomialSection]
    exact_mod_cast (Nat.choose_pos (show 2 * ((D-e)/2) + e ≤ D by omega)).ne'

/-- The coefficient-defined section equals the exact short sum used in the high-C symbol. -/
theorem binomialSection_eq_short_sum (D e : ℕ) (he : e ≤ D) :
    binomialSection D e =
      ∑ j ∈ Finset.range ((D-e)/2 + 1), monomial j (D.choose (2*j+e) : ℝ) := by
  classical
  ext j
  rw [coeff_binomialSection]
  simp only [Polynomial.finsetSum_coeff, Polynomial.coeff_monomial]
  by_cases hj : j < (D-e)/2 + 1
  · simp [hj]
  · have hDj : D < 2*j+e := by omega
    simp [hj, Nat.choose_eq_zero_of_lt hDj]

end Schett.FiniteBinomialBase
