import RealRooted.Jacobi
import RealRooted.PFPolynomial
import RealRooted.Mathlib.Algebra.Polynomial.Degree.Lemmas
import RealRooted.Mathlib.Algebra.Polynomial.CayleyTransform.Algebra

/-!
Finite polynomial Pfaff transport. Generalized-binomial convolution identities
are proved algebraically; they do not assume a hypergeometric transformation.
-/

namespace Schett.JacobiPfaff

open Polynomial Finset RealRooted

lemma choose_neg_real (a : ℝ) (k : ℕ) :
    Ring.choose (-a) k = (-1 : ℝ)^k * Ring.choose (a+k-1) k := by
  rw [Ring.choose_neg]
  simp only [Units.smul_def, zsmul_eq_mul, Int.cast_negOnePow_natCast]

lemma sign_sq (k : ℕ) : ((-1 : ℝ)^k)^2 = 1 := by
  rw [← pow_mul, mul_comm k 2, pow_mul]
  norm_num

/-- The terminating scalar convolution underlying Jacobi's Pfaff transform. -/
theorem pfaff_binomial_convolution (m j : ℕ) (α β : ℝ) :
    ∑ k ∈ range (j+1),
      (-1 : ℝ)^(j-k) * Ring.choose (α+j) (j-k) *
        Ring.choose (m+α+β+k) k = Ring.choose (m+β) j := by
  let a : ℝ := (m : ℝ)+α+β+1
  have hneg (k : ℕ) : Ring.choose (-a) k =
      (-1 : ℝ)^k * Ring.choose (m+α+β+k) k := by
    rw [choose_neg_real]
    congr 2
    dsimp [a]
    ring
  have hphase (k : ℕ) (hk : k ≤ j) :
      (-1 : ℝ)^(j-k) = (-1 : ℝ)^j * (-1 : ℝ)^k := by
    have hmul : (-1 : ℝ)^(j-k)*(-1 : ℝ)^k = (-1 : ℝ)^j := by
      rw [← pow_add, Nat.sub_add_cancel hk]
    calc
      (-1 : ℝ)^(j-k) = (-1 : ℝ)^(j-k)*(((-1 : ℝ)^k)^2) := by rw [sign_sq, mul_one]
      _ = (-1 : ℝ)^j * (-1 : ℝ)^k := by rw [pow_two, ← mul_assoc, hmul]
  calc
    _ = (-1 : ℝ)^j * ∑ k ∈ range (j+1),
        Ring.choose (-a) k * Ring.choose (α+j) (j-k) := by
      rw [mul_sum]
      apply sum_congr rfl
      intro k hk
      rw [hneg, hphase k (by simpa using hk)]
      ring
    _ = (-1 : ℝ)^j * Ring.choose (-a+(α+j)) j := by
      congr 1
      rw [Ring.add_choose_eq j (Commute.all _ _)]
      exact (Finset.Nat.sum_antidiagonal_eq_sum_range_succ
        (fun k l => Ring.choose (-a) k * Ring.choose (α+j) l) j).symm
    _ = Ring.choose (m+β) j := by
      rw [show -a+(α+j) = -((m : ℝ)+β+1-j) by dsimp [a]; ring,
        choose_neg_real]
      have harg : (m : ℝ)+β+1-j+j-1 = m+β := by ring
      rw [harg, ← mul_assoc, ← pow_two, sign_sq, one_mul]

/-- A binomial extraction factorization, valid at every summation index. -/
theorem binomial_factorization (m j k : ℕ) (α : ℝ) (hkj : k ≤ j) (hjm : j ≤ m) :
    ((m-k).choose (j-k) : ℝ) * Ring.choose (m+α) (m-k) =
      Ring.choose (m+α) (m-j) * Ring.choose (α+j) (j-k) := by
  have hle : m-j ≤ m-k := by omega
  have hsub : m-k-(m-j) = j-k := by omega
  have harg : (m : ℝ)+α-((m-j : ℕ) : ℝ) = α+j := by
    rw [Nat.cast_sub hjm]
    ring
  have h := Ring.choose_smul_choose ((m : ℝ)+α) (n := m-k) (k := m-j) hle
  rw [nsmul_eq_mul, ← Nat.choose_symm hle, hsub, harg] at h
  exact h


noncomputable def binomialJacobi (m : ℕ) (α β : ℝ) : ℝ[X] :=
  ∑ j ∈ range (m+1), monomial j
    (Ring.choose (m+α) (m-j) * Ring.choose (m+β) j)

noncomputable def pfaffJacobi (m : ℕ) (α β : ℝ) : ℝ[X] :=
  ∑ k ∈ range (m+1),
    C (Ring.choose (m+α) (m-k) * Ring.choose (m+α+β+k) k) *
      (X^k * (1-X)^(m-k))

theorem coeff_one_sub_X_pow (n k : ℕ) :
    ((1-X : ℝ[X])^n).coeff k = (n.choose k : ℝ) * (-1 : ℝ)^k := by
  have h : (1-X : ℝ[X])^n = ((1+X : ℝ[X])^n).comp (C (-1)*X) := by
    simp [sub_eq_add_neg]
  rw [h, Polynomial.comp_C_mul_X_coeff, Polynomial.coeff_one_add_X_pow]

theorem coeff_binomialJacobi (m j : ℕ) (α β : ℝ) :
    (binomialJacobi m α β).coeff j = if j ≤ m then
      Ring.choose (m+α) (m-j) * Ring.choose (m+β) j else 0 := by
  classical
  simp [binomialJacobi, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial,
    Finset.mem_range]

theorem natDegree_pfaffJacobi_le (m : ℕ) (α β : ℝ) :
    (pfaffJacobi m α β).natDegree ≤ m := by
  unfold pfaffJacobi
  apply Polynomial.natDegree_sum_le_of_forall_le
  intro k hk
  have hkm : k ≤ m := by simpa using hk
  apply (Polynomial.natDegree_C_mul_le _ _).trans
  calc
    (X^k * (1-X : ℝ[X])^(m-k)).natDegree ≤ k + (m-k) := by
      apply (Polynomial.natDegree_mul_le).trans
      apply add_le_add
      · simp
      · have hlin : (1-X : ℝ[X]).natDegree ≤ 1 := by compute_degree!
        exact (Polynomial.natDegree_pow_le).trans (by simpa [Nat.mul_comm] using Nat.mul_le_mul_right (m-k) hlin)
    _ = m := Nat.add_sub_of_le hkm

/-- Coefficient-level Pfaff transformation, proved by finite Vandermonde convolution. -/
theorem coeff_pfaffJacobi (m j : ℕ) (α β : ℝ) (hjm : j ≤ m) :
    (pfaffJacobi m α β).coeff j =
      Ring.choose (m+α) (m-j) * Ring.choose (m+β) j := by
  classical
  let f : ℕ → ℝ := fun k =>
    if k ≤ j then
      (Ring.choose (m+α) (m-k) * Ring.choose (m+α+β+k) k) *
        ((m-k).choose (j-k) : ℝ) * (-1 : ℝ)^(j-k)
    else 0
  have hcoeff : (pfaffJacobi m α β).coeff j = ∑ k ∈ range (m+1), f k := by
    simp only [pfaffJacobi, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul,
      Polynomial.coeff_X_pow_mul', coeff_one_sub_X_pow]
    apply sum_congr rfl
    intro k hk
    dsimp [f]
    split_ifs <;> ring
  have hrestrict : ∑ k ∈ range (m+1), f k = ∑ k ∈ range (j+1), f k := by
    symm
    apply Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ hjm))
    intro k hk hn
    have hkj : ¬ k ≤ j := by simpa using hn
    simp [f, hkj]
  rw [hcoeff, hrestrict]
  calc
    _ = Ring.choose (m+α) (m-j) *
        ∑ k ∈ range (j+1), (-1 : ℝ)^(j-k) * Ring.choose (α+j) (j-k) *
          Ring.choose (m+α+β+k) k := by
      rw [mul_sum]
      apply sum_congr rfl
      intro k hk
      have hkj : k ≤ j := by simpa using hk
      simp only [f, ite_eq_left hkj]
      have hf := binomial_factorization m j k α hkj hjm
      calc
        _ = (((m-k).choose (j-k) : ℝ) * Ring.choose (m+α) (m-k)) *
            (Ring.choose (m+α+β+k) k * (-1 : ℝ)^(j-k)) := by ring
        _ = _ := by rw [hf]; ring
    _ = _ := by rw [pfaff_binomial_convolution]

/-- Exact equality of finite polynomials, including coefficients above the degree. -/
theorem pfaffJacobi_eq_binomialJacobi (m : ℕ) (α β : ℝ) :
    pfaffJacobi m α β = binomialJacobi m α β := by
  ext j
  rw [coeff_binomialJacobi]
  by_cases hj : j ≤ m
  · rw [ite_eq_left hj, coeff_pfaffJacobi m j α β hj]
  · rw [ite_eq_right hj]
    exact Polynomial.coeff_eq_zero_of_natDegree_lt
      ((natDegree_pfaffJacobi_le m α β).trans_lt (Nat.lt_of_not_ge hj))


/-- The finite coefficient transform is the homogeneous Cayley transform of
`shiftedJacobi(-X)`, for every real pair of parameters. -/
theorem pfaffJacobi_eq_cayley (m : ℕ) (α β : ℝ) :
    pfaffJacobi m α β =
      Polynomial.cayleyTransform m ((shiftedJacobi m α β).comp (-X)) := by
  let q : ℝ[X] := (shiftedJacobi m α β).comp (-X)
  have hqdeg : q.natDegree ≤ m := by
    apply Polynomial.natDegree_le_iff_coeff_eq_zero.mpr
    intro j hj
    dsimp [q]
    rw [show (-X : ℝ[X]) = C (-1)*X by simp, Polynomial.comp_C_mul_X_coeff,
      coeff_shiftedJacobi, ite_eq_right (not_le.mpr hj)]
    simp
  have hcoeff (k : ℕ) (hk : k ≤ m) : q.coeff k =
      Ring.choose (m+α) (m-k) * Ring.choose (m+α+β+k) k := by
    dsimp [q]
    rw [show (-X : ℝ[X]) = C (-1)*X by simp, Polynomial.comp_C_mul_X_coeff,
      coeff_shiftedJacobi, ite_eq_left hk]
    calc
      _ = ((-1 : ℝ)^k)^2 *
          (Ring.choose (m+α) (m-k) * Ring.choose (m+α+β+k) k) := by ring
      _ = _ := by rw [sign_sq, one_mul]
  change pfaffJacobi m α β = Polynomial.cayleyTransform m q
  unfold pfaffJacobi
  rw [Polynomial.cayleyTransform,
    Polynomial.homogenize_eq_sum_range_C_mul_X_pow hqdeg, map_sum]
  apply sum_congr rfl
  intro k hk
  rw [show q.coeff k = Ring.choose (m+α) (m-k) * Ring.choose (m+α+β+k) k
    from hcoeff k (by simpa using hk)]
  simp

/-- The coefficient-defined binomial Jacobi polynomial splits over the reals. -/
theorem binomialJacobi_splits (m : ℕ) (α β : ℝ) (hα : -1 < α) (hβ : -1 < β) :
    (binomialJacobi m α β).Splits := by
  let q : ℝ[X] := (shiftedJacobi m α β).comp (-X)
  have hqs : q.Splits := (RealRooted.shiftedJacobi_splits m hα hβ).comp_neg_X
  have hqd : q.natDegree = m := by
    simp [q, Polynomial.natDegree_comp_neg_X, natDegree_shiftedJacobi m hα hβ]
  rw [← pfaffJacobi_eq_binomialJacobi, pfaffJacobi_eq_cayley]
  change (Polynomial.cayleyTransform m q).Splits
  rw [Polynomial.cayleyTransform_eq_rootFactorProduct hqs hqd]
  apply (Polynomial.Splits.C _).mul
  apply Polynomial.Splits.multisetProd
  intro f hf
  rcases Multiset.mem_map.mp hf with ⟨r, hr, rfl⟩
  exact Polynomial.Splits.of_natDegree_le_one (by compute_degree!)

/-- Pfaff sends every Jacobi zero in `(0,1)` to a strictly negative zero;
no root assertion or polynomial identity is assumed. -/
theorem binomialJacobi_roots_neg (m : ℕ) (α β : ℝ) (hα : -1 < α) (hβ : -1 < β) :
    ∀ r ∈ (binomialJacobi m α β).roots, r < 0 := by
  let q : ℝ[X] := (shiftedJacobi m α β).comp (-X)
  have hqs : q.Splits := (RealRooted.shiftedJacobi_splits m hα hβ).comp_neg_X
  have hqd : q.natDegree = m := by
    simp [q, Polynomial.natDegree_comp_neg_X, natDegree_shiftedJacobi m hα hβ]
  have hq0 : q ≠ 0 := by
    intro hz
    apply RealRooted.shiftedJacobi_ne_zero m hα hβ
    have hback := congrArg (fun f : ℝ[X] => f.comp (-X)) hz
    simpa [q, Polynomial.comp_assoc] using hback
  have hI (z : ℝ) (hz : z ∈ q.roots) : -1 < z ∧ z < 0 := by
    have hroot := Polynomial.isRoot_of_mem_roots hz
    have hp : (shiftedJacobi m α β).IsRoot (-z) := by
      simpa [q, Polynomial.IsRoot.def] using hroot
    have hl := RealRooted.shiftedJacobi_isRoot_mem_Ioo m hα hβ hp
    constructor <;> linarith [hl.1, hl.2]
  let factors : Multiset ℝ[X] := q.roots.map (fun z => (1+C z)*X-C z)
  have hfactor : binomialJacobi m α β = C q.leadingCoeff * factors.prod := by
    rw [← pfaffJacobi_eq_binomialJacobi, pfaffJacobi_eq_cayley]
    exact Polynomial.cayleyTransform_eq_rootFactorProduct hqs hqd
  have hden (z : ℝ) (hz : z ∈ q.roots) : 1+z ≠ 0 := by
    linarith [(hI z hz).1]
  have hfac0 : 0 ∉ factors := by
    intro hz
    rcases Multiset.mem_map.mp hz with ⟨z, hz, heq⟩
    have hc := congrArg (fun f : ℝ[X] => f.coeff 1) heq
    simp at hc
    exact hden z hz hc
  intro r hr
  rw [hfactor, Polynomial.roots_C_mul _ (Polynomial.leadingCoeff_ne_zero.mpr hq0),
    Polynomial.roots_multiset_prod factors hfac0] at hr
  rcases Multiset.mem_bind.mp hr with ⟨f, hf, hrf⟩
  rcases Multiset.mem_map.mp hf with ⟨z, hz, rfl⟩
  rw [show (1+C z)*X-C z = C (1+z)*X-C z by simp,
    Polynomial.roots_C_mul_X_sub_C z (hden z hz)] at hrf
  have heq : r = (1+z)⁻¹*z := by simpa using hrf
  rw [heq]
  exact mul_neg_of_pos_of_neg (inv_pos.mpr (by linarith [(hI z hz).1])) (hI z hz).2


theorem binomialJacobi_hasNonnegCoeffs (m : ℕ) (α β : ℝ)
    (hα : -1 < α) (hβ : -1 < β) : HasNonnegCoeffs (binomialJacobi m α β) := by
  intro j
  rw [coeff_binomialJacobi]
  split_ifs with hj
  · apply mul_nonneg
    · apply le_of_lt
      apply Polynomial.ring_choose_pos
      have hle : ((m-j : ℕ) : ℝ) ≤ m := by exact_mod_cast Nat.sub_le m j
      linarith
    · apply le_of_lt
      apply Polynomial.ring_choose_pos
      have hle : (j : ℝ) ≤ m := by exact_mod_cast hj
      linarith
  · exact le_rfl

theorem binomialJacobi_isPF (m : ℕ) (α β : ℝ) (hα : -1 < α) (hβ : -1 < β) :
    IsPFPolynomial (binomialJacobi m α β) :=
  IsPFPolynomial.of_realRooted_nonneg (binomialJacobi_hasNonnegCoeffs m α β hα hβ)
    (binomialJacobi_splits m α β hα hβ)

theorem natDegree_binomialJacobi (m : ℕ) (α β : ℝ) (hβ : -1 < β) :
    (binomialJacobi m α β).natDegree = m := by
  apply Polynomial.natDegree_eq_of_le_of_coeff_ne_zero
  · rw [← pfaffJacobi_eq_binomialJacobi]
    exact natDegree_pfaffJacobi_le m α β
  · rw [coeff_binomialJacobi, ite_eq_left le_rfl]
    simp only [Nat.sub_self, Ring.choose_zero_right, one_mul]
    exact (Polynomial.ring_choose_pos (by linarith : (m : ℝ)-1 < m+β)).ne'

/-- Coefficient-defined terminating 2F1 base, with generalized-binomial
ratios standing for the falling/rising-factorial quotient. -/
noncomputable def normalizedBase (m : ℕ) (q b : ℝ) : ℝ[X] :=
  ∑ j ∈ range (m+1), monomial j
    ((m.choose j : ℝ) * Ring.choose (m+b) j / Ring.choose (q+j-1) j)

theorem coeff_normalizedBase (m j : ℕ) (q b : ℝ) :
    (normalizedBase m q b).coeff j = if j ≤ m then
      (m.choose j : ℝ) * Ring.choose (m+b) j / Ring.choose (q+j-1) j else 0 := by
  classical
  simp [normalizedBase, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial,
    Finset.mem_range]

theorem choose_rising_pos (q : ℝ) (hq : 0 < q) (j : ℕ) :
    0 < Ring.choose (q+j-1) j := Polynomial.ring_choose_pos (by linarith)

theorem normalization_pos (m : ℕ) (q : ℝ) (hq : 0 < q) :
    0 < Ring.choose (m+q-1) m := Polynomial.ring_choose_pos (by linarith)

/-- Exact normalization identity for every coefficient, including j>m. -/
theorem normalizedBase_eq_binomialJacobi (m : ℕ) (q b : ℝ) (hq : 0 < q) :
    C (Ring.choose (m+q-1) m) * normalizedBase m q b =
      binomialJacobi m (q-1) b := by
  ext j
  rw [Polynomial.coeff_C_mul, coeff_normalizedBase, coeff_binomialJacobi]
  by_cases hj : j ≤ m
  · rw [ite_eq_left hj, ite_eq_left hj]
    have hfac := binomial_factorization m j 0 (q-1) (Nat.zero_le _) hj
    have harg1 : (m : ℝ)+(q-1) = m+q-1 := by ring
    have harg2 : q-1+(j : ℝ) = q+j-1 := by ring
    simp only [Nat.sub_zero, harg1, harg2] at hfac
    rw [harg1]
    have hden := (choose_rising_pos q hq j).ne'
    have hmul := congrArg (fun x : ℝ => x * Ring.choose (m+b) j) hfac
    field_simp [hden]
    nlinarith only [hmul]
  · simp [hj]

theorem normalizedBase_splits (m : ℕ) (q b : ℝ) (hq : 0 < q) (hb : -1 < b) :
    (normalizedBase m q b).Splits := by
  have hs := binomialJacobi_splits m (q-1) b (by linarith) hb
  rw [← normalizedBase_eq_binomialJacobi m q b hq] at hs
  exact (Polynomial.splits_mul_iff_right
    (Polynomial.C_ne_zero.mpr (normalization_pos m q hq).ne') (Polynomial.Splits.C _)).mp hs

theorem normalizedBase_isPF (m : ℕ) (q b : ℝ) (hq : 0 < q) (hb : -1 < b) :
    IsPFPolynomial (normalizedBase m q b) := by
  apply IsPFPolynomial.of_realRooted_nonneg ?_ (normalizedBase_splits m q b hq hb)
  intro j
  rw [coeff_normalizedBase]
  split_ifs with hj
  · apply div_nonneg
    · apply mul_nonneg (Nat.cast_nonneg _)
      apply le_of_lt
      apply Polynomial.ring_choose_pos
      have hle : (j : ℝ) ≤ m := by exact_mod_cast hj
      linarith
    · exact (choose_rising_pos q hq j).le
  · exact le_rfl

@[simp] theorem normalizedBase_coeff_zero (m : ℕ) (q b : ℝ) :
    (normalizedBase m q b).coeff 0 = 1 := by simp [coeff_normalizedBase]

theorem normalizedBase_roots_neg (m : ℕ) (q b : ℝ) (hq : 0 < q) (hb : -1 < b) :
    ∀ r ∈ (normalizedBase m q b).roots, r < 0 := by
  intro r hr
  have hle := (normalizedBase_isPF m q b hq hb).roots_nonpos r hr
  have hne : r ≠ 0 := by
    intro hz
    have hroot := Polynomial.isRoot_of_mem_roots hr
    rw [Polynomial.IsRoot.def, hz, ← Polynomial.coeff_zero_eq_eval_zero,
      normalizedBase_coeff_zero] at hroot
    exact one_ne_zero hroot
  exact lt_of_le_of_ne hle hne

theorem natDegree_normalizedBase (m : ℕ) (q b : ℝ) (hq : 0 < q) (hb : -1 < b) :
    (normalizedBase m q b).natDegree = m := by
  have h := congrArg Polynomial.natDegree (normalizedBase_eq_binomialJacobi m q b hq)
  rw [Polynomial.natDegree_C_mul (normalization_pos m q hq).ne',
    natDegree_binomialJacobi m (q-1) b hb] at h
  exact h

end Schett.JacobiPfaff
