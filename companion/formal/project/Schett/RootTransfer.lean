import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Tactic.Linarith

/-!
The final root-location implication used by the two-label Schett proof.
The source identity and stability of the physical output are separate proof
obligations; this module does not assume that they have been established.
-/

namespace Schett

/-- The literal root-location claim, including constants and repeated roots. -/
def HasNonpositiveRealZeros (q : Polynomial ℝ) : Prop :=
  ∀ z : ℂ, q.eval₂ (algebraMap ℝ ℂ) z = 0 → z.im = 0 ∧ z.re ≤ 0

/-- Nonvanishing on the open right half-plane of the parity lift. -/
def ParityLiftStable (q : Polynomial ℝ) (ε : ℕ) : Prop :=
  ∀ w : ℂ, 0 < w.re → w ^ ε * q.eval₂ (algebraMap ℝ ℂ) (w ^ 2) ≠ 0

/-- The parity lift as an actual polynomial, including arbitrary zero order. -/
noncomputable def parityLiftPolynomial (q : Polynomial ℝ) (ε : ℕ) : Polynomial ℂ :=
  Polynomial.X ^ ε * (q.map (algebraMap ℝ ℂ)).comp (Polynomial.X ^ 2)

@[simp] theorem parityLiftPolynomial_eval (q : Polynomial ℝ) (ε : ℕ) (w : ℂ) :
    (parityLiftPolynomial q ε).eval w =
      w ^ ε * q.eval₂ (algebraMap ℝ ℂ) (w ^ 2) := by
  simp [parityLiftPolynomial, Polynomial.eval_map]

theorem parityLiftPolynomial_ne_zero {q : Polynomial ℝ} {ε : ℕ} (hq : q ≠ 0) :
    parityLiftPolynomial q ε ≠ 0 := by
  apply mul_ne_zero (pow_ne_zero _ Polynomial.X_ne_zero)
  intro hcomp
  rcases Polynomial.comp_eq_zero_iff.mp hcomp with hm | ⟨_, hconstant⟩
  · exact (Polynomial.map_ne_zero hq) hm
  · have hdegree := congrArg Polynomial.natDegree hconstant
    simp at hdegree

/-- Stability of `w^ε q(w²)` forces every zero of `q` onto the nonpositive
real axis. This also handles a root at zero and either parity. -/
theorem nonpositive_real_zeros_of_parity_lift_stable {q : Polynomial ℝ} {ε : ℕ}
    (hstable : ParityLiftStable q ε) : HasNonpositiveRealZeros q := by
  intro z hz
  obtain ⟨w, hw⟩ := IsAlgClosed.exists_pow_nat_eq z (n := 2) (by decide)
  have hright : ¬ 0 < w.re := by
    intro hr
    apply hstable w hr
    rw [hw, hz, mul_zero]
  have hleft : ¬ w.re < 0 := by
    intro hl
    apply hstable (-w) (by simpa using neg_pos.mpr hl)
    rw [neg_sq, hw, hz, mul_zero]
  have hwr : w.re = 0 := le_antisymm (le_of_not_gt hright) (le_of_not_gt hleft)
  rw [← hw, pow_two]
  constructor
  · simp [Complex.mul_im, hwr]
  · simp only [Complex.mul_re, hwr, zero_mul, zero_sub]
    exact neg_nonpos.mpr (mul_self_nonneg _)

/-- The exact positive normalization in the source identity can be retained
without affecting the endpoint implication. -/
theorem nonpositive_real_zeros_of_stable_output {q : Polynomial ℝ} {ε : ℕ}
    {Y : ℂ → ℂ} {k : ℂ}
    (hidentity : ∀ w, Y w = k * (w ^ ε * q.eval₂ (algebraMap ℝ ℂ) (w ^ 2)))
    (hstable : ∀ w : ℂ, 0 < w.re → Y w ≠ 0) : HasNonpositiveRealZeros q := by
  apply nonpositive_real_zeros_of_parity_lift_stable (ε := ε)
  intro w hw hzero
  apply hstable w hw
  rw [hidentity, hzero, mul_zero]

/-- A stable-or-zero physical output and an exact nonzero normalization suffice.
The zero-output alternative is excluded using the original polynomial's
nonvanishing hypothesis, rather than discarded by convention. -/
theorem nonpositive_real_zeros_of_stable_or_zero_output
    {q : Polynomial ℝ} {ε : ℕ} {Y : Polynomial ℂ} {k : ℂ}
    (hq : q ≠ 0) (hk : k ≠ 0)
    (hidentity : Y = Polynomial.C k * parityLiftPolynomial q ε)
    (hstable : Y = 0 ∨ ∀ w : ℂ, 0 < w.re → Y.eval w ≠ 0) :
    HasNonpositiveRealZeros q := by
  rcases hstable with hzero | hstable
  · have hY : Y ≠ 0 := by
      rw [hidentity]
      exact mul_ne_zero (Polynomial.C_ne_zero.mpr hk) (parityLiftPolynomial_ne_zero hq)
    exact False.elim (hY hzero)
  · apply nonpositive_real_zeros_of_stable_output
      (Y := fun w => Y.eval w) (k := k) (ε := ε) ?_ hstable
    intro w
    simp [hidentity]

end Schett
