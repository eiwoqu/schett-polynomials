import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Order.IntermediateValue

/-!
The real-analysis endpoint of the Schett barrier argument.  These lemmas do not
assume the existence of a first zero or its derivative sign: both are proved.
The algebraic barrier must separately supply the positive derivative at zeros.
-/

open Set Filter
open scoped Topology

namespace Schett

/-- At a zero reached from nonnegative values on its left, the derivative is
nonpositive.  No monotonicity assumption is needed. -/
theorem derivative_nonpos_at_first_zero {f : ℝ → ℝ} {a c d : ℝ}
    (hac : a < c) (hc : f c = 0)
    (hleft : ∀ y ∈ Ioo a c, 0 ≤ f y) (hd : HasDerivAt f d c) : d ≤ 0 := by
  apply le_of_tendsto (hd.tendsto_slope.mono_left (nhdsLT_le_nhdsNE c))
  filter_upwards [Ioo_mem_nhdsLT hac] with y hy
  simp only [slope_fun_def_field, hc, sub_zero]
  exact div_nonpos_of_nonneg_of_nonpos (hleft y hy) (sub_nonpos.mpr hy.2.le)

/-- A continuous function that starts positive and has positive derivative at
every subsequent zero remains positive. -/
theorem positive_on_Ici_of_positive_derivative_at_zeros {f : ℝ → ℝ} {a : ℝ}
    (hf : Continuous f) (ha : 0 < f a)
    (hzero : ∀ c, a < c → f c = 0 → ∃ d, HasDerivAt f d c ∧ 0 < d) :
    ∀ b, a ≤ b → 0 < f b := by
  intro b hab
  by_contra hb
  have hb' : f b ≤ 0 := le_of_not_gt hb
  obtain ⟨z, hz, hfz⟩ := intermediate_value_Icc' hab hf.continuousOn
    (show (0 : ℝ) ∈ Icc (f b) (f a) from ⟨hb', ha.le⟩)
  let Z : Set ℝ := Icc a b ∩ f ⁻¹' {0}
  have hZ : IsCompact Z := isCompact_Icc.inter_right
    (isClosed_singleton.preimage hf)
  have hZne : Z.Nonempty := ⟨z, hz, hfz⟩
  obtain ⟨c, hc⟩ := hZ.exists_isLeast hZne
  have hcI : c ∈ Icc a b := hc.1.1
  have hfc : f c = 0 := hc.1.2
  have hac : a < c := lt_of_le_of_ne hcI.1 (by
    intro heq
    have : f a = 0 := heq.symm ▸ hfc
    exact (ne_of_gt ha) this)
  have hleft : ∀ y ∈ Ioo a c, 0 ≤ f y := by
    intro y hy
    by_contra hyf
    have hyf' : f y < 0 := lt_of_not_ge hyf
    obtain ⟨w, hw, hfw⟩ := intermediate_value_Icc' hy.1.le hf.continuousOn
      (show (0 : ℝ) ∈ Icc (f y) (f a) from ⟨hyf'.le, ha.le⟩)
    have hwZ : w ∈ Z := ⟨⟨hw.1, hw.2.trans (hy.2.le.trans hcI.2)⟩, hfw⟩
    exact (not_le_of_gt (hw.2.trans_lt hy.2)) (hc.2 hwZ)
  obtain ⟨d, hd, hdpos⟩ := hzero c hac hfc
  exact (not_le_of_gt hdpos) (derivative_nonpos_at_first_zero hac hfc hleft hd)

/-- The version used for a polynomial that is positive sufficiently close to
zero on the right, including when it vanishes at the origin itself. -/
theorem positive_on_Ioi_of_initial_positive {f : ℝ → ℝ}
    (hf : Continuous f)
    (hinit : ∃ ε > 0, ∀ x, 0 < x → x < ε → 0 < f x)
    (hzero : ∀ c, 0 < c → f c = 0 → ∃ d, HasDerivAt f d c ∧ 0 < d) :
    ∀ b, 0 < b → 0 < f b := by
  obtain ⟨ε, hε, hinit⟩ := hinit
  intro b hb
  let a := min b (ε / 2)
  have ha : 0 < a := lt_min hb (half_pos hε)
  have hae : a < ε := (min_le_right _ _).trans_lt (half_lt_self hε)
  apply positive_on_Ici_of_positive_derivative_at_zeros hf (hinit a ha hae)
    (fun c hac hc => hzero c (ha.trans hac) hc) b (min_le_left _ _)

end Schett
