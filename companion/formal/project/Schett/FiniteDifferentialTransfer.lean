import RealRooted.HermiteBiehler.Basic
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Algebra.Polynomial.Splits
import Schett.KernelEuler

/-!
The finite vector field (1-X²) d/dX + D X preserves the degree-D
polynomial space. Its positive-real logarithmic quotient gives preservation
of right-half-plane stability after addition of a strictly positive-real
constant. All degree and nonvanishing conditions are explicit.
-/

namespace Schett.FiniteDifferentialTransfer

open Polynomial RealRooted

noncomputable def vectorField (D : ℕ) (f : ℂ[X]) : ℂ[X] :=
  (1-X^2)*f.derivative + C (D : ℂ)*X*f

noncomputable def shifted (D : ℕ) (ζ : ℂ) (f : ℂ[X]) : ℂ[X] :=
  vectorField D f + C ζ*f

theorem vectorField_eq (D : ℕ) (f : ℂ[X]) :
    vectorField D f = f.derivative + X*(C (D : ℂ)*f-X*f.derivative) := by
  unfold vectorField
  ring

theorem vectorField_degree_le (D : ℕ) (f : ℂ[X]) (hf : f.natDegree ≤ D) :
    (vectorField D f).natDegree ≤ D := by
  apply Polynomial.natDegree_le_iff_coeff_eq_zero.mpr
  intro j hj
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show j ≠ 0 by omega)
  rw [vectorField_eq, Polynomial.coeff_add, Polynomial.coeff_derivative,
    Polynomial.coeff_X_mul, Polynomial.coeff_sub, Polynomial.coeff_C_mul,
    Schett.KernelEuler.coeff_X_derivative]
  have hz : f.coeff (k+1+1) = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
  rw [hz, zero_mul, zero_add]
  rcases eq_or_lt_of_le (show D ≤ k by omega) with heq | hlt
  · rw [heq]
    ring
  · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (hf.trans_lt hlt)]
    ring

theorem shifted_degree_le (D : ℕ) (ζ : ℂ) (f : ℂ[X]) (hf : f.natDegree ≤ D) :
    (shifted D ζ f).natDegree ≤ D := by
  exact (Polynomial.natDegree_add_le _ _).trans
    (max_le (vectorField_degree_le D f hf) ((Polynomial.natDegree_C_mul_le _ _).trans hf))

theorem positive_real_fraction (z a : ℂ) (hz : 0 < z.re) (ha : 0 ≤ a.re) :
    0 < ((1+a*z)/(z+a)).re := by
  have hden : z+a ≠ 0 := by
    intro h
    have := congrArg Complex.re h
    simp only [Complex.add_re, Complex.zero_re] at this
    linarith
  have hnorm : 0 < Complex.normSq (z+a) := Complex.normSq_pos.mpr hden
  rw [Complex.div_re]
  rw [← add_div]
  apply div_pos _ hnorm
  simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
    Complex.one_re, Complex.one_im]
  have h1 : 0 < z.re*(1+a.re^2+a.im^2) := mul_pos hz (by positivity)
  have h2 : 0 ≤ a.re*(1+z.re^2+z.im^2) := mul_nonneg ha (by positivity)
  nlinarith only [h1, h2]

theorem root_fraction_pos (f : ℂ[X]) (hf : IsRightHalfPlaneStable f)
    (z : ℂ) (hz : 0 < z.re) (r : ℂ) (hr : r ∈ f.roots) :
    0 < ((1-r*z)/(z-r)).re := by
  have hroot := Polynomial.isRoot_of_mem_roots hr
  have hrnonpos : r.re ≤ 0 := le_of_not_gt fun h => hf r h hroot
  simpa only [neg_mul, ← sub_eq_add_neg, Complex.neg_re] using
    positive_real_fraction z (-r) hz (by simpa using hrnonpos)

theorem root_fraction_identity (z r : ℂ) (hne : z-r ≠ 0) :
    (1-r*z)/(z-r) = (1-z^2)*(1/(z-r))+z := by
  field_simp
  ring

theorem logarithmic_quotient (D : ℕ) (f : ℂ[X]) (z : ℂ) (hfz : f.eval z ≠ 0) :
    (vectorField D f).eval z/f.eval z =
      (f.roots.map (fun r => (1-r*z)/(z-r))).sum +
        ((D : ℂ)-(f.natDegree : ℂ))*z := by
  have hs := IsAlgClosed.splits f
  have hfne : f ≠ 0 := fun h => hfz (by simp [h])
  have hsum : (f.roots.map (fun r => (1-r*z)/(z-r))).sum =
      (1-z^2)*(f.roots.map (fun r => 1/(z-r))).sum + (f.natDegree : ℂ)*z := by
    have heq : f.roots.map (fun r => (1-r*z)/(z-r)) =
        f.roots.map (fun r => (1-z^2)*(1/(z-r))+z) := by
      apply Multiset.map_congr rfl
      intro r hr
      apply root_fraction_identity
      intro heq
      have heqzr := sub_eq_zero.mp heq
      exact hfz (heqzr ▸ Polynomial.isRoot_of_mem_roots hr)
    rw [heq, Multiset.sum_map_add, Multiset.sum_map_mul_left]
    simp [Multiset.sum_replicate, nsmul_eq_mul,
      ← hs.natDegree_eq_card_roots]
  rw [← hs.eval_derivative_div_eval_of_ne_zero hfz] at hsum
  simp only [vectorField, Polynomial.eval_add, Polynomial.eval_mul,
    Polynomial.eval_sub, Polynomial.eval_one, Polynomial.eval_pow,
    Polynomial.eval_X, Polynomial.eval_C]
  rw [hsum]
  field_simp
  ring

theorem logarithmic_quotient_re_nonneg (D : ℕ) (f : ℂ[X])
    (hdegree : f.natDegree ≤ D) (hf : IsRightHalfPlaneStable f)
    (z : ℂ) (hz : 0 < z.re) :
    0 ≤ ((vectorField D f).eval z/f.eval z).re := by
  rw [logarithmic_quotient D f z (hf z hz), Complex.add_re]
  have hs : 0 ≤ (f.roots.map (fun r => (1-r*z)/(z-r))).sum.re := by
    rw [show (f.roots.map (fun r => (1-r*z)/(z-r))).sum.re =
      ((f.roots.map (fun r => (1-r*z)/(z-r))).map Complex.re).sum from
        map_multiset_sum Complex.reAddGroupHom _]
    apply Multiset.sum_nonneg
    intro x hx
    simp only [Multiset.mem_map] at hx
    obtain ⟨v, ⟨r, hr, rfl⟩, rfl⟩ := hx
    exact (root_fraction_pos f hf z hz r hr).le
  have hd : (f.natDegree : ℝ) ≤ D := by exact_mod_cast hdegree
  have hrest : 0 ≤ (((D : ℂ)-(f.natDegree : ℂ))*z).re := by
    simp only [Complex.mul_re, Complex.sub_re, Complex.natCast_re,
      Complex.sub_im, Complex.natCast_im, sub_self, zero_mul, sub_zero]
    exact mul_nonneg (sub_nonneg.mpr hd) hz.le
  exact add_nonneg hs hrest

theorem shifted_preserves_stability (D : ℕ) (ζ : ℂ) (hζ : 0 < ζ.re)
    (f : ℂ[X]) (hdegree : f.natDegree ≤ D) (hf : IsRightHalfPlaneStable f) :
    IsRightHalfPlaneStable (shifted D ζ f) := by
  intro z hz hzero
  have hfz := hf z hz
  have hq := logarithmic_quotient_re_nonneg D f hdegree hf z hz
  have hid : (shifted D ζ f).eval z/f.eval z =
      (vectorField D f).eval z/f.eval z + ζ := by
    simp only [shifted, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C]
    field_simp
  rw [hzero, zero_div] at hid
  have hre := congrArg Complex.re hid
  simp only [Complex.zero_re, Complex.add_re] at hre
  linarith

/-- Positive degree gives strict positivity even for a constant input. -/
theorem logarithmic_quotient_re_pos (D : ℕ) (hD : 0 < D) (f : ℂ[X])
    (hdegree : f.natDegree ≤ D) (hf : IsRightHalfPlaneStable f)
    (z : ℂ) (hz : 0 < z.re) :
    0 < ((vectorField D f).eval z/f.eval z).re := by
  have hs := IsAlgClosed.splits f
  rw [logarithmic_quotient D f z (hf z hz)]
  by_cases hzero : f.natDegree = 0
  · have hr : f.roots = 0 := Multiset.card_eq_zero.mp (by
      rw [← hs.natDegree_eq_card_roots, hzero])
    simp only [hr, Multiset.map_zero, Multiset.sum_zero, hzero, Nat.cast_zero,
      sub_zero, zero_add, Complex.mul_re, Complex.natCast_re,
      Complex.natCast_im, zero_mul, sub_zero]
    exact mul_pos (by exact_mod_cast hD) hz
  · have hroots := hs.roots_ne_zero hzero
    have hsum : 0 < (f.roots.map (fun r => (1-r*z)/(z-r))).sum.re := by
      have hmap : (f.roots.map (fun r => (1-r*z)/(z-r))).sum.re =
          ((f.roots.map (fun r => (1-r*z)/(z-r))).map Complex.re).sum :=
        map_multiset_sum Complex.reAddGroupHom _
      rw [hmap, Multiset.map_map]
      simpa using Multiset.sum_lt_sum_of_nonempty hroots
        (fun r hr => root_fraction_pos f hf z hz r hr)
    have hd : (f.natDegree : ℝ) ≤ D := by exact_mod_cast hdegree
    have hrest : 0 ≤ (((D : ℂ)-(f.natDegree : ℂ))*z).re := by
      simp only [Complex.mul_re, Complex.sub_re, Complex.natCast_re,
        Complex.sub_im, Complex.natCast_im, sub_self, zero_mul, sub_zero]
      exact mul_nonneg (sub_nonneg.mpr hd) hz.le
    rw [Complex.add_re]
    exact add_pos_of_pos_of_nonneg hsum hrest

/-- Closed left-half-plane roots of the spectral factor are allowed. -/
theorem shifted_preserves_stability_of_nonneg (D : ℕ) (hD : 0 < D)
    (ζ : ℂ) (hζ : 0 ≤ ζ.re) (f : ℂ[X]) (hdegree : f.natDegree ≤ D)
    (hf : IsRightHalfPlaneStable f) : IsRightHalfPlaneStable (shifted D ζ f) := by
  intro z hz hzero
  have hfz := hf z hz
  have hq := logarithmic_quotient_re_pos D hD f hdegree hf z hz
  have hid : (shifted D ζ f).eval z/f.eval z =
      (vectorField D f).eval z/f.eval z + ζ := by
    simp only [shifted, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C]
    field_simp
  rw [hzero, zero_div] at hid
  have hre := congrArg Complex.re hid
  simp only [Complex.zero_re, Complex.add_re] at hre
  linarith

end Schett.FiniteDifferentialTransfer
