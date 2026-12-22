import Schett.MeixnerSpectral
import Schett.MeixnerMotherTuran

/-! Positive-real adjacent and parameter-shifted ratios for the actual
spectral recurrence. These give the pair inputs for finite push-forward. -/

namespace Schett.MeixnerPositiveRatios

open Polynomial RealRooted Schett.MeixnerSpectral Schett.MeixnerRecurrence

theorem inv_re_pos (z : ℂ) (hz : 0 < z.re) : 0 < z⁻¹.re := by
  have hn : z ≠ 0 := by intro h; simp [h] at hz
  rw [Complex.inv_re]
  exact div_pos hz (Complex.normSq_pos.mpr hn)

theorem adjacent_ratio_re_pos (q : ℝ) (hq : 0 ≤ q) (n : ℕ)
    (z : ℂ) (hz : 0 < z.re) :
    0 < ((R q (n+1)).eval z/(R q n).eval z).re := by
  induction n with
  | zero => simpa using hz
  | succ n ih =>
      have hn := spectral_stable q hq n z hz
      have hn1 := spectral_stable q hq (n+1) z hz
      have hid : (R q (n+2)).eval z/(R q (n+1)).eval z =
          z+(((n+1 : ℕ) : ℂ)*((n : ℂ)+(q : ℂ)))*
            ((R q (n+1)).eval z/(R q n).eval z)⁻¹ := by
        rw [R_add_two]
        simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X,
          Polynomial.eval_C, inv_div]
        field_simp
      change 0 < ((R q (n+2)).eval z/(R q (n+1)).eval z).re
      rw [hid]
      have hi := inv_re_pos _ ih
      have hcoef : 0 ≤ ((n+1 : ℕ) : ℝ)*((n : ℝ)+q) := by positivity
      have hc : (((n+1 : ℕ) : ℂ)*((n : ℂ)+(q : ℂ))) =
          ((((n+1 : ℕ) : ℝ)*((n : ℝ)+q) : ℝ) : ℂ) := by push_cast; rfl
      rw [hc, Complex.add_re, Complex.re_ofReal_mul]
      exact add_pos_of_pos_of_nonneg hz (mul_nonneg hcoef hi.le)

theorem contiguity_eval (q : ℝ) (n : ℕ) (z : ℂ) :
    ((q : ℂ)+(n : ℂ))*(R q n).eval z =
      (q : ℂ)*(R (q+2) n).eval z+(n : ℂ)*z*(R (q+2) (n-1)).eval z := by
  cases n with
  | zero => simp
  | succ k =>
      have h := congrArg (fun f : ℝ[X] => (complexify f).eval (Complex.I*z))
        (Schett.MeixnerMotherTuran.contiguity q (k+1))
      simp only [complexify, Polynomial.map_mul, Polynomial.map_add,
        Polynomial.map_C, Polynomial.map_X, Polynomial.eval_add,
        Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
        Complex.ofRealHom_eq_coe] at h
      push_cast at h
      have hscaled := congrArg (fun w : ℂ => (-Complex.I)^(k+1)*w) h
      rw [show k+1-1=k by omega, eval_rotation, eval_rotation, eval_rotation]
      push_cast
      have hphase : (-Complex.I)^(k+1)*Complex.I=(-Complex.I)^k := by
        rw [pow_succ, mul_assoc]
        simp
      calc
        ((q : ℂ)+((k : ℂ)+1))*((-Complex.I)^(k+1)*
            (complexify (P q (k+1))).eval (Complex.I*z)) =
            (-Complex.I)^(k+1)*(((q : ℂ)+((k : ℂ)+1))*
              (complexify (P q (k+1))).eval (Complex.I*z)) := by ring
        _ = (-Complex.I)^(k+1)*((q : ℂ)*(complexify (P (q+2) (k+1))).eval (Complex.I*z)+
            ((k : ℂ)+1)*(Complex.I*z)*(complexify (P (q+2) k)).eval (Complex.I*z)) := hscaled
        _ = _ := by
          have hm := congrArg (fun w : ℂ => ((k : ℂ)+1)*z*
            (complexify (P (q+2) k)).eval (Complex.I*z)*w) hphase
          linear_combination hm

theorem adjacent_scaled_ratio_re_pos (q : ℝ) (hq : 0 ≤ q) (k : ℕ)
    (z : ℂ) (hz : 0 < z.re) :
    0 < ((R q (k+1)).eval z/(((k+1 : ℕ) : ℂ)*(R q k).eval z)).re := by
  have hg := spectral_stable q hq k z hz
  have hn : ((k+1 : ℕ) : ℂ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero k
  have hid : (R q (k+1)).eval z/(((k+1 : ℕ) : ℂ)*(R q k).eval z) =
      ((R q (k+1)).eval z/(R q k).eval z)/((k+1 : ℕ) : ℂ) := by
    field_simp
  rw [hid, Complex.div_natCast_re]
  exact div_pos (adjacent_ratio_re_pos q hq k z hz) (by positivity)

theorem cross_scaled_ratio_re_pos (q : ℝ) (hq : 0 ≤ q) (k : ℕ)
    (z : ℂ) (hz : 0 < z.re) :
    0 < ((R q (k+1)).eval z/(((k+1 : ℕ) : ℂ)*(R (q+2) k).eval z)).re := by
  have hq2 : 0 ≤ q+2 := by linarith
  have hg := spectral_stable (q+2) hq2 k z hz
  have hn : ((k+1 : ℕ) : ℂ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero k
  have hden : 0 < q+((k+1 : ℕ) : ℝ) := by positivity
  have hdenC : ((q+((k+1 : ℕ) : ℝ) : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hden.ne'
  have hcont := contiguity_eval q (k+1) z
  simp only [Nat.add_sub_cancel] at hcont
  have hid : (R q (k+1)).eval z/(((k+1 : ℕ) : ℂ)*(R (q+2) k).eval z) =
      ((q : ℂ)*((R (q+2) (k+1)).eval z/(((k+1 : ℕ) : ℂ)*(R (q+2) k).eval z))+z)/
        ((q+((k+1 : ℕ) : ℝ) : ℝ) : ℂ) := by
    field_simp
    push_cast
    push_cast at hcont
    linear_combination hcont
  rw [hid, Complex.div_ofReal_re, Complex.add_re, Complex.re_ofReal_mul]
  apply div_pos _ hden
  exact add_pos_of_nonneg_of_pos
    (mul_nonneg hq (adjacent_scaled_ratio_re_pos (q+2) hq2 k z hz).le) hz

theorem add_const_mul_stable (A B : ℂ[X]) (hB : IsRightHalfPlaneStable B)
    (hratio : ∀ z : ℂ, 0 < z.re → 0 ≤ (A.eval z/B.eval z).re)
    (t : ℂ) (ht : 0 < t.re) : IsRightHalfPlaneStable (A+C t*B) := by
  intro z hz hzero
  have hBz := hB z hz
  have hq := hratio z hz
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C] at hzero
  have heq : A.eval z/B.eval z = -t := by
    apply (div_eq_iff hBz).mpr
    linear_combination hzero
  rw [heq, Complex.neg_re] at hq
  linarith

theorem same_weight_spectral_pencil (q : ℝ) (hq : 0 ≤ q) (k : ℕ)
    (t : ℂ) (ht : 0 ≤ t.re) :
    IsRightHalfPlaneStable (R q (k+1)+C (t*((k+1 : ℕ) : ℂ))*R q k) := by
  have hB : IsRightHalfPlaneStable (C ((k+1 : ℕ) : ℂ)*R q k) := by
    intro z hz
    simp only [Polynomial.eval_mul, Polynomial.eval_C]
    exact mul_ne_zero (by exact_mod_cast Nat.succ_ne_zero k) (spectral_stable q hq k z hz)
  intro z hz hzero
  have hBz := hB z hz
  simp only [Polynomial.eval_mul, Polynomial.eval_C] at hBz
  have hqz := adjacent_scaled_ratio_re_pos q hq k z hz
  have heq : (R q (k+1)).eval z/(((k+1 : ℕ) : ℂ)*(R q k).eval z) = -t := by
    apply (div_eq_iff hBz).mpr
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C] at hzero
    linear_combination hzero
  rw [heq, Complex.neg_re] at hqz
  linarith

theorem cross_weight_spectral_pencil (q : ℝ) (hq : 0 ≤ q) (k : ℕ)
    (t : ℂ) (ht : 0 ≤ t.re) :
    IsRightHalfPlaneStable (R q (k+1)+C (t*((k+1 : ℕ) : ℂ))*R (q+2) k) := by
  have hq2 : 0 ≤ q+2 := by linarith
  have hB : IsRightHalfPlaneStable (C ((k+1 : ℕ) : ℂ)*R (q+2) k) := by
    intro z hz
    simp only [Polynomial.eval_mul, Polynomial.eval_C]
    exact mul_ne_zero (by exact_mod_cast Nat.succ_ne_zero k) (spectral_stable (q+2) hq2 k z hz)
  intro z hz hzero
  have hBz := hB z hz
  simp only [Polynomial.eval_mul, Polynomial.eval_C] at hBz
  have hqz := cross_scaled_ratio_re_pos q hq k z hz
  have heq : (R q (k+1)).eval z/(((k+1 : ℕ) : ℂ)*(R (q+2) k).eval z) = -t := by
    apply (div_eq_iff hBz).mpr
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C] at hzero
    linear_combination hzero
  rw [heq, Complex.neg_re] at hqz
  linarith

end Schett.MeixnerPositiveRatios
