import Schett.MeixnerRecurrence
import RealRooted.HermiteBiehler.Basic

/-! The positive-sign Meixner spectral recurrence and its exact quarter-turn
relation to the real-rooted Favard recurrence. -/

namespace Schett.MeixnerSpectral

open Polynomial RealRooted Schett.MeixnerRecurrence

noncomputable def R (q : ℝ) : ℕ → ℂ[X]
  | 0 => 1
  | 1 => X
  | n+2 => X*R q (n+1)+C (((n+1 : ℕ) : ℂ)*((n : ℂ)+(q : ℂ)))*R q n

@[simp] theorem R_zero (q : ℝ) : R q 0=1 := rfl
@[simp] theorem R_one (q : ℝ) : R q 1=X := rfl

theorem R_add_two (q : ℝ) (n : ℕ) :
    R q (n+2)=X*R q (n+1)+C (((n+1 : ℕ) : ℂ)*((n : ℂ)+(q : ℂ)))*R q n := rfl

theorem eval_rotation (q : ℝ) (n : ℕ) (z : ℂ) :
    (R q n).eval z = (-Complex.I)^n*(complexify (P q n)).eval (Complex.I*z) := by
  induction n using Nat.twoStepInduction with
  | zero => simp
  | one => simp; ring_nf; simp
  | more n ih ih_succ =>
      rw [R_add_two, P_add_two]
      simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X,
        Polynomial.eval_C, ih, ih_succ, complexify, Polynomial.map_sub,
        Polynomial.map_mul, Polynomial.map_X, Polynomial.map_C,
        Polynomial.eval_sub]
      push_cast
      rw [show n+2=n+1+1 by omega, pow_succ, pow_succ]
      ring_nf
      simp [Complex.I_sq]
      ring

/-- The imaginary-axis zero location is derived from real splitting of P. -/
theorem spectral_stable (q : ℝ) (hq : 0 ≤ q) (n : ℕ) :
    IsRightHalfPlaneStable (R q n) := by
  intro z hz
  rw [eval_rotation]
  apply mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr Complex.I_ne_zero))
  apply eval_complexify_ne_zero_of_splits_of_im_pos (splits_of_nonneg q hq n) (ne_zero q n)
  simpa using hz

end Schett.MeixnerSpectral
