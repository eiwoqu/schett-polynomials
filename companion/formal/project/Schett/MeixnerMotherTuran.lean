import Schett.MeixnerZeroBound
import Mathlib.Tactic.FieldSimp

/-!
Actual parameter contiguity and the real-axis Turan inequality for the mother
recurrence. The scaling c=n*P(q+2,n-1) is part of the proved interface.
No generating-function or complex-stability correspondence is asserted here.
-/
namespace Schett.MeixnerMotherTuran

open Polynomial
open Schett.MeixnerRecurrence Schett.MeixnerZeroBound

/-- Exact evaluated recurrence, used for parameter-contiguity algebra. -/
theorem recurrence_eval (q : ℝ) (n : Nat) (x : ℝ) :
    (P q (n+2)).eval x=x*(P q (n+1)).eval x-
      (((n+1 : Nat) : ℝ)*((n : ℝ)+q))*(P q n).eval x := by
  rw [P_add_two]
  simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]

/-- The exact two-step parameter shift, proved from the defining recurrence. -/
theorem parameter_shift_two_eval (q : ℝ) (n : Nat) (x : ℝ) :
    (P q (n+2)).eval x=(P (q+2) (n+2)).eval x+
      (((n+2 : Nat) : ℝ)*((n+1 : Nat) : ℝ))*(P (q+2) n).eval x := by
  induction n using Nat.twoStepInduction with
  | zero =>
      simp only [recurrence_eval, P_zero, P_one, Polynomial.eval_one, Polynomial.eval_X,
        Nat.cast_one, Nat.cast_zero, zero_add, mul_one]
      ring
  | one =>
      simp only [recurrence_eval, P_zero, P_one, Polynomial.eval_one, Polynomial.eval_X,
        Nat.cast_add, Nat.cast_one, Nat.cast_zero, zero_add, mul_one]
      ring
  | more n ih ih_succ =>
      rw [recurrence_eval q (n+2) x, ih_succ, ih]
      simp only [recurrence_eval (q+2) (n+2) x, recurrence_eval (q+2) n x]
      push_cast
      ring

/-- Polynomial form of the exact parameter shift. -/
theorem parameter_shift_two (q : ℝ) (n : Nat) :
    P q (n+2)=P (q+2) (n+2)+
      Polynomial.C (((n+2 : Nat) : ℝ)*((n+1 : Nat) : ℝ))*P (q+2) n := by
  apply Polynomial.funext
  intro x
  simpa only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C] using
    parameter_shift_two_eval q n x

/-- Exact contiguity, valid even at n=0 since its shifted term has coefficient
zero. Every subtraction here is therefore accounted for. -/
theorem contiguity_eval (q : ℝ) (n : Nat) (x : ℝ) :
    (q+(n : ℝ))*(P q n).eval x=q*(P (q+2) n).eval x+
      (n : ℝ)*x*(P (q+2) (n-1)).eval x := by
  cases n using Nat.twoStepInduction with
  | zero => simp
  | one => simp; ring
  | more n =>
      have hidx : n+2-1=n+1 := by omega
      rw [hidx, parameter_shift_two_eval]
      simp only [recurrence_eval (q+2) n x]
      push_cast
      ring

/-- Actual polynomial contiguity, with no positivity or denominator premise. -/
theorem contiguity (q : ℝ) (n : Nat) :
    Polynomial.C (q+(n : ℝ))*P q n=
      Polynomial.C q*P (q+2) n+Polynomial.C (n : ℝ)*X*P (q+2) (n-1) := by
  apply Polynomial.funext
  intro x
  simpa only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_X] using contiguity_eval q n x

noncomputable def valueA (q : ℝ) (n : Nat) (x : ℝ) : ℝ := (P q n).eval x
noncomputable def valueB (q : ℝ) (n : Nat) (x : ℝ) : ℝ := (P (q+2) n).eval x
noncomputable def valueC (q : ℝ) (n : Nat) (x : ℝ) : ℝ :=
  (n : ℝ)*(P (q+2) (n-1)).eval x

def quadratic (q N x b c : ℝ) : ℝ := q*b^2+x*b*c+(q+N)*c^2
noncomputable def turanForm (q : ℝ) (n : Nat) (x : ℝ) : ℝ :=
  quadratic q (n : ℝ) x (valueB q n x) (valueC q n x)
noncomputable def turanDelta (q : ℝ) (n : Nat) (x : ℝ) : ℝ :=
  valueA q n x*valueB q n x+(valueC q n x)^2
noncomputable def motherRadius (q : ℝ) (n : Nat) : ℝ :=
  2*Real.sqrt (q*(q+(n : ℝ)))

/-- Exact quadratic identity underlying strict positivity in the interior. -/
theorem quadratic_identity (q N x b c : ℝ) :
    4*q*quadratic q N x b c=(2*q*b+x*c)^2+(4*q*(q+N)-x^2)*c^2 := by
  unfold quadratic
  ring

/-- Interior positivity with only ordinary scalar assumptions. -/
theorem quadratic_pos (q N x b c : ℝ) (hq : 0<q)
    (hdet : 0<4*q*(q+N)-x^2) (hnonzero : ¬(b=0 ∧ c=0)) :
    0<quadratic q N x b c := by
  by_cases hc : c=0
  · have hb : b≠0 := fun hb => hnonzero ⟨hb, hc⟩
    have hp := mul_pos hq (sq_pos_of_ne_zero hb)
    simpa only [quadratic, hc, mul_zero, zero_pow (by decide : 2≠0), add_zero] using hp
  · have hp := mul_pos hdet (sq_pos_of_ne_zero hc)
    have hid := quadratic_identity q N x b c
    have hs := sq_nonneg (2*q*b+x*c)
    nlinarith only [hp, hid, hs, hq]

/-- Actual adjacent recurrence rows cannot vanish together after the precise
normalization c=n P_(n-1). -/
theorem values_not_both_zero (q : ℝ) (n : Nat) (hq : 0≤q) (hn : 1≤n) (x : ℝ) :
    ¬(valueB q n x=0 ∧ valueC q n x=0) := by
  rintro ⟨hb, hc⟩
  have hnR : (0 : ℝ)<(n : ℝ) := by exact_mod_cast (show 0<n by omega)
  have hprev : (P (q+2) (n-1)).eval x=0 := by
    exact (mul_eq_zero.mp hc).resolve_left (ne_of_gt hnR)
  have hroot : (P (q+2) (n-1)).IsRoot x := hprev
  have hno := no_common_root_of_pos (q+2) (by linarith) (n-1) x hroot
  have hidx : n-1+1=n := by omega
  rw [hidx] at hno
  exact hno hb

/-- The mother radius is positive throughout the nontrivial theorem range. -/
theorem motherRadius_pos (q : ℝ) (n : Nat) (hn : 2≤n)
    (hq : (n : ℝ)-1≤q) : 0<motherRadius q n := by
  have hnR : (2 : ℝ)≤(n : ℝ) := by exact_mod_cast hn
  have hqpos : 0<q := by linarith
  have hprod : 0<q*(q+(n : ℝ)) := mul_pos hqpos (by linarith)
  exact mul_pos (by norm_num) (Real.sqrt_pos.mpr hprod)

/-- The previously proved uniform zero/growth scale lies inside the mother
quadratic radius exactly at q>=n-1. -/
theorem comparison_scale_le (q : ℝ) (n : Nat) (hn : 2≤n)
    (hq : (n : ℝ)-1≤q) : 2*scale q n≤motherRadius q n := by
  have hnR : (2 : ℝ)≤(n : ℝ) := by exact_mod_cast hn
  have hsum : 0≤q+(n : ℝ) := by linarith
  have hp := mul_le_mul_of_nonneg_right hq hsum
  have hs := Real.sqrt_le_sqrt hp
  exact mul_le_mul_of_nonneg_left hs (by norm_num)

/-- Consequently every actual row j<=n has all its real zeros strictly
inside the mother radius, including the q=n-1 endpoint. -/
theorem root_inside_motherRadius (q : ℝ) (n : Nat) (hn : 2≤n)
    (hq : (n : ℝ)-1≤q) (j : Nat) (hj : j≤n) (x : ℝ)
    (hr : (P (q+2) j).IsRoot x) : |x|<motherRadius q n := by
  have hnR : (2 : ℝ)≤(n : ℝ) := by exact_mod_cast hn
  have hb := root_abs_lt q n (by linarith) hn j hj x hr
  exact lt_of_lt_of_le hb (comparison_scale_le q n hn hq)

/-- Right exterior positivity follows from the actual recurrence growth. -/
theorem right_exterior_turanForm_pos (q : ℝ) (n : Nat) (hn : 2≤n)
    (hq : (n : ℝ)-1≤q) (x : ℝ) (hx : motherRadius q n≤x) :
    0<turanForm q n x := by
  have hnR : (2 : ℝ)≤(n : ℝ) := by exact_mod_cast hn
  have hqpos : 0<q := by linarith
  have hxold := le_trans (comparison_scale_le q n hn hq) hx
  have hb : 0<valueB q n x :=
    positive_on_right_exterior q n (le_of_lt hqpos) hn x hxold n le_rfl
  have hprev := positive_on_right_exterior q n (le_of_lt hqpos) hn x hxold (n-1) (by omega)
  have hc : 0<valueC q n x := mul_pos (by linarith) hprev
  have hxpos := lt_of_lt_of_le (motherRadius_pos q n hn hq) hx
  have h1 := mul_pos hqpos (sq_pos_of_pos hb)
  have h2 := mul_pos (mul_pos hxpos hb) hc
  have h3 := mul_nonneg (show 0≤q+(n : ℝ) by linarith) (sq_nonneg (valueC q n x))
  unfold turanForm quadratic
  linarith only [h1, h2, h3]

/-- The square of each real parity multiplier is one. -/
theorem sign_square (k : Nat) : ((-1 : ℝ)^k)^2=1 := by
  have hm : (-1 : ℝ)^k*(-1 : ℝ)^k=1 := by
    rw [← pow_add, ← two_mul, pow_mul]
    simp
  simpa only [pow_two] using hm

theorem valueB_neg (q : ℝ) (n : Nat) (x : ℝ) :
    valueB q n (-x)=(-1 : ℝ)^n*valueB q n x := parity (q+2) n x

theorem valueC_neg (q : ℝ) (n : Nat) (x : ℝ) :
    valueC q n (-x)=(-1 : ℝ)^(n-1)*valueC q n x := by
  unfold valueC
  rw [parity]
  ring

/-- The actual quadratic form is even; the n-1 phase is justified by n>=1. -/
theorem turanForm_even (q : ℝ) (n : Nat) (hn : 1≤n) (x : ℝ) :
    turanForm q n (-x)=turanForm q n x := by
  have hidx : n-1+1=n := by omega
  have hsign : (-1 : ℝ)^n=-(-1 : ℝ)^(n-1) := by
    calc
      (-1 : ℝ)^n=(-1 : ℝ)^((n-1)+1) := by rw [hidx]
      _=-(-1 : ℝ)^(n-1) := by rw [pow_succ]; ring
  let s : ℝ := (-1 : ℝ)^(n-1)
  have hs : s^2=1 := sign_square (n-1)
  unfold turanForm
  rw [valueB_neg, valueC_neg, hsign]
  change quadratic q (n : ℝ) (-x) (-s*valueB q n x) (s*valueC q n x)=
    quadratic q (n : ℝ) x (valueB q n x) (valueC q n x)
  unfold quadratic
  calc
    _=s^2*(q*(valueB q n x)^2+x*valueB q n x*valueC q n x+
        (q+(n : ℝ))*(valueC q n x)^2) := by ring
    _=_ := by rw [hs]; ring

/-- A strict absolute-value bound gives the strict quadratic determinant. -/
theorem determinant_pos_of_abs_lt (q N x : ℝ) (hprod : 0≤q*(q+N))
    (hx : |x|<2*Real.sqrt (q*(q+N))) : 0<4*q*(q+N)-x^2 := by
  have hsq := Real.sq_sqrt hprod
  obtain ⟨hleft, hright⟩ := abs_lt.mp hx
  have hp : 0<(2*Real.sqrt (q*(q+N))-x)*(2*Real.sqrt (q*(q+N))+x) :=
    mul_pos (by linarith) (by linarith)
  nlinarith only [hsq, hp]

/-- The actual mother quadratic is strictly positive on the entire real axis,
including the threshold q=n-1 and both semidefinite endpoints. -/
theorem turanForm_pos (q : ℝ) (n : Nat) (hn : 2≤n)
    (hq : (n : ℝ)-1≤q) (x : ℝ) : 0<turanForm q n x := by
  have hnR : (2 : ℝ)≤(n : ℝ) := by exact_mod_cast hn
  have hqpos : 0<q := by linarith
  have hprod : 0≤q*(q+(n : ℝ)) := mul_nonneg (le_of_lt hqpos) (by linarith)
  by_cases hinside : |x|<motherRadius q n
  · have hdet := determinant_pos_of_abs_lt q (n : ℝ) x hprod hinside
    exact quadratic_pos q (n : ℝ) x (valueB q n x) (valueC q n x) hqpos hdet
      (values_not_both_zero q n (le_of_lt hqpos) (by omega) x)
  · have habs : motherRadius q n≤|x| := le_of_not_gt hinside
    rcases le_total 0 x with hnonneg | hnonpos
    · have hx : motherRadius q n≤x := by simpa only [abs_of_nonneg hnonneg] using habs
      exact right_exterior_turanForm_pos q n hn hq x hx
    · have hx : motherRadius q n≤-x := by simpa only [abs_of_nonpos hnonpos] using habs
      have hp := right_exterior_turanForm_pos q n hn hq (-x) hx
      rw [turanForm_even q n (by omega) x] at hp
      exact hp

/-- Exact normalized contiguity with c=n P_(n-1), not an unscaled adjacent row. -/
theorem normalized_contiguity (q : ℝ) (n : Nat) (x : ℝ) :
    (q+(n : ℝ))*valueA q n x=q*valueB q n x+x*valueC q n x := by
  simpa only [valueA, valueB, valueC, mul_assoc, mul_comm, mul_left_comm] using
    contiguity_eval q n x

/-- Exact normalization identity: (q+n)(ab+c²)=T. -/
theorem normalized_turan_identity (q : ℝ) (n : Nat) (x : ℝ) :
    (q+(n : ℝ))*turanDelta q n x=turanForm q n x := by
  unfold turanDelta turanForm quadratic
  calc
    _=((q+(n : ℝ))*valueA q n x)*valueB q n x+
        (q+(n : ℝ))*(valueC q n x)^2 := by ring
    _=(q*valueB q n x+x*valueC q n x)*valueB q n x+
        (q+(n : ℝ))*(valueC q n x)^2 := by rw [normalized_contiguity]
    _=_ := by ring

/-- The quotient form has exactly the paper's normalization. -/
theorem normalized_turan_quotient (q : ℝ) (n : Nat) (x : ℝ)
    (hden : q+(n : ℝ)≠0) :
    turanDelta q n x=turanForm q n x/(q+(n : ℝ)) := by
  apply (eq_div_iff hden).mpr
  simpa only [mul_comm] using normalized_turan_identity q n x

/-- Actual monic-recurrence Turan positivity, with no contiguity, growth,
non-common-root, or initial-positivity premise supplied by the caller. -/
theorem actual_turan_pos (q : ℝ) (n : Nat) (hn : 2≤n)
    (hq : (n : ℝ)-1≤q) (x : ℝ) :
    0<(P q n).eval x*(P (q+2) n).eval x+
      ((n : ℝ)*(P (q+2) (n-1)).eval x)^2 := by
  have hnR : (2 : ℝ)≤(n : ℝ) := by exact_mod_cast hn
  have hden : 0<q+(n : ℝ) := by linarith
  change 0<turanDelta q n x
  rw [normalized_turan_quotient q n x (ne_of_gt hden)]
  exact div_pos (turanForm_pos q n hn hq x) hden

end Schett.MeixnerMotherTuran
