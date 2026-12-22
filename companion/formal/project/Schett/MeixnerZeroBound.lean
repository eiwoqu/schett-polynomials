import Schett.MeixnerRecurrence
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Lean.Elab.Tactic.Omega

/-!
Parity and a strict real-root enclosure for the actual frozen recurrence P.
The proof uses strict positive growth at x=2c as well as x>2c. No matrix,
generating-function correspondence or complex stability assertion is assumed.
-/
namespace Schett.MeixnerZeroBound

open Polynomial
open Schett.MeixnerRecurrence

/-- The recurrence has exactly the parity of its index, for every real q. -/
theorem parity (q : ℝ) (n : Nat) (x : ℝ) :
    (P q n).eval (-x)=(-1 : ℝ)^n*(P q n).eval x := by
  induction n using Nat.twoStepInduction with
  | zero => simp
  | one => simp
  | more n ih ih_succ =>
      simp only [P_add_two, Polynomial.eval_sub, Polynomial.eval_mul,
        Polynomial.eval_X, Polynomial.eval_C]
      rw [ih, ih_succ]
      have htwo : (-1 : ℝ)^(n+2)=(-1 : ℝ)^n := by rw [pow_add]; norm_num
      have hone : (-1 : ℝ)^(n+1)=-(-1 : ℝ)^n := by rw [pow_succ]; ring
      rw [htwo, hone]
      ring

/-- The squared comparison scale in the paper's uniform n-row enclosure. -/
def radicand (q : ℝ) (n : Nat) : ℝ := ((n : ℝ)-1)*(q+(n : ℝ))
noncomputable def scale (q : ℝ) (n : Nat) : ℝ := Real.sqrt (radicand q n)

theorem radicand_pos (q : ℝ) (n : Nat) (hq : 0≤q) (hn : 2≤n) :
    0<radicand q n := by
  have hnR : (2 : ℝ)≤(n : ℝ) := by exact_mod_cast hn
  dsimp [radicand]
  exact mul_pos (by linarith) (by linarith)

theorem scale_pos (q : ℝ) (n : Nat) (hq : 0≤q) (hn : 2≤n) : 0<scale q n := by
  exact Real.sqrt_pos.mpr (radicand_pos q n hq hn)

theorem scale_sq (q : ℝ) (n : Nat) (hq : 0≤q) (hn : 2≤n) :
    (scale q n)^2=radicand q n :=
  Real.sq_sqrt (le_of_lt (radicand_pos q n hq hn))

/-- Every subdiagonal coefficient used up to row n is bounded by c².
The k=0 case is also valid; positive k is not an extra needed premise. -/
theorem subdiagonal_le_scale_sq (q : ℝ) (n k : Nat) (hq : 0≤q) (hn : 2≤n)
    (hk : k<n) : (k : ℝ)*(q+(k : ℝ)+1)≤(scale q n)^2 := by
  have hkn : (k : ℝ)+1≤(n : ℝ) := by exact_mod_cast (Nat.succ_le_iff.mpr hk)
  have hnR : (2 : ℝ)≤(n : ℝ) := by exact_mod_cast hn
  have hkR : (0 : ℝ)≤(k : ℝ) := Nat.cast_nonneg k
  rw [scale_sq q n hq hn]
  unfold radicand
  apply mul_le_mul
  · linarith
  · linarith
  · linarith
  · linarith

/-- Strict adjacent-row growth on the entire closed right exterior, including
x=2c. Each induction step uses the actual recurrence, not a root assumption. -/
theorem positive_growth (q : ℝ) (n : Nat) (hq : 0≤q) (hn : 2≤n)
    (x : ℝ) (hx : 2*scale q n≤x) :
    ∀ j : Nat, j+1≤n → 0<(P (q+2) j).eval x ∧
      scale q n*(P (q+2) j).eval x<(P (q+2) (j+1)).eval x := by
  have hc := scale_pos q n hq hn
  intro j
  induction j with
  | zero =>
      intro hj
      simp only [Nat.zero_add, P_zero, P_one, Polynomial.eval_one, Polynomial.eval_X, mul_one]
      exact ⟨by norm_num, by linarith⟩
  | succ j ih =>
      intro hj
      obtain ⟨hA, hgrow⟩ := ih (by omega)
      have hB : 0<(P (q+2) (j+1)).eval x :=
        lt_trans (mul_pos hc hA) hgrow
      have hbeta : ((j+1 : Nat) : ℝ)*((j : ℝ)+(q+2))≤(scale q n)^2 := by
        have hbound := subdiagonal_le_scale_sq q n (j+1) hq hn (by omega)
        convert hbound using 1
        push_cast
        ring
      have hbetaA := mul_le_mul_of_nonneg_right hbeta (le_of_lt hA)
      have hstrict := mul_lt_mul_of_pos_left hgrow hc
      have hxB := mul_le_mul_of_nonneg_right hx (le_of_lt hB)
      have hrec : (P (q+2) (j+2)).eval x=
          x*(P (q+2) (j+1)).eval x-
          (((j+1 : Nat) : ℝ)*((j : ℝ)+(q+2)))*(P (q+2) j).eval x := by
        rw [P_add_two]
        simp only [Polynomial.eval_sub, Polynomial.eval_mul,
          Polynomial.eval_X, Polynomial.eval_C]
      refine ⟨hB, ?_⟩
      change scale q n*(P (q+2) (j+1)).eval x<(P (q+2) (j+2)).eval x
      rw [hrec]
      nlinarith only [hbetaA, hstrict, hxB]

/-- Every row of index ≤n is strictly positive on x≥2c, including row zero. -/
theorem positive_on_right_exterior (q : ℝ) (n : Nat) (hq : 0≤q) (hn : 2≤n)
    (x : ℝ) (hx : 2*scale q n≤x) (j : Nat) (hj : j≤n) :
    0<(P (q+2) j).eval x := by
  cases j with
  | zero => simp
  | succ j =>
      obtain ⟨hA, hgrow⟩ := positive_growth q n hq hn x hx j (by omega)
      exact lt_trans (mul_pos (scale_pos q n hq hn) hA) hgrow

/-- Uniform strict enclosure of every actual real root of rows j≤n.
No exceptional spectral endpoint or j=0 case is omitted. -/
theorem root_abs_lt (q : ℝ) (n : Nat) (hq : 0≤q) (hn : 2≤n)
    (j : Nat) (hj : j≤n) (x : ℝ) (hr : (P (q+2) j).IsRoot x) :
    |x|<2*Real.sqrt (((n : ℝ)-1)*(q+(n : ℝ))) := by
  change |x|<2*scale q n
  rw [Polynomial.IsRoot.def] at hr
  by_contra hlt
  have habs : 2*scale q n≤|x| := le_of_not_gt hlt
  rcases le_total 0 x with hnonneg | hnonpos
  · have hx : 2*scale q n≤x := by simpa only [abs_of_nonneg hnonneg] using habs
    have hp := positive_on_right_exterior q n hq hn x hx j hj
    rw [hr] at hp
    exact (lt_irrefl 0) hp
  · have hx : 2*scale q n≤-x := by simpa only [abs_of_nonpos hnonpos] using habs
    have hp := positive_on_right_exterior q n hq hn (-x) hx j hj
    have hpar := parity (q+2) j x
    rw [hr, mul_zero] at hpar
    rw [hpar] at hp
    exact (lt_irrefl 0) hp

end Schett.MeixnerZeroBound
