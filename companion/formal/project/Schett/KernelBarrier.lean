import Schett.KernelODE
import Schett.BarrierAnalytic
import Schett.KernelInitialPositive

/-!
Apply the checked analytic barrier to the actual finite coefficient kernels.
All three ODEs are discharged from KernelODE. The remaining source-side
inequalities, order condition and initial positivity remain explicit premises.
-/

namespace Schett.KernelBarrier

open KernelEuler BarrierAlgebra

def excess (p D : ℕ) : ℕ := 2*p-(D+1)

noncomputable def delta (p D n : ℕ) (x : ℝ) : ℝ :=
  (a p D n).eval x*(b p D n).eval x+((c p D n).eval x)^2

noncomputable def sourceS (p D n : ℕ) (x : ℝ) : ℝ :=
  S (2*p : ℕ) (D+1 : ℕ) (excess p D) (n+excess p D : ℕ) x
    ((a p D n).eval x) ((b p D n).eval x) ((c p D n).eval x)
    ((a p D n).derivative.eval x)

noncomputable def sourceQ (p D n : ℕ) (x : ℝ) : ℝ :=
  BarrierAlgebra.Q (2*p : ℕ) (D+1 : ℕ) (excess p D) (n+excess p D : ℕ) x
    ((a p D n).eval x) ((b p D n).eval x) ((c p D n).eval x)
    ((a p D n).derivative.eval x)

/-- The actual high-index kernel's Turan positivity follows from the four
remaining source properties. No differential identity is assumed here. -/
theorem positive_delta_of_source_properties (p D n : ℕ)
    (hp : 1 ≤ p) (hn : 2 ≤ n) (hdegree : D+1 ≤ 2*p) (hrange : D+1 ≤ n+p)
    (hS : ∀ x > 0, 0 ≤ sourceS p D n x)
    (hQ : ∀ x > 0, 0 ≤ sourceQ p D n x)
    (hsource : ∀ x > 0, delta p D n x = 0 →
      0 < (b p D n).eval x*(c p D n).eval x)
    (hinit : ∃ ε > 0, ∀ x, 0 < x → x < ε → 0 < delta p D n x) :
    ∀ x > 0, 0 < delta p D n x := by
  have heq : D+1+excess p D = 2*p := by unfold excess; omega
  have hbound : 2*p ≤ 2*(n+excess p D) := by unfold excess; omega
  apply positive_turan_of_source_hypotheses (a p D n) (b p D n) (c p D n)
    (2*p : ℕ) (D+1 : ℕ) (excess p D) (n+excess p D : ℕ) n
  · exact_mod_cast (show 0 < 2*p by omega)
  · positivity
  · positivity
  · exact_mod_cast (show 2 ≤ n+excess p D by omega)
  · positivity
  · exact_mod_cast hbound
  · exact_mod_cast heq.symm
  · simp only [Nat.cast_add]
  · intro x _
    simpa only [excess, Nat.cast_add, Nat.cast_one] using
      (KernelODE.rotated_kernel_odes_natural_parameters (R := ℝ) p D n hdegree x).1
  · intro x _
    simpa only [excess, Nat.cast_add, Nat.cast_one, add_sub_cancel_right] using
      (KernelODE.rotated_kernel_odes_natural_parameters (R := ℝ) p D n hdegree x).2.1
  · intro x _
    simpa only [excess, Nat.cast_add, Nat.cast_one, add_sub_cancel_right] using
      (KernelODE.rotated_kernel_odes_natural_parameters (R := ℝ) p D n hdegree x).2.2
  · exact hS
  · exact hQ
  · exact hsource
  · exact hinit

/-- Initial positivity is also discharged for the actual positive-degree kernel.
Only the two LP inequalities and the root-order implication remain as premises. -/
theorem positive_delta_of_S_Q_and_source_order (p D n : ℕ)
    (hp : 1 ≤ p) (hD : 1 ≤ D) (hn : 2 ≤ n)
    (hdegree : D+1 ≤ 2*p) (hrange : D+1 ≤ n+p)
    (hS : ∀ x > 0, 0 ≤ sourceS p D n x)
    (hQ : ∀ x > 0, 0 ≤ sourceQ p D n x)
    (hsource : ∀ x > 0, delta p D n x = 0 →
      0 < (b p D n).eval x*(c p D n).eval x) :
    ∀ x > 0, 0 < delta p D n x := by
  apply positive_delta_of_source_properties p D n hp hn hdegree hrange hS hQ hsource
  exact KernelInitialPositive.kernel_initial_positive p D n hp hD

end Schett.KernelBarrier
