import Schett.EulerSourceOrder
import Schett.KernelRealPencils
import Schett.KernelCommonZeros
import Schett.KernelBarrier

/-! The actual source-order implication is discharged from the finite kernels.
Only the explicitly named angular S and Q inequalities remain in the final
barrier interface. -/

namespace Schett.KernelSourceOrder

open Polynomial Schett.KernelEuler Schett.KernelBarrier
open Schett.KernelRealPencils Schett.EulerSourceOrder Schett.KernelCommonZeros

theorem source_order_at_null (p D n : ℕ) (hp : 1≤p) (hD : 1≤D)
    (hn : 1≤n) (hdegree : D+1≤2*p) (x : ℝ) (hx : 0<x)
    (hS : 0 ≤ sourceS p D n x) (hnull : delta p D n x=0) :
    0<(b p D n).eval x*(c p D n).eval x := by
  have hM : 0<((2*p:ℕ):ℝ) := by exact_mod_cast (show 0<2*p by omega)
  have hc : (c (R:=ℝ) p D n).eval x≠0 := by
    apply c_ne_zero_at_null (2*p:ℕ) (D+1:ℕ) (excess p D)
      (n+excess p D:ℕ) x ((a p D n).eval x) ((b p D n).eval x)
      ((c p D n).eval x) ((a p D n).derivative.eval x)
    · exact hM
    · positivity
    · positivity
    · positivity
    · simpa only [excess, Nat.cast_add, Nat.cast_one] using
        rotated_kernel_euler_natural_parameters (R:=ℝ) p D n hdegree x
    · exact hS
    · exact hnull
    · exact kernel_not_all_zero p D n hp hD x hx
  have hab : (a (R:=ℝ) p D n).eval x*(b p D n).eval x<0 := by
    have hcsq := sq_pos_of_ne_zero hc
    dsimp [delta] at hnull
    linarith
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n≠0)
  have hWs := actual_wronskians_nonneg p D k hD (by omega) x
  apply bc_pos_of_euler (a p D (k+1)) (b p D (k+1)) (c p D (k+1))
    ((2*p:ℕ):ℝ) (((2*p:ℕ):ℝ)+(k+1:ℕ)-(D:ℝ)) x hM
  · have hr : (D:ℝ)≤((2*p:ℕ):ℝ) := by exact_mod_cast (show D≤2*p by omega)
    have hn' : (0:ℝ)≤((k+1:ℕ):ℝ) := Nat.cast_nonneg _
    linarith
  · exact hx
  · exact a_splits p D (k+1) hD (by omega)
  · exact rotated_kernel_euler (R:=ℝ) p D (k+1)
  · exact hWs.1
  · exact hWs.2
  · exact hab
  · exact hc

theorem positive_delta_of_S_Q (p D n : ℕ)
    (hp : 1≤p) (hD : 1≤D) (hn : 2≤n)
    (hdegree : D+1≤2*p) (hrange : D+1≤n+p)
    (hS : ∀x>0, 0 ≤ sourceS p D n x)
    (hQ : ∀x>0, 0 ≤ sourceQ p D n x) :
    ∀x>0, 0<delta p D n x := by
  apply positive_delta_of_S_Q_and_source_order p D n hp hD hn hdegree hrange hS hQ
  intro x hx hnul
  exact source_order_at_null p D n hp hD (by omega) hdegree x hx (hS x hx) hnul

end Schett.KernelSourceOrder
