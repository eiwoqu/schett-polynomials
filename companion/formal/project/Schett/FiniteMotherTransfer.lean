import Schett.ActualMotherKernel
import Schett.KernelPairs

/-! Push the actual jointly stable Meixner mother kernel through the proved
finite differential functional calculus, retaining both free parameters. -/

namespace Schett.FiniteMotherTransfer

open Polynomial RealRooted Schett.MeixnerSpectral Schett.ActualMotherKernel
open Schett.KernelEuler Schett.KernelPairs Schett.FiniteKernelTransfer
open Schett.FiniteSymbolTransfer

noncomputable def mother (q : ℝ) (n : ℕ) (t u : ℂ) : ℂ[X] :=
  C t*R q n+C (n:ℂ)*R (q+2) (n-1)+
    C u*(R (q+2) n+C t*(C (n:ℂ)*R (q+2) (n-1)))

noncomputable def finiteKernel (p D n : ℕ) (t u : ℂ) : ℂ[X] :=
  C t*A p D n+Ckernel p D n+C u*(B p D n+C t*Ckernel p D n)

theorem pushForward_mother (p D n : ℕ) (hn : 1≤n) (t u : ℂ) :
    pushForward D (mother (2*(p:ℝ)-(D:ℝ)) n t u)=
      C (n.factorial:ℂ)*finiteKernel p D n t u := by
  have hq : 2*(p:ℝ)-(D:ℝ)+2=2*((p+1:ℕ):ℝ)-(D:ℝ) := by push_cast; ring
  have hCn : Ckernel (R:=ℂ) p D n=A (p+1) D (n-1) := by
    simpa only [Nat.sub_add_cancel hn] using Ckernel_succ p D (n-1)
  have hfac : (n.factorial:ℂ)=(n:ℂ)*((n-1).factorial:ℂ) := by
    have h := Nat.factorial_succ (n-1)
    rw [Nat.sub_add_cancel hn] at h
    exact_mod_cast h
  unfold mother finiteKernel
  rw [hq]
  simp only [pushForward_add,pushForward_C_mul,pushForward_R_eq_factorial_kernel]
  rw [hCn,B_eq_A,hfac]
  simp only [map_mul]
  ring

theorem finite_threeState_stable_low (p D n : ℕ) (hD : 0<D)
    (hdegree : D≤2*p) (hn : 2≤n) (hrange : n+D≤2*p+1) :
    ∀z t u:ℂ, 0<z.re → 0<t.re → 0<u.re →
      t*(A p D n).eval z+(Ckernel p D n).eval z+
        u*((B p D n).eval z+t*(Ckernel p D n).eval z)≠0 := by
  intro z t u hz ht hu
  have hq : (n:ℝ)-1≤2*(p:ℝ)-(D:ℝ) := by
    have hr : (n:ℝ)+(D:ℝ)≤2*(p:ℝ)+1 := by exact_mod_cast hrange
    linarith
  have hm : IsRightHalfPlaneStable (mother (2*(p:ℝ)-(D:ℝ)) n t u) := by
    intro w hw
    simpa only [mother,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_C] using
      mother_threeState_stable (2*(p:ℝ)-(D:ℝ)) n hn hq w t u hw ht hu
  have hs := (pushForward_preserves_stability D hD _ hm).1 z hz
  rw [pushForward_mother p D n (by omega)] at hs
  simp only [Polynomial.eval_mul,Polynomial.eval_C] at hs
  have hf := right_ne_zero_of_mul hs
  simpa only [finiteKernel,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_C] using hf

end Schett.FiniteMotherTransfer
