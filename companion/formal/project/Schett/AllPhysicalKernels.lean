import Schett.ElementaryKernel
import Schett.FiniteKernelReduction
import Schett.AngularBarrierInequalities
import Schett.PhysicalParameters

/-! Joint stability of every finite kernel required by the original physical
parameters. The low/high cover has no remaining analytic premises. -/

namespace Schett.AllPhysicalKernels

open Schett.KernelEuler Schett.ElementaryKernel Schett.FiniteMotherTransfer
open Schett.FiniteKernelReduction Schett.AngularBarrierInequalities

theorem finite_threeState_stable_overlap (p D n : ℕ)
    (hp : 1≤p) (hD : 1≤D) (hdegree : D+1≤2*p) (hoverlap : 2*D≤3*p+1) :
    ∀z t u:ℂ, 0<z.re → 0<t.re → 0<u.re →
      t*(A p D n).eval z+(Ckernel p D n).eval z+
        u*((B p D n).eval z+t*(Ckernel p D n).eval z)≠0 := by
  by_cases hn0 : n=0
  · subst n
    exact finite_threeState_zero p D
  by_cases hn1 : n=1
  · subst n
    exact finite_threeState_one p D hD
  have hn : 2≤n := by omega
  by_cases hlow : n+D≤2*p+1
  · exact finite_threeState_stable_low p D n hD (by omega) hn hlow
  · apply finite_threeState_stable_of_delta_pos p D n hp hD (by omega) hn0
    exact actual_high_index_turan_pos p D n hp hD hn hdegree (by omega)

theorem physical_finite_threeState_stable (p m n : ℕ) (hstrong : 2*(m+1)≤p) :
    let D := p+m-1
    ∀z t u:ℂ, 0<z.re → 0<t.re → 0<u.re →
      t*(A p D n).eval z+(Ckernel p D n).eval z+
        u*((B p D n).eval z+t*(Ckernel p D n).eval z)≠0 := by
  dsimp
  apply finite_threeState_stable_overlap p (p+m-1) n <;> omega

theorem original_finite_threeState_stable (a b i n : ℕ) (ha : 0<a)
    (hdeg : 0<(Schett.Q a b i).natDegree) :
    let p := PhysicalParameters.weight a b i
    let m := PhysicalParameters.markerDegree a b i
    let D := p+m-1
    ∀z t u:ℂ, 0<z.re → 0<t.re → 0<u.re →
      t*(A p D n).eval z+(Ckernel p D n).eval z+
        u*((B p D n).eval z+t*(Ckernel p D n).eval z)≠0 := by
  exact physical_finite_threeState_stable _ _ n
    (PhysicalParameters.original_source_cover a b i n ha hdeg).1

end Schett.AllPhysicalKernels
