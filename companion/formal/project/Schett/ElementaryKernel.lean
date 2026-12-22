import Schett.FiniteMotherTransfer

/-! The zero and one extraction indices of the actual three-state kernel. -/

namespace Schett.ElementaryKernel

open Polynomial RealRooted Schett.KernelEuler Schett.KernelPairs
open Schett.KernelIndexRecurrence Schett.MeixnerPositiveRatios

theorem linear_threeState_ne_zero (D : ℝ) (hD : 0<D)
    (w t u : ℂ) (hw : 0<w.re) (ht : 0<t.re) (hu : 0<u.re) :
    (D:ℂ)*(t+u)+w*(1+t*u)≠0 := by
  have hw0 : w≠0 := by intro hz; simp [hz] at hw
  have htu : t+u≠0 := by intro hz; have := congrArg Complex.re hz; simp at this; linarith
  have hV : 0<((1+t*u)/(t+u)).re := by
    simpa only [mul_comm] using
      Schett.FiniteDifferentialTransfer.positive_real_fraction t u ht (le_of_lt hu)
  have hdiv : 0<((D:ℂ)/w).re := by
    rw [div_eq_mul_inv,Complex.re_ofReal_mul]
    exact mul_pos hD (inv_re_pos w hw)
  have hsum : (D:ℂ)/w+(1+t*u)/(t+u)≠0 := by
    intro hz
    have h := congrArg Complex.re hz
    simp only [Complex.add_re,Complex.zero_re] at h
    linarith
  have hid : (D:ℂ)*(t+u)+w*(1+t*u)=
      (t+u)*w*((D:ℂ)/w+(1+t*u)/(t+u)) := by
    field_simp
  rw [hid]
  exact mul_ne_zero (mul_ne_zero htu hw0) hsum

theorem finite_threeState_zero (p D : ℕ) :
    ∀w t u:ℂ, 0<w.re → 0<t.re → 0<u.re →
      t*(A p D 0).eval w+(Ckernel p D 0).eval w+
        u*((B p D 0).eval w+t*(Ckernel p D 0).eval w)≠0 := by
  intro w t u hw ht hu
  have hC : Ckernel (R:=ℂ) p D 0=0 := by ext d; simp [Schett.KernelCoefficients.coeffC]
  have hw0 : w≠0 := by intro hz; simp [hz] at hw
  have htu : t+u≠0 := by intro hz; have := congrArg Complex.re hz; simp at this; linarith
  rw [B_eq_A,kernel_zero,kernel_zero,hC]
  simpa [add_mul] using mul_ne_zero htu (pow_ne_zero D hw0)

theorem finite_threeState_one (p D : ℕ) (hD : 1≤D) :
    ∀w t u:ℂ, 0<w.re → 0<t.re → 0<u.re →
      t*(A p D 1).eval w+(Ckernel p D 1).eval w+
        u*((B p D 1).eval w+t*(Ckernel p D 1).eval w)≠0 := by
  intro w t u hw ht hu
  have hw0 : w≠0 := by intro hz; simp [hz] at hw
  have hC : Ckernel (R:=ℂ) p D 1=X^D := by rw [Ckernel_succ,kernel_zero]
  rw [B_eq_A,kernel_one,kernel_one,hC]
  simp only [Polynomial.derivative_X_pow,Polynomial.eval_mul,Polynomial.eval_C,
    Polynomial.eval_pow,Polynomial.eval_X]
  have hid : t*((D:ℂ)*w^(D-1))+w^D+u*((D:ℂ)*w^(D-1)+t*w^D)=
      w^(D-1)*((D:ℂ)*(t+u)+w*(1+t*u)) := by
    rw [show w^D=w^(D-1)*w by rw [←pow_succ,Nat.sub_add_cancel hD]]
    ring
  rw [hid]
  exact mul_ne_zero (pow_ne_zero _ hw0)
    (linear_threeState_ne_zero (D:ℝ) (by exact_mod_cast (show 0<D by omega)) w t u hw ht hu)

end Schett.ElementaryKernel
