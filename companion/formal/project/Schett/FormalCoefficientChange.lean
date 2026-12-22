import Mathlib.RingTheory.PowerSeries.Derivative
import Mathlib.RingTheory.PowerSeries.Trunc
import Mathlib.Tactic

/-! Formal coefficient change x=t*phi(t), with its exact Jacobian. -/
namespace Schett.FormalCoefficientChange

open PowerSeries

variable {R : Type*} [Field R] [CharZero R]

noncomputable def jacobian (u : R⟦X⟧ˣ) : R⟦X⟧ :=
  1+X*derivative (u:R⟦X⟧)*((u⁻¹:R⟦X⟧ˣ):R⟦X⟧)

theorem inverse_power_jacobian (u : R⟦X⟧ˣ) (k : ℕ) :
    (k:R⟦X⟧)*(((u⁻¹:R⟦X⟧ˣ):R⟦X⟧)^k*jacobian u)=
      (k:R⟦X⟧)*((u⁻¹:R⟦X⟧ˣ):R⟦X⟧)^k-X*derivative (((u⁻¹:R⟦X⟧ˣ):R⟦X⟧)^k) := by
  cases k with
  | zero => simp [derivative_one]
  | succ k =>
    rw [derivative_pow,derivative_inv]
    simp only [Nat.succ_sub_one,jacobian,pow_succ]
    ring

theorem coeff_X_derivative (f : R⟦X⟧) (k : ℕ) :
    coeff k (X*derivative f)=(k:R)*coeff k f := by
  cases k with
  | zero => simp
  | succ k =>
    rw [show (X:R⟦X⟧)=X^1 by simp,coeff_X_pow_mul]
    rw [coeff_derivative]
    push_cast
    ring

theorem inverse_power_orthogonal (u : R⟦X⟧ˣ) (k : ℕ) (hk : 0<k) :
    coeff k (((u⁻¹:R⟦X⟧ˣ):R⟦X⟧)^k*jacobian u)=0 := by
  have h := congrArg (coeff (R:=R) k) (inverse_power_jacobian u k)
  simp only [coeff_natCast_mul,map_sub,coeff_X_derivative,sub_self] at h
  exact (mul_eq_zero.mp h).resolve_left (by exact_mod_cast (show k≠0 by omega))

theorem coeff_zero_jacobian (u : R⟦X⟧ˣ) : coeff 0 (jacobian u)=1 := by
  simp [jacobian]

theorem power_cancel (u : R⟦X⟧ˣ) (m n : ℕ) (hmn : m≤n) :
    (u:R⟦X⟧)^m*((u⁻¹:R⟦X⟧ˣ):R⟦X⟧)^n=((u⁻¹:R⟦X⟧ˣ):R⟦X⟧)^(n-m) := by
  have hn : n=m+(n-m) := by omega
  rw [hn,pow_add]
  calc
    _ = ((u:R⟦X⟧)*((u⁻¹:R⟦X⟧ˣ):R⟦X⟧))^m*((u⁻¹:R⟦X⟧ˣ):R⟦X⟧)^(n-m) := by rw [mul_pow]; ring
    _ = _ := by simp

theorem monomial_change (u : R⟦X⟧ˣ) (m n : ℕ) :
    coeff n (((X:R⟦X⟧)*(u:R⟦X⟧))^m*((u⁻¹:R⟦X⟧ˣ):R⟦X⟧)^n*jacobian u)=
      if m=n then 1 else 0 := by
  have he : ((X:R⟦X⟧)*(u:R⟦X⟧))^m*((u⁻¹:R⟦X⟧ˣ):R⟦X⟧)^n*jacobian u=
      X^m*((u:R⟦X⟧)^m*((u⁻¹:R⟦X⟧ˣ):R⟦X⟧)^n*jacobian u) := by rw [mul_pow]; ring
  rw [he,coeff_X_pow_mul']
  by_cases hmn : m≤n
  · rw [ite_eq_left hmn,power_cancel u m n hmn]
    by_cases heq : m=n
    · subst m
      simp [coeff_zero_jacobian]
    · rw [ite_eq_right heq]
      exact inverse_power_orthogonal u (n-m) (by omega)
  · rw [ite_eq_right hmn,ite_eq_right (by omega)]

theorem polynomial_change (u : R⟦X⟧ˣ) (n : ℕ) (f : Polynomial R) :
    coeff n ((Polynomial.aeval ((X:R⟦X⟧)*(u:R⟦X⟧)) f)*((u⁻¹:R⟦X⟧ˣ):R⟦X⟧)^n*jacobian u)=f.coeff n := by
  induction f using Polynomial.induction_on' with
  | add f g hf hg =>
    simp only [map_add,add_mul,Polynomial.coeff_add] at *
    rw [hf,hg]
  | monomial m c =>
    simp only [Polynomial.aeval_monomial,algebraMap_eq]
    rw [mul_assoc,mul_assoc,coeff_C_mul]
    rw [← mul_assoc,monomial_change]
    by_cases hmn : m=n
    · subst m; simp
    · simp [hmn,Polynomial.coeff_monomial]

theorem powerSeries_change (u : R⟦X⟧ˣ) (n : ℕ) (f : R⟦X⟧) :
    coeff n (f.subst ((X:R⟦X⟧)*(u:R⟦X⟧))*((u⁻¹:R⟦X⟧ˣ):R⟦X⟧)^n*jacobian u)=coeff n f := by
  let g : R⟦X⟧ := X*(u:R⟦X⟧)
  let tail : R⟦X⟧ := mk (fun i=>coeff (i+(n+1)) f)
  have hg : HasSubst g := HasSubst.of_constantCoeff_zero' (by simp [g])
  have hf : f=X^(n+1)*tail+(f.trunc (n+1):R⟦X⟧) := eq_X_pow_mul_shift_add_trunc (n+1) f
  have hs := congrArg (fun F:R⟦X⟧=>F.subst g) hf
  simp only [subst_add hg,subst_mul hg,subst_pow hg,subst_X hg,subst_coe hg] at hs
  have hz : coeff n ((g^(n+1)*tail.subst g)*((u⁻¹:R⟦X⟧ˣ):R⟦X⟧)^n*jacobian u)=0 := by
    have he : (g^(n+1)*tail.subst g)*((u⁻¹:R⟦X⟧ˣ):R⟦X⟧)^n*jacobian u=
        X^(n+1)*((u:R⟦X⟧)^(n+1)*tail.subst g*((u⁻¹:R⟦X⟧ˣ):R⟦X⟧)^n*jacobian u) := by
      dsimp [g]
      rw [mul_pow]
      ring
    rw [he,coeff_X_pow_mul',ite_eq_right (by omega)]
  change coeff n (f.subst g*((u⁻¹:R⟦X⟧ˣ):R⟦X⟧)^n*jacobian u)=_
  rw [hs,add_mul,add_mul,map_add,hz,zero_add]
  rw [polynomial_change]
  simp [coeff_trunc]

end Schett.FormalCoefficientChange
