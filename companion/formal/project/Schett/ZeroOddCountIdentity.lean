import Schett.ZeroOddCountSource
import Schett.ZeroMarkerSource
import Schett.OriginalSliceSeries
import Schett.FormalCoefficientChange
import Mathlib.RingTheory.PowerSeries.WellKnown

/-! Exact coefficient identities for the zero odd-count branch. -/
namespace Schett.ZeroOddCountIdentity

open PowerSeries
noncomputable section
variable {R : Type*} [Field R]

private theorem derivative_mul (f h : R⟦X⟧) :
    derivative (f*h)=derivative f*h+f*derivative h := by
  simpa only [smul_eq_mul,mul_comm,add_comm] using derivative.leibniz f h

/-- Formal integration by parts, with the full coefficient-change Jacobian. -/
theorem coefficient_change_derivative [CharZero R] (u : R⟦X⟧ˣ) (n : ℕ) (H : R⟦X⟧) :
    (n:R)*coeff n (H*((u⁻¹:R⟦X⟧ˣ):R⟦X⟧)^n*
      Schett.FormalCoefficientChange.jacobian u)=
      coeff n (X*derivative H*((u⁻¹:R⟦X⟧ˣ):R⟦X⟧)^n) := by
  have he := Schett.FormalCoefficientChange.inverse_power_jacobian u n
  have hd := Schett.FormalCoefficientChange.coeff_X_derivative
    (H*((u⁻¹:R⟦X⟧ˣ):R⟦X⟧)^n) n
  have h := congrArg (coeff (R:=R) n) (congrArg (fun V:R⟦X⟧=>H*V) he)
  simp only [mul_sub,map_sub] at h
  have hm : H*((n:R⟦X⟧)*(((u⁻¹:R⟦X⟧ˣ):R⟦X⟧)^n*
      Schett.FormalCoefficientChange.jacobian u))=
      (n:R⟦X⟧)*(H*((u⁻¹:R⟦X⟧ˣ):R⟦X⟧)^n*
      Schett.FormalCoefficientChange.jacobian u) := by ring
  rw [hm,coeff_natCast_mul] at h
  have hm' : H*((n:R⟦X⟧)*((u⁻¹:R⟦X⟧ˣ):R⟦X⟧)^n)=
      (n:R⟦X⟧)*(H*((u⁻¹:R⟦X⟧ˣ):R⟦X⟧)^n) := by ring
  rw [hm',coeff_natCast_mul] at h
  rw [derivative_mul] at hd
  have hex : X*(derivative H*((u⁻¹:R⟦X⟧ˣ):R⟦X⟧)^n+
      H*derivative (((u⁻¹:R⟦X⟧ˣ):R⟦X⟧)^n))=
      X*derivative H*((u⁻¹:R⟦X⟧ˣ):R⟦X⟧)^n+
      H*(X*derivative (((u⁻¹:R⟦X⟧ˣ):R⟦X⟧)^n)) := by ring
  rw [hex,map_add] at hd
  linear_combination h-hd

/-- Lagrange differentiation deduced from the proved coefficient-change
formula, rather than postulated as a normalization premise. -/
theorem lagrange_derivative [CharZero R] (u : R⟦X⟧ˣ) (n : ℕ) (f : R⟦X⟧) :
    (n:R)*coeff n f=coeff n
      (X*derivative (f.subst (X*(u:R⟦X⟧)))*((u⁻¹:R⟦X⟧ˣ):R⟦X⟧)^n) := by
  rw [← Schett.FormalCoefficientChange.powerSeries_change u n f]
  exact coefficient_change_derivative u n _

def g : R⟦X⟧ := 1-X^2
def gInv : R⟦X⟧ := (g:R⟦X⟧)⁻¹
def N (rho : R) : R⟦X⟧ := (C rho+X)*(1+C rho*X)
def j (rho : R) : R⟦X⟧ :=
  1-X*derivative (N rho)*(N rho)⁻¹-4*X^2*gInv

theorem g_mul_inv : (g:R⟦X⟧)*gInv=1 :=
  PowerSeries.mul_inv_cancel _ (by simp [g])

theorem derivative_gInv : derivative (gInv:R⟦X⟧)=2*X*gInv^2 := by
  unfold gInv
  rw [derivative_inv']
  simp only [g,map_sub,derivative_one,derivative_pow,derivative_X,
    Nat.cast_ofNat,mul_one,zero_sub]
  ring

theorem derivative_gInv_pow (m : ℕ) :
    derivative ((gInv:R⟦X⟧)^m)=(2*m:R⟦X⟧)*X*gInv^(m+1) := by
  cases m with
  | zero => simp
  | succ m =>
    rw [derivative_pow,derivative_gInv]
    simp only [Nat.succ_sub_one]
    rw [show m+1+1=m+2 by omega,pow_add]
    push_cast
    ring

theorem j_mul_N (rho : R) (hrho : rho≠0) :
    j rho*N rho=N rho-X*derivative (N rho)-4*X^2*N rho*gInv := by
  have hn : N rho*(N rho)⁻¹=1 := PowerSeries.mul_inv_cancel _ (by simpa [N] using hrho)
  calc
    _ = N rho-X*derivative (N rho)*(N rho*(N rho)⁻¹)-4*X^2*N rho*gInv := by unfold j; ring
    _ = _ := by rw [hn]; ring

/-- Differentiating the effective degree A+1 source produces the exact
J_(4(A+1)) field, including the extra factor N in the seed. -/
theorem derivative_source (A : ℕ) (K : R⟦X⟧) :
    derivative (K*gInv^(2*(A+1)))=
      ((g:R⟦X⟧)*derivative K+(4*(A+1):R⟦X⟧)*X*K)*
        gInv^(2*(A+1)+1) := by
  rw [derivative.leibniz,derivative_gInv_pow]
  have hg : (g:R⟦X⟧)*gInv^(2*(A+1)+1)=gInv^(2*(A+1)) := by
    rw [pow_succ]
    calc
      _ = (g*gInv)*gInv^(2*(A+1)) := by ring
      _ = _ := by rw [g_mul_inv]; ring
  calc
    _ = derivative K*gInv^(2*(A+1))+
      (4*(A+1):R⟦X⟧)*X*K*gInv^(2*(A+1)+1) := by push_cast; ring
    _ = _ := by linear_combination -derivative K*hg


/-- The inverse binomial series has the literal multichoose coefficients,
including the zeroth exponent. -/
theorem coeff_invOneSubPow (p n : ℕ) :
    coeff n (invOneSubPow R p : R⟦X⟧)=(Nat.multichoose p n:R) := by
  cases p with
  | zero => cases n <;> simp [invOneSubPow,coeff_one]
  | succ p =>
    simp only [invOneSubPow,coeff_mk]
    rw [Nat.multichoose_eq,show p+1+n-1=p+n by omega,Nat.choose_symm_add]

/-- The exact even inverse series used by the actual finite functional. -/
theorem gInv_pow_eq_subst (p : ℕ) :
    (gInv:R⟦X⟧)^p=(invOneSubPow R p : R⟦X⟧).subst (X^2) := by
  have hs : HasSubst (X^2:R⟦X⟧) := HasSubst.X_pow (by decide)
  have hu := (invOneSubPow R p).val_inv
  change (invOneSubPow R p : R⟦X⟧)*(invOneSubPow R p).inv=1 at hu
  rw [invOneSubPow_inv_eq_one_sub_pow] at hu
  have hh := congrArg (fun f:R⟦X⟧=>f.subst (X^2:R⟦X⟧)) hu
  have h1 : (1:R⟦X⟧).subst (X^2:R⟦X⟧)=1 := by
    simpa only [map_one] using (subst_C (a:=(X^2:R⟦X⟧)) (1:R))
  simp only [subst_mul hs,subst_pow hs,subst_sub hs,subst_X hs,h1] at hh
  change (invOneSubPow R p : R⟦X⟧).subst (X^2)*g^p=1 at hh
  have hg : (g:R⟦X⟧)^p*gInv^p=1 := by rw [← mul_pow,g_mul_inv,one_pow]
  exact (left_inv_eq_right_inv hh hg).symm

theorem coeff_gInv_pow (p n : ℕ) :
    coeff n ((gInv:R⟦X⟧)^p)=
      if n%2=0 then (Nat.multichoose p (n/2):R) else 0 := by
  rw [gInv_pow_eq_subst,coeff_subst_X_pow (by decide : (2:ℕ)≠0),coeff_invOneSubPow]
  simp only [Algebra.algebraMap_self,RingHom.id_apply,Nat.dvd_iff_mod_eq_zero]

/-- Literal analytic-looking coefficient extraction agrees with the finite
functional independently defined by its finite binomial weights. -/
theorem coeff_gInv_pow_polynomial (p n : ℕ) (f : Polynomial R) :
    coeff n ((f:R⟦X⟧)*gInv^p)=Schett.FiniteCoefficientFunctional.apply p n f := by
  rw [coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  unfold Schett.FiniteCoefficientFunctional.apply
  apply Finset.sum_congr rfl
  intro k hk
  have hkn : k≤n := by simpa only [Finset.mem_range,Nat.lt_succ_iff] using hk
  simp only [Polynomial.coeff_coe,coeff_gInv_pow,Schett.FiniteCoefficientFunctional.weight,
    hkn,true_and]
  split_ifs <;> ring


/-- Exact integration by parts for the literal zero-odd-count Jacobian.
The extraction index is unrestricted, including zero. -/
theorem jacobian_coefficient_derivative [CharZero R] (A C : ℕ) (rho : R)
    (hrho : rho≠0) (K : R⟦X⟧) :
    (C:R)*coeff C (N rho^C*K*j rho*gInv^(2*(A+C+1)))=
      coeff C (X*N rho^C*((g:R⟦X⟧)*derivative K+(4*(A+1):R⟦X⟧)*X*K)*
        gInv^(2*(A+C+1)+1)) := by
  cases C with
  | zero => simp
  | succ C =>
    have hg : (g:R⟦X⟧)*gInv^(2*(A+(C+1)+1)+1)=gInv^(2*(A+(C+1)+1)) := by
      rw [pow_succ]
      calc
        _ = (g*gInv)*gInv^(2*(A+(C+1)+1)) := by ring
        _ = _ := by rw [g_mul_inv]; ring
    have hj : ((C+1:ℕ):R⟦X⟧)*N rho^(C+1)*K*j rho*gInv^(2*(A+(C+1)+1))=
        ((C+1:ℕ):R⟦X⟧)*N rho^(C+1)*K*gInv^(2*(A+(C+1)+1))-
        ((C+1:ℕ):R⟦X⟧)*X*N rho^C*derivative (N rho)*K*gInv^(2*(A+(C+1)+1))-
        4*((C+1:ℕ):R⟦X⟧)*X^2*N rho^(C+1)*K*gInv^(2*(A+(C+1)+1)+1) := by
      calc
        _ = ((C+1:ℕ):R⟦X⟧)*N rho^C*K*(j rho*N rho)*gInv^(2*(A+(C+1)+1)) := by
          rw [pow_succ]; ring
        _ = _ := by rw [j_mul_N rho hrho,pow_succ gInv,pow_succ (N rho)]; ring
    have he : ((C+1:ℕ):R⟦X⟧)*(N rho^(C+1)*K*j rho*gInv^(2*(A+(C+1)+1)))=
        ((C+1:ℕ):R⟦X⟧)*(N rho^(C+1)*K*gInv^(2*(A+(C+1)+1)))-
        X*derivative (N rho^(C+1)*K*gInv^(2*(A+(C+1)+1)))+
        X*N rho^(C+1)*(g*derivative K+(4*(A+1):R⟦X⟧)*X*K)*
          gInv^(2*(A+(C+1)+1)+1) := by
      rw [show ((C+1:ℕ):R⟦X⟧)*(N rho^(C+1)*K*j rho*gInv^(2*(A+(C+1)+1)))=
        ((C+1:ℕ):R⟦X⟧)*N rho^(C+1)*K*j rho*gInv^(2*(A+(C+1)+1)) by ring,hj]
      rw [derivative_mul,derivative_mul,derivative_pow,derivative_gInv_pow]
      simp only [Nat.add_sub_cancel]
      push_cast
      linear_combination -X*N rho^(C+1)*derivative K*hg
    have hc := congrArg (coeff (R:=R) (C+1)) he
    simp only [coeff_natCast_mul,map_add,map_sub,
      Schett.FormalCoefficientChange.coeff_X_derivative] at hc
    push_cast at hc ⊢
    linear_combination hc


/-- Specialize the spectator rho while retaining the contraction variable z. -/
def scalarPolynomial (rho : ℂ) (F : MvPolynomial (Option Unit) ℂ) : Polynomial ℂ :=
  (MvPolynomial.optionEquivLeft ℂ Unit F).map (MvPolynomial.eval (fun _=>rho))

theorem eval_coefficient (p n : ℕ) (rho : ℂ) (F : MvPolynomial (Option Unit) ℂ) :
    MvPolynomial.eval (fun _=>rho) (Schett.FiniteCoefficientFunctional.coefficient p n F)=
      Schett.FiniteCoefficientFunctional.apply p n (scalarPolynomial rho F) := by
  exact Schett.FiniteCoefficientFunctional.map_apply p n (MvPolynomial.eval (fun _=>rho)) _

theorem scalar_numerator_series (A C : ℕ) (rho : ℂ)
    (F : MvPolynomial (Option Unit) ℂ) :
    (scalarPolynomial rho (Schett.ZeroOddCountContraction.numerator A C F):ℂ⟦X⟧)=
      X*N rho^C*((g:ℂ⟦X⟧)*derivative (scalarPolynomial rho F:ℂ⟦X⟧)+
        (4*(A+1):ℂ⟦X⟧)*X*(scalarPolynomial rho F:ℂ⟦X⟧)) := by
  simp only [scalarPolynomial,Schett.ZeroOddCountContraction.numerator,
    Schett.ZeroOddCountContraction.N,Schett.ZeroOddCountContraction.rho,
    Schett.ZeroOddCountContraction.z,map_mul,map_pow,map_add,map_one,
    MvPolynomial.optionEquivLeft_X_none,MvPolynomial.optionEquivLeft_X_some,
    Polynomial.map_X,Polynomial.map_C,Polynomial.map_mul,Polynomial.map_add,
    Polynomial.map_sub,Polynomial.map_pow,Polynomial.map_one,Polynomial.derivative_map,MvPolynomial.eval_X,
    Schett.JointDifferentialTransfer.jointField,AlgEquiv.apply_symm_apply,
    Schett.JointDifferentialTransfer.fieldOver,
    Polynomial.coe_mul,Polynomial.coe_add,Polynomial.coe_sub,Polynomial.coe_pow,
    Polynomial.coe_one,Polynomial.coe_X,Polynomial.coe_C,derivative_coe]
  simp only [N,g,map_natCast]
  push_cast
  ring

/-- Evaluation of the actual frozen finite contraction is the literal formal
coefficient of the independently constructed numerator. -/
theorem eval_contraction_as_coefficient (A C : ℕ) (rho : ℂ)
    (F : MvPolynomial (Option Unit) ℂ) :
    MvPolynomial.eval (fun _=>rho) (Schett.ZeroOddCountContraction.contraction A C F)=
      coeff C (X*N rho^C*((g:ℂ⟦X⟧)*derivative (scalarPolynomial rho F:ℂ⟦X⟧)+
        (4*(A+1):ℂ⟦X⟧)*X*(scalarPolynomial rho F:ℂ⟦X⟧))*
          gInv^(2*(A+C+1)+1)) := by
  rw [Schett.ZeroOddCountContraction.contraction,eval_coefficient,
    ← coeff_gInv_pow_polynomial,scalar_numerator_series]

/-- The complete universal B0 Jacobian-to-contraction identity. The seed is
an arbitrary genuine polynomial, and no formal half-power is used. -/
theorem eval_contraction_as_jacobian (A C : ℕ) (rho : ℂ) (hrho : rho≠0)
    (F : MvPolynomial (Option Unit) ℂ) :
    MvPolynomial.eval (fun _=>rho) (Schett.ZeroOddCountContraction.contraction A C F)=
      (C:ℂ)*coeff C (N rho^C*(scalarPolynomial rho F:ℂ⟦X⟧)*j rho*
        gInv^(2*(A+C+1))) := by
  rw [eval_contraction_as_coefficient]
  exact (jacobian_coefficient_derivative A C rho hrho _).symm

theorem scalar_seed_constant (rho : ℂ) (F : MvPolynomial (Fin 3) ℂ) :
    (scalarPolynomial rho (Schett.HomogeneousMobiusSource.seed F)).coeff 0=
      rho*MvPolynomial.eval ![rho^2,1,0] F := by
  rw [Polynomial.coeff_zero_eq_eval_zero]
  change ((MvPolynomial.optionEquivLeft ℂ Unit
    (Schett.HomogeneousMobiusSource.seed F)).map (MvPolynomial.eval (fun _=>rho))).eval 0=_
  rw [← MvPolynomial.optionEquivLeft_elim_eval]
  simp only [Schett.HomogeneousMobiusSource.seed,map_mul,
    Schett.ZeroOddCountContraction.N,Schett.ZeroOddCountContraction.rho,
    Schett.ZeroOddCountContraction.z,map_add,map_one,MvPolynomial.eval_X,
    Option.elim_some,Option.elim_none,mul_zero,add_zero,mul_one]
  rw [Schett.HomogeneousMobiusSource.eval_pullback]
  simp

/-- The separate C=0 identity has no division by C and evaluates the actual
homogeneous source at W=0 directly. -/
theorem zero_extraction_coefficient (A : ℕ) (rho : ℂ)
    (F : MvPolynomial (Fin 3) ℂ) :
    coeff 0 (N rho^0*(scalarPolynomial rho (Schett.HomogeneousMobiusSource.seed F):ℂ⟦X⟧)*
      j rho*gInv^(2*(A+0+1)))=rho*MvPolynomial.eval ![rho^2,1,0] F := by
  have hj : constantCoeff (j rho)=1 := by simp [j]
  have hg : constantCoeff (gInv:ℂ⟦X⟧)=1 := by simp [gInv,g,constantCoeff_inv]
  simpa only [pow_zero,one_mul,coeff_zero_eq_constantCoeff,map_mul,map_pow,hj,hg,
    one_pow,mul_one,Polynomial.constantCoeff_coe] using scalar_seed_constant rho F


end
end Schett.ZeroOddCountIdentity
