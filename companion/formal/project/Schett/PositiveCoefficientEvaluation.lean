import Schett.ClearedPhysicalOutput
import Schett.ZeroOddCountIdentity
import Schett.ForestQuadraticFlow

/-! Exact scalar coefficient evaluation of the positive-B physical output.
The index c-2 is handled by the signed finite functional without a branch. -/
namespace Schett.PositiveCoefficientEvaluation

open Polynomial
open Schett.PhysicalOperatorSymbol Schett.PhysicalCoefficientAssembly
open Schett.PhysicalSourceIdentity

noncomputable def specialize (rho : ℂ) (F : MarkerPoly) : ℂ[X] :=
  F.map (Polynomial.evalRingHom rho)

theorem eval_L (p : ℕ) (n : ℤ) (F : MarkerPoly) (rho : ℂ) :
    (L p n F).eval rho=L p n (specialize rho F) := by
  cases n with
  | ofNat k =>
    exact Schett.FiniteCoefficientFunctional.map_apply p k (Polynomial.evalRingHom rho) F
  | negSucc k => simp [L]

theorem L_nat_as_coefficient (p c : ℕ) (f : ℂ[X]) :
    L p (c : ℤ) f=PowerSeries.coeff c
      ((f : PowerSeries ℂ)*(Schett.ForestQuadraticFlow.gInv : PowerSeries ℂ)^p) := by
  rw [L_nat]
  exact (Schett.ZeroOddCountIdentity.coeff_gInv_pow_polynomial p c f).symm

theorem specialize_N (rho : ℂ) :
    (specialize rho Schett.ClearedSourceTransport.N : PowerSeries ℂ)=
      Schett.ForestQuadraticFlow.N rho := by
  simp only [specialize,Schett.ClearedSourceTransport.N,Schett.ClearedSourceTransport.a,
    Schett.ClearedSourceTransport.b,Polynomial.map_mul,Polynomial.map_add,
    Polynomial.map_C,Polynomial.map_X,Polynomial.map_one,
    Polynomial.coe_evalRingHom,Polynomial.eval_X,
    Polynomial.coe_mul,Polynomial.coe_add,Polynomial.coe_C,Polynomial.coe_X,
    Polynomial.coe_one,Schett.ForestQuadraticFlow.N]

theorem g_mul_gInv_pow (p : ℕ) (hp : 1≤p) :
    (Schett.ForestQuadraticFlow.g : PowerSeries ℂ)*Schett.ForestQuadraticFlow.gInv^p=
      Schett.ForestQuadraticFlow.gInv^(p-1) := by
  have he : p-1+1=p := by omega
  calc
    _ = Schett.ForestQuadraticFlow.g*(Schett.ForestQuadraticFlow.gInv^(p-1)*
      Schett.ForestQuadraticFlow.gInv) := by rw [← pow_succ,he]
    _ = (Schett.ForestQuadraticFlow.g*Schett.ForestQuadraticFlow.gInv)*
      Schett.ForestQuadraticFlow.gInv^(p-1) := by ring
    _ = _ := by rw [Schett.ForestQuadraticFlow.g_mul_inv]; ring

/-- The entire distinguished-row correction is the actual formal Jacobian.
The scalar B multiplies H before extracting the coefficient. -/
theorem three_series_identity (p : ℕ) (hp : 1≤p) (B rho : ℂ) (hrho : rho≠0)
    (H J : PowerSeries ℂ) :
    (PowerSeries.C B*H+Schett.ForestQuadraticFlow.N rho*
      Schett.ForestQuadraticFlow.j rho*J)*Schett.ForestQuadraticFlow.gInv^p=
    PowerSeries.C B*(H*Schett.ForestQuadraticFlow.gInv^p)+
      PowerSeries.C rho*(J*Schett.ForestQuadraticFlow.gInv^(p-1))-
      PowerSeries.C 4*((PowerSeries.X^2*Schett.ForestQuadraticFlow.N rho*J)*
        Schett.ForestQuadraticFlow.gInv^(p+1)) := by
  have hg := g_mul_gInv_pow p hp
  have hi : (Schett.ForestQuadraticFlow.gInv : PowerSeries ℂ)*
      Schett.ForestQuadraticFlow.gInv^p=Schett.ForestQuadraticFlow.gInv^(p+1) := by
    rw [pow_succ]
    ring
  rw [mul_comm (Schett.ForestQuadraticFlow.N rho) (Schett.ForestQuadraticFlow.j rho),
    Schett.ForestQuadraticFlow.j_times_N rho hrho]
  calc
    _ = PowerSeries.C B*(H*Schett.ForestQuadraticFlow.gInv^p)+
        PowerSeries.C rho*J*(Schett.ForestQuadraticFlow.g*Schett.ForestQuadraticFlow.gInv^p)-
        4*PowerSeries.X^2*Schett.ForestQuadraticFlow.N rho*J*
          (Schett.ForestQuadraticFlow.gInv*Schett.ForestQuadraticFlow.gInv^p) := by ring
    _ = _ := by rw [hg,hi]; simp only [map_ofNat]; ring

/-- Exact polynomial-functional to formal-coefficient equality, including
c=0 and c=1 via the signed c-2 convention. -/
theorem three_functionals_eval (p c : ℕ) (hp : 1≤p) (B : ℂ)
    (H J : MarkerPoly) (rho : ℂ) (hrho : rho≠0) :
    (C B*L p (c : ℤ) H+X*L (p-1) (c : ℤ) J-
      C 4*L (p+1) ((c : ℤ)-2) (Schett.ClearedSourceTransport.N*J)).eval rho=
    PowerSeries.coeff c
      ((PowerSeries.C B*(specialize rho H : PowerSeries ℂ)+
        Schett.ForestQuadraticFlow.N rho*Schett.ForestQuadraticFlow.j rho*
          (specialize rho J : PowerSeries ℂ))*Schett.ForestQuadraticFlow.gInv^p) := by
  have hshift : L (p+1) ((c : ℤ)-2) (Schett.ClearedSourceTransport.N*J)=
      L (p+1) (c : ℤ) (X^2*(Schett.ClearedSourceTransport.N*J)) := by
    exact (L_X_pow_mul (p+1) (c : ℤ) 2 (Schett.ClearedSourceTransport.N*J)).symm
  rw [hshift]
  simp only [Polynomial.eval_sub,Polynomial.eval_add,Polynomial.eval_mul,
    Polynomial.eval_C,Polynomial.eval_X,eval_L,L_nat_as_coefficient]
  have he : (specialize rho (X^2*(Schett.ClearedSourceTransport.N*J)) : PowerSeries ℂ)=
      PowerSeries.X^2*Schett.ForestQuadraticFlow.N rho*(specialize rho J : PowerSeries ℂ) := by
    simp only [specialize,Polynomial.map_mul,Polynomial.map_pow,Polynomial.map_X,
      Polynomial.coe_mul,Polynomial.coe_pow,Polynomial.coe_X]
    rw [← specialize_N rho]
    unfold specialize
    ring
  rw [he]
  have h := congrArg (PowerSeries.coeff (R:=ℂ) c)
    (three_series_identity p hp B rho hrho
      (specialize rho H : PowerSeries ℂ) (specialize rho J : PowerSeries ℂ))
  simpa only [map_add,map_sub,PowerSeries.coeff_C_mul] using h.symm

/-- The literal actual physical output has this Jacobian coefficient value.
The lower-weight p-1 factor is legitimate by the actual source radius bound. -/
theorem actualY_eval_as_coefficient (a b i : ℕ) (ha : 0<a)
    (hB : 1≤Schett.PhysicalParameters.oddCount a b i) (hsupport : i+1≤(a+b)/2)
    (rho : ℂ) (hrho : rho≠0) :
    (Schett.ActualPhysicalOutput.actualY a b i).eval rho=
      PowerSeries.coeff (Schett.PhysicalParameters.extractIndex a b i)
        ((PowerSeries.C (Schett.PhysicalParameters.oddCount a b i : ℂ)*
            (specialize rho (Schett.ClearedPhysicalOutput.actualH a b i) : PowerSeries ℂ)+
          Schett.ForestQuadraticFlow.N rho*Schett.ForestQuadraticFlow.j rho*
            (specialize rho (Schett.ClearedPhysicalOutput.actualJ a b i) : PowerSeries ℂ))*
          Schett.ForestQuadraticFlow.gInv^(Schett.PhysicalParameters.weight a b i)) := by
  rw [Schett.ClearedPhysicalOutput.actualY_eq_cleared_coefficient a b i ha hB hsupport]
  have hp : 1≤Schett.PhysicalParameters.weight a b i := by
    have hR := Schett.ActualCorrelatedSource.physical_radius_positive a b i ha hsupport
    unfold Schett.PhysicalParameters.weight
    omega
  exact three_functionals_eval _ _ hp _ _ _ rho hrho

end Schett.PositiveCoefficientEvaluation
