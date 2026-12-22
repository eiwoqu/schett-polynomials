import Schett.PositiveSourceExpansion
import Schett.PositiveForestNormalization
import Schett.PositiveCompanionCoefficient
import Schett.PositiveCoefficientEvaluation

/-! Recombination of the exact forest source into the literal stable output. -/
set_option maxHeartbeats 800000
namespace Schett.PositiveSourceRecombination
open PowerSeries Finset
open Schett.PositiveSourceExpansion Schett.ClearedPhysicalOutput
open Schett.PhysicalParameters Schett.CorrelatedPhysicalSource Schett.MarkedSidePolynomial
open Schett.ThreeTypeGood Schett.ForestGood Schett.PositiveForestSource
open Schett.PositiveForestNormalization

noncomputable def sourceLayer (rho : ℂ) (κ : ℕ) {K : ℕ} (t : Counts K) : PowerSeries ℂ :=
  (C rho+X)^(2*t.val 1)*(1+C rho*X)^(2*t.val 2)*Schett.ForestQuadraticFlow.N rho^(κ+t.val 0)

theorem actualH_expansion (rho : ℂ) (a b i : ℕ) :
    flowEval rho (actualH a b i)=C (2^(remaining a b i):ℂ)*
      ∑t : Counts (remaining a b i),
        C (((physicalPhi a b i).coeff (t.val 0):ℂ)*
          ((originalSide a).coeff (t.val 1):ℂ)*((originalSide a).coeff (t.val 2):ℂ))*
        X^(t.val 0)*sourceLayer rho (kappa a b i) t := by
  rw [flowEval_actualH]
  change Schett.ForestQuadraticFlow.N rho^(kappa a b i)*
    MvPolynomial.eval₂ realConstant
      ![(C rho+X)^2,(1+C rho*X)^2,2*X*((C rho+X)*(1+C rho*X))]
      (extraction (originalSide a) (physicalPhi a b i) (remaining a b i))=_
  rw [eval₂_extraction_normalized,Finset.mul_sum,Finset.mul_sum,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro t ht
  simp only [realConstant,RingHom.coe_comp,Function.comp_apply,Complex.ofRealHom_eq_coe,map_mul,map_pow,map_ofNat,
    sourceLayer,pow_add,Schett.ForestQuadraticFlow.N]
  ring

theorem actualNJ_expansion (rho : ℂ) (a b i : ℕ) :
    flowEval rho (Schett.ClearedSourceTransport.N*actualJ a b i)=C (2^(remaining a b i):ℂ)*
      ∑t : Counts (remaining a b i),
        C (((gamma a b i+t.val 0:ℕ):ℂ)*((physicalPhi a b i).coeff (t.val 0):ℂ)*
          ((originalSide a).coeff (t.val 1):ℂ)*((originalSide a).coeff (t.val 2):ℂ))*
        X^(t.val 0)*sourceLayer rho (kappa a b i) t := by
  rw [flowEval_NactualJ]
  change Schett.ForestQuadraticFlow.N rho^(kappa a b i)*
    MvPolynomial.eval₂ realConstant
      ![(C rho+X)^2,(1+C rho*X)^2,2*X*((C rho+X)*(1+C rho*X))]
      (MvPolynomial.C (gamma a b i:ℝ)*extraction (originalSide a) (physicalPhi a b i) (remaining a b i)+
        w*MvPolynomial.pderiv 2 (extraction (originalSide a) (physicalPhi a b i) (remaining a b i)))=_
  rw [eval₂_euler_normalized,Finset.mul_sum,Finset.mul_sum,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro t ht
  simp only [realConstant,RingHom.coe_comp,Function.comp_apply,Complex.ofRealHom_eq_coe,map_mul,map_pow,map_ofNat,
    sourceLayer,pow_add,Schett.ForestQuadraticFlow.N,map_natCast]
  ring

theorem source_recombination (rho : ℂ) (a b i : ℕ) (ha : 0<a)
    (hB : 1 ≤ oddCount a b i) (hsupport : i+1 ≤ (a+b)/2) :
    (C (oddCount a b i:ℂ)*flowEval rho (actualH a b i)+
      Schett.ForestQuadraticFlow.N rho*Schett.ForestQuadraticFlow.j rho*flowEval rho (actualJ a b i))*
        Schett.ForestQuadraticFlow.gInv^(Schett.PhysicalParameters.weight a b i)=
      C ((oddCount a b i:ℂ)*2^(remaining a b i))*forestSourceSeries rho a b i := by
  have he : Schett.ForestQuadraticFlow.N rho*Schett.ForestQuadraticFlow.j rho*flowEval rho (actualJ a b i)=
      Schett.ForestQuadraticFlow.j rho*flowEval rho (Schett.ClearedSourceTransport.N*actualJ a b i) := by
    rw [map_mul,flowEval_N]
    ring
  rw [he,actualH_expansion,actualNJ_expansion,forestSourceSeries]
  simp only [Finset.mul_sum,← Finset.sum_add_distrib,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro t ht
  have hc := congrArg (C:ℂ→PowerSeries ℂ)
    (Schett.PositiveCompanionCoefficient.companion_coefficient_complex a b i (t.val 0) ha hB hsupport)
  simp only [map_mul] at hc
  simp only [physicalLayer,sourceLayer,map_mul,map_pow,map_ofNat]
  linear_combination
    -(2:PowerSeries ℂ)^(remaining a b i)*C ((originalSide a).coeff (t.val 1):ℂ)*
      C ((originalSide a).coeff (t.val 2):ℂ)*X^(t.val 0)*
      (C rho+X)^(2*t.val 1)*(1+C rho*X)^(2*t.val 2)*
      Schett.ForestQuadraticFlow.N rho^(kappa a b i+t.val 0)*
      Schett.ForestQuadraticFlow.j rho*Schett.ForestQuadraticFlow.gInv^(Schett.PhysicalParameters.weight a b i)*hc

theorem actualY_eval_eq_forest_coefficient (rho : ℂ) (hrho : rho≠0) (a b i : ℕ)
    (ha : 0<a) (hB : 1 ≤ oddCount a b i) (hsupport : i+1 ≤ (a+b)/2) :
    (Schett.ActualPhysicalOutput.actualY a b i).eval rho=
      coeff (extractIndex a b i)
        (C ((oddCount a b i:ℂ)*2^(remaining a b i))*forestSourceSeries rho a b i) := by
  rw [Schett.PositiveCoefficientEvaluation.actualY_eval_as_coefficient a b i ha hB hsupport rho hrho]
  change coeff (extractIndex a b i)
    ((C (oddCount a b i:ℂ)*((actualH a b i).map (Polynomial.evalRingHom rho):PowerSeries ℂ)+
      Schett.ForestQuadraticFlow.N rho*Schett.ForestQuadraticFlow.j rho*
        ((actualJ a b i).map (Polynomial.evalRingHom rho):PowerSeries ℂ))*
      Schett.ForestQuadraticFlow.gInv^(Schett.PhysicalParameters.weight a b i))=_
  rw [← flowEval_eq_map_coe,← flowEval_eq_map_coe,source_recombination rho a b i ha hB hsupport]

end Schett.PositiveSourceRecombination
