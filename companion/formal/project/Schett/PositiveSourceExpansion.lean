import Schett.ClearedPhysicalOutput
import Schett.CorrelatedSourceExpansion
import Schett.ForestQuadraticFlow

/-! Exact powers and Euler-companion expansion of the literal physical source. -/
namespace Schett.PositiveSourceExpansion
open Polynomial Finset
open Schett.CorrelatedPhysicalSource Schett.CorrelatedSourceExpansion
open Schett.ThreeTypeGood Schett.ForestGood
open Schett.ClearedSourceTransport Schett.ClearedPhysicalOutput

noncomputable def flowEval (rho : ℂ) : Nested→+*PowerSeries ℂ :=
  Polynomial.eval₂RingHom (PowerSeries.C.comp (Polynomial.evalRingHom rho)) PowerSeries.X

theorem flowEval_eq_map_coe (rho : ℂ) (P : Nested) :
    flowEval rho P=((P.map (Polynomial.evalRingHom rho):ℂ[X]):PowerSeries ℂ) := by
  induction P using Polynomial.induction_on' with
  | add P Q hP hQ => simp only [map_add,hP,hQ,Polynomial.map_add,Polynomial.coe_add]
  | monomial n c =>
    simp [flowEval,Polynomial.eval₂_monomial,Polynomial.coe_monomial,PowerSeries.monomial_eq_C_mul_X_pow]

theorem flowEval_N (rho : ℂ) : flowEval rho N=Schett.ForestQuadraticFlow.N rho := by
  simp [flowEval,N,a,b,Schett.ForestQuadraticFlow.N]

theorem flowEval_pullback (rho : ℂ) (F : MvPolynomial (Fin 3) ℂ) :
    flowEval rho (MvPolynomial.aeval flowCoordinates F)=
      MvPolynomial.eval₂ PowerSeries.C
        ![(PowerSeries.C rho+PowerSeries.X)^2,(1+PowerSeries.C rho*PowerSeries.X)^2,
          2*PowerSeries.X*Schett.ForestQuadraticFlow.N rho] F := by
  induction F using MvPolynomial.induction_on with
  | C c => simp [flowEval,Polynomial.algebraMap_apply]
  | add F G hF hG => simp only [map_add,hF,hG,MvPolynomial.eval₂_add]
  | mul_X F i hF =>
    simp only [map_mul,hF,MvPolynomial.aeval_X,MvPolynomial.eval₂_mul,MvPolynomial.eval₂_X]
    congr 1
    fin_cases i <;> simp [flowCoordinates,flowEval,N,a,b,Schett.ForestQuadraticFlow.N,
      Polynomial.eval₂_pow,Polynomial.eval₂_add,Polynomial.eval₂_mul,map_ofNat]

theorem euler_term (j k l : ℕ) (c : ℝ) :
    w*MvPolynomial.pderiv 2 (MvPolynomial.C c*u^k*v^l*w^j)=
      MvPolynomial.C ((j:ℝ)*c)*u^k*v^l*w^j := by
  have hd : MvPolynomial.pderiv 2 (MvPolynomial.C c*u^k*v^l)=0 := by
    simp [u,v]
  rw [MvPolynomial.pderiv_mul,hd,zero_mul,zero_add,MvPolynomial.pderiv_pow]
  cases j with
  | zero => simp
  | succ j =>
    simp only [Nat.succ_sub_one,w,MvPolynomial.pderiv_X_self,mul_one]
    rw [pow_succ (MvPolynomial.X (2:Fin 3)) j]
    simp only [MvPolynomial.C_mul,map_natCast]
    ring

theorem euler_extraction_eq_sum (P φ : ℝ[X]) (K γ : ℕ) :
    MvPolynomial.C (γ:ℝ)*extraction P φ K+w*MvPolynomial.pderiv 2 (extraction P φ K)=
      ∑t : Counts K,MvPolynomial.C (((γ+t.val 0:ℕ):ℝ)*φ.coeff (t.val 0)*P.coeff (t.val 1)*
        P.coeff (t.val 2)*2^(t.val 1+t.val 2))*u^(t.val 1)*v^(t.val 2)*w^(t.val 0) := by
  rw [extraction_eq_sum,map_sum,Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib]
  apply Fintype.sum_congr
  intro t
  rw [euler_term]
  simp only [Nat.cast_add,MvPolynomial.C_add,MvPolynomial.C_mul]
  ring

theorem source_power_factor {R : Type*} [CommRing R] (K j k l : ℕ) (hs : j+k+l=K)
    (u v z : R) :
    2^(k+l)*(u^2)^k*(v^2)^l*(2*z*(u*v))^j=
      2^K*z^j*u^(2*k)*v^(2*l)*(u*v)^j := by
  have hs' : K=k+l+j := by omega
  rw [hs',pow_add]
  simp only [mul_pow,pow_mul]
  ring


theorem eval₂_extraction_normalized {R : Type*} [CommRing R] (ψ : ℝ→+*R)
    (P φ : ℝ[X]) (K : ℕ) (a b z : R) :
    MvPolynomial.eval₂ ψ ![a^2,b^2,2*z*(a*b)] (extraction P φ K)=
      2^K*∑t : Counts K,ψ (φ.coeff (t.val 0)*P.coeff (t.val 1)*P.coeff (t.val 2))*
        z^(t.val 0)*a^(2*t.val 1)*b^(2*t.val 2)*(a*b)^(t.val 0) := by
  rw [eval₂_extraction_eq_sum,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro t ht
  simp only [Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.head_cons,Matrix.tail_cons,
    map_mul,map_pow,map_ofNat]
  have hp := source_power_factor K (t.val 0) (t.val 1) (t.val 2) (total_counts t) a b z
  linear_combination ψ (φ.coeff (t.val 0))*ψ (P.coeff (t.val 1))*ψ (P.coeff (t.val 2))*hp

theorem eval₂_euler_normalized {R : Type*} [CommRing R] (ψ : ℝ→+*R)
    (P φ : ℝ[X]) (K γ : ℕ) (a b z : R) :
    MvPolynomial.eval₂ ψ ![a^2,b^2,2*z*(a*b)]
      (MvPolynomial.C (γ:ℝ)*extraction P φ K+w*MvPolynomial.pderiv 2 (extraction P φ K))=
      2^K*∑t : Counts K,((γ+t.val 0:ℕ):R)*ψ (φ.coeff (t.val 0)*P.coeff (t.val 1)*P.coeff (t.val 2))*
        z^(t.val 0)*a^(2*t.val 1)*b^(2*t.val 2)*(a*b)^(t.val 0) := by
  rw [euler_extraction_eq_sum,MvPolynomial.eval₂_sum,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro t ht
  simp only [MvPolynomial.eval₂_mul,MvPolynomial.eval₂_pow,MvPolynomial.eval₂_C,
    u,v,w,MvPolynomial.eval₂_X,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.head_cons,Matrix.tail_cons,
    map_mul,map_pow,map_ofNat,map_natCast,MvPolynomial.eval₂_natCast,MvPolynomial.eval₂_ofNat]
  have hp := source_power_factor K (t.val 0) (t.val 1) (t.val 2) (total_counts t) a b z
  linear_combination ((γ+t.val 0:ℕ):R)*ψ (φ.coeff (t.val 0))*ψ (P.coeff (t.val 1))*ψ (P.coeff (t.val 2))*hp

noncomputable def realConstant : ℝ→+*PowerSeries ℂ := PowerSeries.C.comp Complex.ofRealHom

noncomputable def PScoords (rho : ℂ) : Fin 3→PowerSeries ℂ :=
  ![(PowerSeries.C rho+PowerSeries.X)^2,(1+PowerSeries.C rho*PowerSeries.X)^2,
    2*PowerSeries.X*Schett.ForestQuadraticFlow.N rho]

theorem flowEval_actualH (rho : ℂ) (a b i : ℕ) :
    flowEval rho (actualH a b i)=Schett.ForestQuadraticFlow.N rho^(Schett.PhysicalParameters.kappa a b i)*
      MvPolynomial.eval₂ realConstant (PScoords rho) (physicalF a b i) := by
  simp only [actualH,clearedH,map_mul,map_pow,flowEval_N,flowEval_pullback,
    Schett.ActualCorrelatedSource.source,RealRooted.complexifyMv,MvPolynomial.eval₂_map]
  rfl

theorem N_clearedJ (κ γ : ℕ) (hγ : κ=0→γ=0) (F : MvPolynomial (Fin 3) ℂ) :
    N*clearedJ κ γ F=N^κ*(C (C (γ:ℂ))*MvPolynomial.aeval flowCoordinates F+
      C (C 2)*X*N*MvPolynomial.aeval flowCoordinates (MvPolynomial.pderiv 2 F)) := by
  unfold clearedJ
  by_cases hκ : κ=0
  · simp only [hκ,hγ hκ,Nat.cast_zero,map_zero,zero_mul,zero_add,pow_zero,mul_one,one_mul]
    ring
  · have hx : N^(κ-1)*N=N^κ := by rw [← pow_succ,show κ-1+1=κ by omega]
    linear_combination C (C (γ:ℂ))*MvPolynomial.aeval flowCoordinates F*hx

theorem flowEval_NactualJ (rho : ℂ) (a b i : ℕ) :
    flowEval rho (N*actualJ a b i)=Schett.ForestQuadraticFlow.N rho^(Schett.PhysicalParameters.kappa a b i)*
      MvPolynomial.eval₂ realConstant (PScoords rho)
        (MvPolynomial.C (Schett.PhysicalParameters.gamma a b i:ℝ)*physicalF a b i+
          w*MvPolynomial.pderiv 2 (physicalF a b i)) := by
  rw [actualJ,N_clearedJ _ _ (by unfold Schett.PhysicalParameters.kappa; omega)]
  simp only [map_mul,map_pow,map_add,flowEval_N,flowEval_pullback,
    Schett.ActualCorrelatedSource.source,RealRooted.complexifyMv,MvPolynomial.pderiv_map,
    MvPolynomial.eval₂_map,MvPolynomial.eval₂_add,MvPolynomial.eval₂_mul,MvPolynomial.eval₂_C]
  simp [flowEval,realConstant,PScoords,w,MvPolynomial.eval₂_X,map_natCast,map_ofNat]

end Schett.PositiveSourceExpansion
