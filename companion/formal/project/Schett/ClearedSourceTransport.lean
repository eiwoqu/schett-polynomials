import Schett.GeneralPhysicalFlow
import Schett.PhysicalSourceIdentity
import Schett.HomogeneousJTransport

/-! Exact identification of the finite marker-layer transport with the
polynomial homogeneous numerator used in the forest coefficient change. -/
namespace Schett.ClearedSourceTransport

open Polynomial Finset
open Schett.PhysicalFlow Schett.GeneralPhysicalFlow Schett.PhysicalSourceIdentity
open Schett.HomogeneousTransportIdentity Schett.HomogeneousJTransport

abbrev Nested := (ℂ[X])[X]

noncomputable def markerEval (lam : ℂ) : MvPolynomial (Option Unit) ℂ→ₐ[ℂ]ℂ[X] :=
  MvPolynomial.aeval (fun i=>Option.elim i (X:ℂ[X]) (fun _=>C lam))

theorem eval_bivarToMarker (G : MvPolynomial (Option Unit) ℂ) (lam : ℂ) :
    (bivarToMarker G).eval (C lam)=markerEval lam G := by
  induction G using MvPolynomial.induction_on with
  | C c => simp [bivarToMarker,markerEval,Polynomial.algebraMap_apply]
  | add G H hG hH => simp only [map_add,Polynomial.eval_add,hG,hH]
  | mul_X G i hG =>
    simp only [map_mul,Polynomial.eval_mul,hG]
    congr 1
    cases i with
    | none => simp [bivarToMarker,markerEval]
    | some i => cases i; simp [bivarToMarker,markerEval]

theorem markerEval_pullback (F : MvPolynomial (Fin 3) ℂ) (lam : ℂ) :
    markerEval lam (Schett.CorrelatedHomogeneousLift.pullback F)=
      MvPolynomial.aeval ![(X:ℂ[X])^2,1,C (2*lam)*X] F := by
  have he : (markerEval lam).comp
      (MvPolynomial.aeval Schett.CorrelatedHomogeneousLift.coordinates)=
      MvPolynomial.aeval ![(X:ℂ[X])^2,1,C (2*lam)*X] := by
    apply MvPolynomial.algHom_ext
    intro i
    fin_cases i <;> simp [markerEval,Schett.CorrelatedHomogeneousLift.coordinates,
      Schett.CorrelatedHomogeneousLift.rho,Schett.CorrelatedHomogeneousLift.marker]
  exact AlgHom.congr_fun he F

theorem markerEval_h (κ : ℕ) (F : MvPolynomial (Fin 3) ℂ) (lam : ℂ) :
    markerEval lam (Schett.CorrelatedHomogeneousLift.h κ F)=hPolynomial κ F lam := by
  simp only [Schett.CorrelatedHomogeneousLift.h,map_mul,map_pow,markerEval_pullback,hPolynomial]
  congr 2
  simp [markerEval,Schett.CorrelatedHomogeneousLift.rho]

theorem markerEval_j (κ γ : ℕ) (F : MvPolynomial (Fin 3) ℂ) (lam : ℂ) :
    markerEval lam (Schett.CorrelatedHomogeneousLift.j κ γ F)=jPolynomial κ γ F lam := by
  simp only [Schett.CorrelatedHomogeneousLift.j,map_add,map_mul,map_pow,markerEval_pullback,
    jPolynomial,hPolynomial]
  simp [markerEval,Schett.CorrelatedHomogeneousLift.rho,Schett.CorrelatedHomogeneousLift.marker,
    mul_assoc]

noncomputable def clearedMarker (p m : ℕ) (P : Nested) : Nested :=
  ∑ell∈range (m+1), X^ell*clearedTransform p (P.coeff ell)

theorem eval_clearedMarker (p m : ℕ) (P : Nested) (hP : P.natDegree ≤ m) (u : ℂ) :
    (clearedMarker p m P).eval (C u)=transfer p u (P.eval (C u)) := by
  unfold clearedMarker
  simp only [Polynomial.eval_finsetSum,Polynomial.eval_mul,Polynomial.eval_pow,
    Polynomial.eval_X,eval_clearedTransform]
  conv_rhs => rw [Polynomial.eval_eq_sum_range' (n:=m+1) (by omega)]
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro ell hell
  rw [← Polynomial.C_pow]
  rw [mul_comm (P.coeff ell),transfer_C_mul]

theorem nested_ext_constants (P Q : Nested) (h : ∀u:ℂ,P.eval (C u)=Q.eval (C u)) : P=Q := by
  apply Polynomial.eq_of_infinite_eval_eq
  apply (Set.infinite_range_of_injective (Polynomial.C_injective (R:=ℂ))).mono
  rintro x ⟨u,rfl⟩
  exact h u

noncomputable def a : Nested := C (X:ℂ[X])+X
noncomputable def b : Nested := 1+C (X:ℂ[X])*X
noncomputable def N : Nested := a*b
noncomputable def flowCoordinates : Fin 3→Nested := ![a^2,b^2,C (C 2)*X*N]
noncomputable def clearedH (κ : ℕ) (F : MvPolynomial (Fin 3) ℂ) : Nested :=
  N^κ*MvPolynomial.aeval flowCoordinates F
noncomputable def clearedJ (κ γ : ℕ) (F : MvPolynomial (Fin 3) ℂ) : Nested :=
  C (C (γ:ℂ))*N^(κ-1)*MvPolynomial.aeval flowCoordinates F+
    C (C 2)*X*N^κ*MvPolynomial.aeval flowCoordinates (MvPolynomial.pderiv 2 F)

theorem eval_flowPullback (F : MvPolynomial (Fin 3) ℂ) (u : ℂ) :
    (MvPolynomial.aeval flowCoordinates F).eval (C u)=
      MvPolynomial.aeval ![(X+C u)^2,(1+C u*X)^2,C (2*u)*(X+C u)*(1+C u*X)] F := by
  induction F using MvPolynomial.induction_on with
  | C c => simp [Polynomial.algebraMap_apply]
  | add F G hF hG => simp only [map_add,Polynomial.eval_add,hF,hG]
  | mul_X F i hF =>
    simp only [map_mul,Polynomial.eval_mul,hF,MvPolynomial.aeval_X]
    congr 1
    fin_cases i <;> simp [flowCoordinates,a,b,N,mul_assoc]

theorem eval_clearedH (κ : ℕ) (F : MvPolynomial (Fin 3) ℂ) (u : ℂ) :
    (clearedH κ F).eval (C u)=((X+C u)*(1+C u*X))^κ*
      MvPolynomial.aeval ![(X+C u)^2,(1+C u*X)^2,C (2*u)*(X+C u)*(1+C u*X)] F := by
  simp only [clearedH,Polynomial.eval_mul,Polynomial.eval_pow,eval_flowPullback]
  simp [N,a,b]

theorem h_layers_eq_clearedH (K κ m : ℕ) (F : MvPolynomial (Fin 3) ℂ)
    (hF : F.IsHomogeneous K)
    (hm : (bivarToMarker (Schett.CorrelatedHomogeneousLift.h κ F)).natDegree ≤ m) :
    clearedMarker (2*(K+κ)) m (bivarToMarker (Schett.CorrelatedHomogeneousLift.h κ F))=clearedH κ F := by
  apply nested_ext_constants
  intro u
  rw [eval_clearedMarker _ _ _ hm,eval_bivarToMarker,markerEval_h,
    transport_hPolynomial K κ F hF,eval_clearedH]

theorem eval_clearedJ (κ γ : ℕ) (F : MvPolynomial (Fin 3) ℂ) (u : ℂ) :
    (clearedJ κ γ F).eval (C u)=
      C (γ:ℂ)*((X+C u)*(1+C u*X))^(κ-1)*
        MvPolynomial.aeval ![(X+C u)^2,(1+C u*X)^2,C (2*u)*(X+C u)*(1+C u*X)] F+
      C (2*u)*((X+C u)*(1+C u*X))^κ*
        MvPolynomial.aeval ![(X+C u)^2,(1+C u*X)^2,C (2*u)*(X+C u)*(1+C u*X)]
          (MvPolynomial.pderiv 2 F) := by
  simp only [clearedJ,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_pow,
    Polynomial.eval_C,Polynomial.eval_X,eval_flowPullback]
  simp [N,a,b,mul_assoc]

theorem j_layers_eq_clearedJ (K κ γ m : ℕ) (F : MvPolynomial (Fin 3) ℂ)
    (hF : F.IsHomogeneous K) (hγ : κ=0→γ=0)
    (hm : (bivarToMarker (Schett.CorrelatedHomogeneousLift.j κ γ F)).natDegree ≤ m) :
    clearedMarker (2*(K+κ)-2) m (bivarToMarker (Schett.CorrelatedHomogeneousLift.j κ γ F))=
      clearedJ κ γ F := by
  apply nested_ext_constants
  intro u
  rw [eval_clearedMarker _ _ _ hm,eval_bivarToMarker,markerEval_j,
    transport_jPolynomial K κ γ F hF hγ,eval_clearedJ]

end Schett.ClearedSourceTransport
