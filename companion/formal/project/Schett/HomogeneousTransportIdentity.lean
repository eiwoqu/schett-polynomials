import Schett.PhysicalFlow
import Schett.CorrelatedHomogeneousLift
import Mathlib.Algebra.Polynomial.Homogenize

/-! Polynomial homogeneous transport for the actual h-source. Both marker and
Möbius parameter remain arbitrary; no square-root or rational input is used. -/
set_option maxHeartbeats 800000

namespace Schett.HomogeneousTransportIdentity

open Polynomial Finset
open Schett.PhysicalFlow

noncomputable def hPolynomial (κ : ℕ) (F : MvPolynomial (Fin 3) ℂ) (lam : ℂ) : ℂ[X] :=
  X^κ*MvPolynomial.aeval ![X^2,1,C (2*lam)*X] F

noncomputable def binaryCoordinates (lam : ℂ) : Fin 3→MvPolynomial (Fin 2) ℂ :=
  ![MvPolynomial.X 0^2,MvPolynomial.X 1^2,
    MvPolynomial.C (2*lam)*MvPolynomial.X 0*MvPolynomial.X 1]

noncomputable def homogeneousH (κ : ℕ) (F : MvPolynomial (Fin 3) ℂ) (lam : ℂ) :
    MvPolynomial (Fin 2) ℂ :=
  (MvPolynomial.X 0*MvPolynomial.X 1)^κ*MvPolynomial.aeval (binaryCoordinates lam) F

 theorem coordinates_homogeneous (lam : ℂ) (i : Fin 3) :
    (binaryCoordinates lam i).IsHomogeneous 2 := by
  fin_cases i
  · exact MvPolynomial.isHomogeneous_X_pow 0 2
  · exact MvPolynomial.isHomogeneous_X_pow 1 2
  · simpa [binaryCoordinates] using
      (((MvPolynomial.isHomogeneous_C (Fin 2) (2*lam)).mul
        (MvPolynomial.isHomogeneous_X ℂ 0)).mul (MvPolynomial.isHomogeneous_X ℂ 1))

 theorem homogeneousH_homogeneous (K κ : ℕ) (F : MvPolynomial (Fin 3) ℂ)
    (hF : F.IsHomogeneous K) (lam : ℂ) : (homogeneousH κ F lam).IsHomogeneous (2*(K+κ)) := by
  have hN : (MvPolynomial.X 0*MvPolynomial.X 1: MvPolynomial (Fin 2) ℂ).IsHomogeneous 2 :=
    (MvPolynomial.isHomogeneous_X ℂ 0).mul (MvPolynomial.isHomogeneous_X ℂ 1)
  have h := (hN.pow κ).mul (hF.aeval (binaryCoordinates lam) (coordinates_homogeneous lam))
  simpa only [homogeneousH,Nat.mul_add,Nat.add_comm] using h

 theorem specialize_homogeneousH (κ : ℕ) (F : MvPolynomial (Fin 3) ℂ) (lam : ℂ) :
    MvPolynomial.aeval ![(X:ℂ[X]),1] (homogeneousH κ F lam)=hPolynomial κ F lam := by
  have he : (MvPolynomial.aeval ![(X:ℂ[X]),1]).comp
      (MvPolynomial.aeval (binaryCoordinates lam))=
      MvPolynomial.aeval ![X^2,1,C (2*lam)*X] := by
    apply MvPolynomial.algHom_ext
    intro i
    fin_cases i <;> simp [binaryCoordinates]
  simp only [homogeneousH,map_mul,map_pow,MvPolynomial.aeval_X,
    Matrix.cons_val_zero,Matrix.cons_val_one,mul_one,hPolynomial]
  have heF := AlgHom.congr_fun he F
  simp only [AlgHom.comp_apply] at heF
  rw [heF]
  simp only [Polynomial.C_mul]

 theorem hPolynomial_homogenize (K κ : ℕ) (F : MvPolynomial (Fin 3) ℂ)
    (hF : F.IsHomogeneous K) (lam : ℂ) :
    (hPolynomial κ F lam).homogenize (2*(K+κ))=homogeneousH κ F lam :=
  Polynomial.homogenize_eq_of_isHomogeneous (homogeneousH_homogeneous K κ F hF lam)
    (specialize_homogeneousH κ F lam)

 theorem transfer_monomial (p d : ℕ) (u c : ℂ) :
    transfer p u (Polynomial.monomial d c)=
      if d≤p then C c*(X+C u)^d*(1+C u*X)^(p-d) else 0 := by
  change (∑ k∈range (p+1),C ((Polynomial.monomial d c).coeff k)*
    (X+C u)^k*(1+C u*X)^(p-k))=_
  by_cases hd : d≤p <;>
    simp [Polynomial.coeff_monomial,apply_ite,ite_mul,Finset.mem_range,
      Nat.lt_succ_iff,hd,Nat.not_lt.mpr]

 theorem transfer_eq_homogenize (p : ℕ) (u : ℂ) (f : ℂ[X]) :
    transfer p u f=MvPolynomial.aeval ![X+C u,1+C u*X] (f.homogenize p) := by
  induction f using Polynomial.induction_on' with
  | add f g hf hg => simp only [map_add,Polynomial.homogenize_add,hf,hg]
  | monomial d c =>
    rw [transfer_monomial]
    by_cases hd : d≤p
    · rw [ite_eq_left hd,Polynomial.homogenize_monomial hd]
      simp [MvPolynomial.aeval_monomial,Finsupp.prod_fintype,Fin.prod_univ_two,mul_assoc]
    · rw [ite_eq_right hd,Polynomial.homogenize_monomial_of_lt (by omega),map_zero]

 theorem transport_hPolynomial (K κ : ℕ) (F : MvPolynomial (Fin 3) ℂ)
    (hF : F.IsHomogeneous K) (lam u : ℂ) :
    transfer (2*(K+κ)) u (hPolynomial κ F lam)=
      ((X+C u)*(1+C u*X))^κ*
        MvPolynomial.aeval ![(X+C u)^2,(1+C u*X)^2,C (2*lam)*(X+C u)*(1+C u*X)] F := by
  rw [transfer_eq_homogenize,hPolynomial_homogenize K κ F hF]
  have he : (MvPolynomial.aeval ![X+C u,1+C u*X]).comp
      (MvPolynomial.aeval (binaryCoordinates lam))=
      MvPolynomial.aeval ![(X+C u)^2,(1+C u*X)^2,C (2*lam)*(X+C u)*(1+C u*X)] := by
    apply MvPolynomial.algHom_ext
    intro i
    fin_cases i <;> simp [binaryCoordinates]
  simp only [homogeneousH,map_mul,map_pow,MvPolynomial.aeval_X,
    Matrix.cons_val_zero,Matrix.cons_val_one]
  have heF := AlgHom.congr_fun he F
  simp only [AlgHom.comp_apply] at heF
  rw [heF]
  simp only [Polynomial.C_mul]

end Schett.HomogeneousTransportIdentity
