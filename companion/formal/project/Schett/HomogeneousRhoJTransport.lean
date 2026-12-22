import Schett.HomogeneousJTransport

/-! Exact transport of rho times the correlated j source at full weight. -/
namespace Schett.HomogeneousRhoJTransport
open Polynomial Schett.PhysicalFlow Schett.HomogeneousTransportIdentity
open Schett.HomogeneousJTransport

theorem rho_jPolynomial (κ γ : ℕ) (F : MvPolynomial (Fin 3) ℂ) (lam : ℂ)
    (hγ : κ=0→γ=0) :
    X*jPolynomial κ γ F lam=
      C (γ:ℂ)*hPolynomial κ F lam+
      C (2*lam)*hPolynomial (κ+1) (MvPolynomial.pderiv 2 F) lam := by
  by_cases hκ : κ=0
  · simp [hκ,hγ hκ,jPolynomial,hPolynomial,mul_comm,mul_left_comm,mul_assoc]
  · have he : κ-1+1=κ := by omega
    simp only [jPolynomial,hPolynomial,mul_add]
    rw [pow_succ (X:ℂ[X]) κ]
    have hx : (X:ℂ[X])^(κ-1)*X=X^κ := by rw [← pow_succ,he]
    linear_combination C (γ:ℂ)*MvPolynomial.aeval ![(X:ℂ[X])^2,1,C (2*lam)*X] F*hx

theorem transport_rho_jPolynomial (K κ γ : ℕ) (F : MvPolynomial (Fin 3) ℂ)
    (hF : F.IsHomogeneous K) (hγ : κ=0→γ=0) (lam u : ℂ) :
    transfer (2*(K+κ)) u (X*jPolynomial κ γ F lam)=
      ((X+C u)*(1+C u*X))*(
      C (γ:ℂ)*((X+C u)*(1+C u*X))^(κ-1)*
        MvPolynomial.aeval ![(X+C u)^2,(1+C u*X)^2,C (2*lam)*(X+C u)*(1+C u*X)] F+
      C (2*lam)*((X+C u)*(1+C u*X))^κ*
        MvPolynomial.aeval ![(X+C u)^2,(1+C u*X)^2,C (2*lam)*(X+C u)*(1+C u*X)]
          (MvPolynomial.pderiv 2 F)) := by
  rw [rho_jPolynomial κ γ F lam hγ,map_add,transfer_C_mul,transfer_C_mul,
    transport_hPolynomial K κ F hF]
  have hsecond : transfer (2*(K+κ)) u
      (hPolynomial (κ+1) (MvPolynomial.pderiv 2 F) lam)=
      ((X+C u)*(1+C u*X))^(κ+1)*
        MvPolynomial.aeval ![(X+C u)^2,(1+C u*X)^2,C (2*lam)*(X+C u)*(1+C u*X)]
          (MvPolynomial.pderiv 2 F) := by
    by_cases hK : K=0
    · have hder := Schett.CorrelatedHomogeneousLift.pderiv_zero_of_homogeneous_zero F
        (by simpa only [hK] using hF) 2
      simp [hder,hPolynomial]
    · have hp : 2*(K+κ)=2*(K-1+(κ+1)) := by omega
      rw [hp,transport_hPolynomial (K-1) (κ+1) _ hF.pderiv]
  rw [hsecond,pow_succ ((X+C u)*(1+C u*X)) κ]
  by_cases hκ : κ=0
  · simp only [hκ,hγ hκ,Nat.cast_zero,map_zero,zero_mul,zero_add,pow_zero,mul_one]
    ring
  · have he : κ-1+1=κ := by omega
    have hx : ((X+C u)*(1+C u*X))^(κ-1)*((X+C u)*(1+C u*X))=
        ((X+C u)*(1+C u*X))^κ := by rw [← pow_succ,he]
    linear_combination -C (γ:ℂ)*MvPolynomial.aeval
      ![(X+C u)^2,(1+C u*X)^2,C (2*lam)*(X+C u)*(1+C u*X)] F*hx

end Schett.HomogeneousRhoJTransport
