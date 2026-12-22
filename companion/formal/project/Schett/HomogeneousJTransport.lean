import Schett.HomogeneousTransportIdentity

/-! Exact degree-lowered transport of the correlated j source. -/
namespace Schett.HomogeneousJTransport

open Polynomial Schett.PhysicalFlow Schett.HomogeneousTransportIdentity

noncomputable def jPolynomial (κ γ : ℕ) (F : MvPolynomial (Fin 3) ℂ) (lam : ℂ) : ℂ[X] :=
  C (γ:ℂ)*hPolynomial (κ-1) F lam+C (2*lam)*hPolynomial κ (MvPolynomial.pderiv 2 F) lam

theorem transport_jPolynomial (K κ γ : ℕ) (F : MvPolynomial (Fin 3) ℂ)
    (hF : F.IsHomogeneous K) (hγ : κ=0→γ=0) (lam u : ℂ) :
    transfer (2*(K+κ)-2) u (jPolynomial κ γ F lam)=
      C (γ:ℂ)*((X+C u)*(1+C u*X))^(κ-1)*
        MvPolynomial.aeval ![(X+C u)^2,(1+C u*X)^2,C (2*lam)*(X+C u)*(1+C u*X)] F+
      C (2*lam)*((X+C u)*(1+C u*X))^κ*
        MvPolynomial.aeval ![(X+C u)^2,(1+C u*X)^2,C (2*lam)*(X+C u)*(1+C u*X)]
          (MvPolynomial.pderiv 2 F) := by
  have hfirst : transfer (2*(K+κ)-2) u (C (γ:ℂ)*hPolynomial (κ-1) F lam)=
      C (γ:ℂ)*((X+C u)*(1+C u*X))^(κ-1)*
        MvPolynomial.aeval ![(X+C u)^2,(1+C u*X)^2,C (2*lam)*(X+C u)*(1+C u*X)] F := by
    by_cases hκ : κ=0
    · simp [hγ hκ]
    · have hp : 2*(K+κ)-2=2*(K+(κ-1)) := by omega
      rw [transfer_C_mul,hp,transport_hPolynomial K (κ-1) F hF]
      ring
  have hsecond : transfer (2*(K+κ)-2) u (C (2*lam)*hPolynomial κ (MvPolynomial.pderiv 2 F) lam)=
      C (2*lam)*((X+C u)*(1+C u*X))^κ*
        MvPolynomial.aeval ![(X+C u)^2,(1+C u*X)^2,C (2*lam)*(X+C u)*(1+C u*X)]
          (MvPolynomial.pderiv 2 F) := by
    by_cases hK : K=0
    · have hder := Schett.CorrelatedHomogeneousLift.pderiv_zero_of_homogeneous_zero F
        (by simpa only [hK] using hF) 2
      simp [hder,hPolynomial]
    · have hp : 2*(K+κ)-2=2*(K-1+κ) := by omega
      rw [transfer_C_mul,hp,transport_hPolynomial (K-1) κ _ hF.pderiv]
      ring
  simpa only [jPolynomial,map_add] using congrArg₂ (fun f g:ℂ[X]=>f+g) hfirst hsecond

end Schett.HomogeneousJTransport
