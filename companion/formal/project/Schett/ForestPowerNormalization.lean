import Schett.ForestQuadraticFlow

/-! Exact powers after the finite forest quadratic contraction. -/
namespace Schett.ForestPowerNormalization

open PowerSeries Schett.ForestQuadraticFlow

noncomputable section
set_option backward.isDefEq.respectTransparency false
variable {R : Type*} [Field R] [CharZero R]

theorem cancel_powers (A B : PowerSeries R) (hAB : A*B=1) (m n : ℕ) (hnm : n ≤ m) :
    A^m*B^n=A^(m-n) := by
  have hm : m=n+(m-n) := by omega
  conv_lhs => rw [hm,pow_add]
  calc
    _ = (A*B)^n*A^(m-n) := by rw [mul_pow]; ring
    _ = _ := by rw [hAB]; simp

theorem phi_inverse (rho : R) (hrho : rho≠0) : (phi rho)⁻¹=NInv rho*g^2 := by
  apply (PowerSeries.inv_eq_iff_mul_eq_one (by simpa using hrho)).mpr
  calc
    _ = (N rho*NInv rho)*(g*gInv)^2 := by unfold phi; ring
    _ = _ := by rw [N_mul_inv rho hrho,g_mul_inv]; ring

/-- Exact all-nonnegative exponent simplification; both original side indices
are kept, so this does not replace the degree-A side by a degree-K source. -/
theorem lambda_phi_powers (rho : R) (hrho : rho≠0) (b alpha k l m : ℕ) (hm : m≤b+alpha) :
    lam₁ rho^(b+alpha+2*k+1)*lam₂ rho^(b+alpha+2*l+1)*(phi rho)⁻¹^(m+1)=
      (C rho+X)^(2*k)*(1+C rho*X)^(2*l)*N rho^(b+alpha-m)*
        gInv^(2*(b+alpha+k+l-m)) := by
  let S := b+alpha+1
  have h₁ : b+alpha+2*k+1=S+2*k := by omega
  have h₂ : b+alpha+2*l+1=S+2*l := by omega
  have hlam : lam₁ rho*lam₂ rho=N rho*gInv^2 := by unfold lam₁ lam₂ N; ring
  have hN := cancel_powers (N rho) (NInv rho) (N_mul_inv rho hrho) S (m+1) (by dsimp [S]; omega)
  have hG := cancel_powers (gInv : PowerSeries R) g inv_mul_g (2*S+2*k+2*l) (2*(m+1)) (by dsimp [S]; omega)
  have hSn : S-(m+1)=b+alpha-m := by dsimp [S]; omega
  have hGn : (2*S+2*k+2*l)-2*(m+1)=2*(b+alpha+k+l-m) := by dsimp [S]; omega
  rw [h₁,h₂,pow_add,pow_add,phi_inverse rho hrho]
  calc
    _ = (lam₁ rho*lam₂ rho)^S*lam₁ rho^(2*k)*lam₂ rho^(2*l)*(NInv rho*g^2)^(m+1) := by
      rw [mul_pow]
      ring
    _ = (C rho+X)^(2*k)*(1+C rho*X)^(2*l)*(N rho^S*NInv rho^(m+1))*
        (gInv^(2*S+2*k+2*l)*g^(2*(m+1))) := by
      rw [hlam]
      unfold lam₁ lam₂
      simp only [mul_pow,← pow_mul,pow_add]
      ring
    _ = _ := by rw [hN,hG,hSn,hGn]

end
end Schett.ForestPowerNormalization
