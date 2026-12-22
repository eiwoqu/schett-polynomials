import Schett.ForestSideTransform
import Schett.ForestJacobianCompression
import Schett.FormalCoefficientChange

/-! Explicit quadratic-root parametrisation and exact forest Jacobian.
All identities are formal power series; no analytic branch is assumed. -/
namespace Schett.ForestQuadraticFlow

open PowerSeries

noncomputable section
set_option backward.isDefEq.respectTransparency false
variable {R : Type*} [Field R] [CharZero R]

def g : PowerSeries R := 1-X^2
def gInv : PowerSeries R := (g : PowerSeries R)⁻¹
def N (rho : R) : PowerSeries R := (C rho+X)*(1+C rho*X)
def phi (rho : R) : PowerSeries R := N rho*gInv^2
def activity (rho : R) : PowerSeries R := X*phi rho
def lam₁ (rho : R) : PowerSeries R := (C rho+X)*gInv
def mu₁ (rho : R) : PowerSeries R := -X*(1+C rho*X)*gInv
def lam₂ (rho : R) : PowerSeries R := (1+C rho*X)*gInv
def mu₂ (rho : R) : PowerSeries R := -X*(C rho+X)*gInv

@[simp] theorem constant_g : constantCoeff (g : PowerSeries R)=1 := by simp [g]
@[simp] theorem constant_N (rho : R) : constantCoeff (N rho)=rho := by simp [N]
@[simp] theorem constant_phi (rho : R) : constantCoeff (phi rho)=rho := by
  simp [phi,gInv,PowerSeries.constantCoeff_inv]
@[simp] theorem g_mul_inv : (g : PowerSeries R)*gInv=1 :=
  PowerSeries.mul_inv_cancel _ (by simp)
@[simp] theorem inv_mul_g : (gInv : PowerSeries R)*g=1 :=
  PowerSeries.inv_mul_cancel _ (by simp)

/-- The coefficient substitution has invertible linear coefficient rho. -/
def phiUnit (rho : R) (hrho : rho≠0) : (PowerSeries R)ˣ where
  val := phi rho
  inv := (phi rho)⁻¹
  val_inv := PowerSeries.mul_inv_cancel _ (by simpa using hrho)
  inv_val := PowerSeries.inv_mul_cancel _ (by simpa using hrho)

theorem lam₁_mu₁_sum (rho : R) : lam₁ rho+mu₁ rho=C rho := by
  calc
    _ = C rho*((g : PowerSeries R)*gInv) := by unfold lam₁ mu₁ g; ring
    _ = _ := by rw [g_mul_inv]; ring

theorem lam₂_mu₂_sum (rho : R) : lam₂ rho+mu₂ rho=1 := by
  calc
    _ = (g : PowerSeries R)*gInv := by unfold lam₂ mu₂ g; ring
    _ = _ := g_mul_inv

theorem lam₁_mu₁_product (rho : R) : lam₁ rho*mu₁ rho= -activity rho := by
  unfold lam₁ mu₁ activity phi N
  ring

theorem lam₂_mu₂_product (rho : R) : lam₂ rho*mu₂ rho= -activity rho := by
  unfold lam₂ mu₂ activity phi N
  ring

@[simp] theorem constant_mu₁ (rho : R) : constantCoeff (mu₁ rho)=0 := by simp [mu₁]
@[simp] theorem constant_mu₂ (rho : R) : constantCoeff (mu₂ rho)=0 := by simp [mu₂]

/-- Explicit derivative of the common quadratic activity. -/
theorem derivative_activity (rho : R) :
    derivative (activity rho)=(N rho+X*derivative (N rho))*gInv^2+
      4*X^2*N rho*gInv^3 := by
  unfold activity phi gInv
  rw [Derivation.leibniz,derivative_X,Derivation.leibniz,derivative_pow,derivative_inv']
  simp only [smul_eq_mul]
  simp only [g,map_sub,derivative_one,derivative_pow,derivative_X,
    Nat.cast_ofNat,Nat.sub_self,pow_one,mul_one,zero_sub]
  ring

/-- The two Binet discriminants cancel the coefficient-change Jacobian. -/
theorem discriminant_jacobian (rho : R) :
    (lam₁ rho-mu₁ rho)*(lam₂ rho-mu₂ rho)=g*derivative (activity rho) := by
  have hdN : derivative (N rho)=C rho*(C rho+X)+(1+C rho*X) := by
    simp [N,Derivation.leibniz,smul_eq_mul,derivative_one]
    ring
  rw [derivative_activity,hdN]
  calc
    _ = (((N rho+X*(C rho*(C rho+X)+(1+C rho*X)))*g+4*X^2*N rho)*gInv^2) := by
      unfold lam₁ mu₁ lam₂ mu₂ N g
      ring
    _ = _ := by
      have h₁ : (g : PowerSeries R)*gInv^3=gInv^2 := by
        calc
          _ = (g*gInv)*gInv^2 := by ring
          _ = _ := by rw [g_mul_inv]; ring
      calc
        _ = (N rho+X*(C rho*(C rho+X)+(1+C rho*X)))*g*gInv^2+4*X^2*N rho*gInv^2 := by ring
        _ = g*((N rho+X*(C rho*(C rho+X)+(1+C rho*X)))*gInv^2)+4*X^2*N rho*(g*gInv^3) := by rw [h₁]; ring
        _ = _ := by ring

def NInv (rho : R) : PowerSeries R := (N rho)⁻¹

theorem N_mul_inv (rho : R) (hrho : rho≠0) : N rho*NInv rho=1 :=
  PowerSeries.mul_inv_cancel _ (by simpa using hrho)

def ratio₁ (rho : R) : PowerSeries R := X*(1+C rho*X)^2*NInv rho
def ratio₂ (rho : R) : PowerSeries R := X*(C rho+X)^2*NInv rho
/-- The remaining distinguished-row Jacobian, with its exact negative correction. -/
def j (rho : R) : PowerSeries R := 1-X*derivative (N rho)*NInv rho-4*X^2*gInv

theorem ratio_product (rho : R) (hrho : rho≠0) : ratio₁ rho*ratio₂ rho=X^2 := by
  calc
    _ = X^2*(N rho*NInv rho)^2 := by unfold ratio₁ ratio₂ N; ring
    _ = _ := by rw [N_mul_inv rho hrho]; ring

theorem ratio_jacobian (rho : R) (hrho : rho≠0) :
    1-ratio₁ rho-ratio₂ rho-3*X^2=g*j rho := by
  have hdN : derivative (N rho)=C rho*(C rho+X)+(1+C rho*X) := by
    simp [N,Derivation.leibniz,smul_eq_mul,derivative_one]
    ring
  have hr : ratio₁ rho+ratio₂ rho=2*X^2+X*g*derivative (N rho)*NInv rho := by
    calc
      _ = 2*X^2*(N rho*NInv rho)+X*g*derivative (N rho)*NInv rho := by
        rw [hdN]
        unfold ratio₁ ratio₂ N g
        ring
      _ = _ := by rw [N_mul_inv rho hrho]; ring
  calc
    _ = 1-(ratio₁ rho+ratio₂ rho)-3*X^2 := by ring
    _ = 1-(2*X^2+X*g*derivative (N rho)*NInv rho)-3*X^2 := by rw [hr]
    _ = _ := by
      unfold j
      have hgi : (g : PowerSeries R)*gInv=1 := g_mul_inv
      calc
        _ = g-X*g*derivative (N rho)*NInv rho-4*X^2*(g*gInv) := by rw [hgi]; unfold g; ring
        _ = _ := by ring

/-- Literal manuscript identity j*N=rho*g-4*t^2*N/g. -/
theorem j_times_N (rho : R) (hrho : rho≠0) :
    j rho*N rho=C rho*g-4*X^2*N rho*gInv := by
  have hdN : derivative (N rho)=C rho*(C rho+X)+(1+C rho*X) := by
    simp [N,Derivation.leibniz,smul_eq_mul,derivative_one]
    ring
  calc
    _ = N rho-X*derivative (N rho)*(N rho*NInv rho)-4*X^2*N rho*gInv := by unfold j; ring
    _ = _ := by rw [N_mul_inv rho hrho,hdN]; unfold N g; ring

/-- The full scalar Good kernel, including S and its Euler companion,
reduces to the actual distinguished-row Jacobian. -/
theorem good_kernel_jacobian (rho : R) (hrho : rho≠0) (s p : PowerSeries R) :
    Schett.ForestJacobianCompression.kernel s p 1 1 (ratio₁ rho) (ratio₂ rho)=g*(s+p*j rho) := by
  calc
    _ = s*(1-ratio₁ rho*ratio₂ rho)+p*(1-ratio₁ rho-ratio₂ rho-3*(ratio₁ rho*ratio₂ rho)) := by
      unfold Schett.ForestJacobianCompression.kernel
      ring
    _ = s*(1-X^2)+p*(g*j rho) := by rw [ratio_product rho hrho,ratio_jacobian rho hrho]
    _ = _ := by unfold g; ring

/-- The exact coefficient-change API specialised to the quadratic activity. -/
theorem activity_coefficient_change (rho : R) (hrho : rho≠0) (m : ℕ) (F : Polynomial R) :
    coeff m (Polynomial.aeval (activity rho) F*(phi rho)⁻¹^m*
      Schett.FormalCoefficientChange.jacobian (phiUnit rho hrho))=F.coeff m := by
  have h := Schett.FormalCoefficientChange.polynomial_change (phiUnit rho hrho) m F
  change coeff m (Polynomial.aeval (activity rho) F*(phi rho)⁻¹^m*
    Schett.FormalCoefficientChange.jacobian (phiUnit rho hrho))=F.coeff m at h
  exact h

/-- The ordinary coefficient-change Jacobian differs from the remaining
Good-row Jacobian j; this identity is the cancellation between them. -/
theorem phi_times_jacobian (rho : R) (hrho : rho≠0) :
    phi rho*Schett.FormalCoefficientChange.jacobian (phiUnit rho hrho)=derivative (activity rho) := by
  have hi : phi rho*(phi rho)⁻¹=1 := PowerSeries.mul_inv_cancel _ (by simpa using hrho)
  change phi rho*(1+X*derivative (phi rho)*(phi rho)⁻¹)=derivative (X*phi rho)
  rw [Derivation.leibniz,derivative_X]
  simp only [smul_eq_mul,mul_one]
  calc
    _ = phi rho+X*derivative (phi rho)*(phi rho*(phi rho)⁻¹) := by ring
    _ = _ := by rw [hi]; ring

/-- The Binet discriminants equal g*phi times the coefficient-change Jacobian. -/
theorem discriminant_unit_jacobian (rho : R) (hrho : rho≠0) :
    (lam₁ rho-mu₁ rho)*(lam₂ rho-mu₂ rho)=
      g*phi rho*Schett.FormalCoefficientChange.jacobian (phiUnit rho hrho) := by
  rw [discriminant_jacobian,← phi_times_jacobian rho hrho]
  ring

/-- Exact cancellation of both discriminants against the activity Jacobian. -/
theorem cancel_discriminants (rho : R) (hrho : rho≠0) :
    g*Schett.FormalCoefficientChange.jacobian (phiUnit rho hrho)*
      ((lam₁ rho-mu₁ rho)*(lam₂ rho-mu₂ rho))⁻¹=(phi rho)⁻¹ := by
  let d := (lam₁ rho-mu₁ rho)*(lam₂ rho-mu₂ rho)
  have hd : constantCoeff d≠0 := by simpa [d,lam₁,lam₂,mu₁,mu₂,gInv] using hrho
  have hdi : d*d⁻¹=1 := PowerSeries.mul_inv_cancel _ hd
  have hpi : phi rho*(phi rho)⁻¹=1 := PowerSeries.mul_inv_cancel _ (by simpa using hrho)
  have hdne : d≠0 := by intro hz; exact hd (by rw [hz]; simp)
  apply mul_left_cancel₀ hdne
  change d*(g*Schett.FormalCoefficientChange.jacobian (phiUnit rho hrho)*d⁻¹)=d*(phi rho)⁻¹
  calc
    _ = g*Schett.FormalCoefficientChange.jacobian (phiUnit rho hrho)*(d*d⁻¹) := by ring
    _ = g*Schett.FormalCoefficientChange.jacobian (phiUnit rho hrho) := by rw [hdi]; ring
    _ = g*Schett.FormalCoefficientChange.jacobian (phiUnit rho hrho)*(phi rho*(phi rho)⁻¹) := by rw [hpi]; ring
    _ = _ := by rw [show d=g*phi rho*Schett.FormalCoefficientChange.jacobian (phiUnit rho hrho) from
      discriminant_unit_jacobian rho hrho]; ring

end
end Schett.ForestQuadraticFlow
