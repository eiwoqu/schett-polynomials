import Schett.ForestFiniteContraction
import Schett.ForestQuadraticFlow

/-! Exact coefficient contraction of the finite Fibonacci forest kernel,
including the Binet branch remainders. -/
namespace Schett.ForestBinetContraction

open PowerSeries Schett.ThreeTypeGood Schett.ForestSideTransform Schett.ForestQuadraticFlow
open Schett.ForestJacobianCompression Schett.ForestFiniteContraction

noncomputable section
set_option backward.isDefEq.respectTransparency false
variable {R : Type*} [Field R] [CharZero R]

/-- Multiplication by a series unit preserves an X-adic remainder. -/
theorem divide_remainder (delta A B : PowerSeries R) (hdelta : constantCoeff delta≠0)
    (n : ℕ) (h : X^n ∣ delta*A-B) : X^n ∣ A-B*delta⁻¹ := by
  rcases h with ⟨q,hq⟩
  have hi : delta*delta⁻¹=1 := PowerSeries.mul_inv_cancel _ hdelta
  refine ⟨q*delta⁻¹, ?_⟩
  calc
    _ = (delta*A-B)*delta⁻¹ := by
      calc
        _ = A*(delta*delta⁻¹)-B*delta⁻¹ := by rw [hi]; ring
        _ = _ := by ring
    _ = _ := by rw [hq]; ring

/-- Bilinear difference identity for the entire Good kernel. -/
theorem kernel_difference (s p a₁ a₂ d₁ d₂ b₁ b₂ e₁ e₂ : PowerSeries R) :
    kernel s p a₁ a₂ d₁ d₂-kernel s p b₁ b₂ e₁ e₂=
      (a₁-b₁)*((s+p)*a₂-p*d₂)+(d₁-e₁)*(-p*a₂-(s+3*p)*d₂)+
      (a₂-b₂)*((s+p)*b₁-p*e₁)+(d₂-e₂)*(-p*b₁-(s+3*p)*e₁) := by
  unfold kernel
  ring

theorem kernel_remainder (s p a₁ a₂ d₁ d₂ b₁ b₂ e₁ e₂ : PowerSeries R) (n : ℕ)
    (ha₁ : X^n ∣ a₁-b₁) (ha₂ : X^n ∣ a₂-b₂)
    (hd₁ : X^n ∣ d₁-e₁) (hd₂ : X^n ∣ d₂-e₂) :
    X^n ∣ kernel s p a₁ a₂ d₁ d₂-kernel s p b₁ b₂ e₁ e₂ := by
  rw [kernel_difference]
  exact (((dvd_mul_of_dvd_left ha₁ _).add (dvd_mul_of_dvd_left hd₁ _)).add
    (dvd_mul_of_dvd_left ha₂ _)).add (dvd_mul_of_dvd_left hd₂ _)

def delta₁ (rho : R) : PowerSeries R := lam₁ rho-mu₁ rho
def delta₂ (rho : R) : PowerSeries R := lam₂ rho-mu₂ rho
def principalB₁ (rho : R) (n : ℕ) : PowerSeries R := lam₁ rho^(n+1)*(delta₁ rho)⁻¹
def principalB₂ (rho : R) (n : ℕ) : PowerSeries R := lam₂ rho^(n+1)*(delta₂ rho)⁻¹
def principalD₁ (rho : R) (n : ℕ) : PowerSeries R := activity rho*lam₁ rho^(n-1)*(delta₁ rho)⁻¹
def principalD₂ (rho : R) (n : ℕ) : PowerSeries R := activity rho*lam₂ rho^(n-1)*(delta₂ rho)⁻¹

@[simp] theorem constant_delta₁ (rho : R) : constantCoeff (delta₁ rho)=rho := by
  simp [delta₁,lam₁,mu₁,gInv]
@[simp] theorem constant_delta₂ (rho : R) : constantCoeff (delta₂ rho)=1 := by
  simp [delta₂,lam₂,mu₂,gInv]

theorem ordinary₁_remainder (rho : R) (hrho : rho≠0) (n : ℕ) :
    X^(n+1) ∣ (sideB (C rho) n).eval (activity rho)-principalB₁ rho n :=
  divide_remainder _ _ _ (by simpa using hrho) _
    (sideB_remainder _ _ _ _ (lam₁_mu₁_sum rho) (lam₁_mu₁_product rho) (constant_mu₁ rho) n)

theorem ordinary₂_remainder (rho : R) (n : ℕ) :
    X^(n+1) ∣ (sideB (1 : PowerSeries R) n).eval (activity rho)-principalB₂ rho n :=
  divide_remainder _ _ _ (by simp) _
    (sideB_remainder _ _ _ _ (lam₂_mu₂_sum rho) (lam₂_mu₂_product rho) (constant_mu₂ rho) n)

theorem marked₁_remainder (rho : R) (hrho : rho≠0) (n : ℕ) (hn : 0<n) :
    X^n ∣ (sideD (C rho) n).eval (activity rho)-principalD₁ rho n :=
  divide_remainder _ _ _ (by simpa using hrho) _
    (sideD_remainder _ _ _ _ (lam₁_mu₁_sum rho) (lam₁_mu₁_product rho) (constant_mu₁ rho) n hn)

theorem marked₂_remainder (rho : R) (n : ℕ) (hn : 0<n) :
    X^n ∣ (sideD (1 : PowerSeries R) n).eval (activity rho)-principalD₂ rho n :=
  divide_remainder _ _ _ (by simp) _
    (sideD_remainder _ _ _ _ (lam₂_mu₂_sum rho) (lam₂_mu₂_product rho) (constant_mu₂ rho) n hn)

/-- The two marked principal branches are their ordinary branches times the
exact quadratic ratios; no formal square-root division is used. -/
theorem principalD₁_eq (rho : R) (hrho : rho≠0) (n : ℕ) (hn : 0<n) :
    principalD₁ rho n=principalB₁ rho n*ratio₁ rho := by
  have he : lam₁ rho^2*ratio₁ rho=activity rho := by
    calc
      _ = X*N rho*gInv^2*(N rho*NInv rho) := by unfold lam₁ ratio₁ N; ring
      _ = _ := by rw [N_mul_inv rho hrho]; unfold activity phi; ring
  have hn' : n+1=(n-1)+2 := by omega
  unfold principalD₁ principalB₁
  rw [hn',pow_add]
  rw [← he]
  ring

theorem principalD₂_eq (rho : R) (hrho : rho≠0) (n : ℕ) (hn : 0<n) :
    principalD₂ rho n=principalB₂ rho n*ratio₂ rho := by
  have he : lam₂ rho^2*ratio₂ rho=activity rho := by
    calc
      _ = X*N rho*gInv^2*(N rho*NInv rho) := by unfold lam₂ ratio₂ N; ring
      _ = _ := by rw [N_mul_inv rho hrho]; unfold activity phi; ring
  have hn' : n+1=(n-1)+2 := by omega
  unfold principalD₂ principalB₂
  rw [hn',pow_add]
  rw [← he]
  ring

/-- Exact principal-kernel contraction against the coefficient-change factor. -/
theorem principal_kernel_contraction (rho : R) (hrho : rho≠0) (n₁ n₂ m : ℕ)
    (hn₁ : 0<n₁) (hn₂ : 0<n₂) (s p : PowerSeries R) :
    kernel s p (principalB₁ rho n₁) (principalB₂ rho n₂) (principalD₁ rho n₁) (principalD₂ rho n₂)*
      (phi rho)⁻¹^m*Schett.FormalCoefficientChange.jacobian (phiUnit rho hrho)=
      lam₁ rho^(n₁+1)*lam₂ rho^(n₂+1)*(phi rho)⁻¹^(m+1)*(s+p*j rho) := by
  rw [principalD₁_eq rho hrho n₁ hn₁,principalD₂_eq rho hrho n₂ hn₂]
  have hk := kernel_scale s p 1 1 (ratio₁ rho) (ratio₂ rho) (principalB₁ rho n₁) (principalB₂ rho n₂)
  simp only [one_mul] at hk
  have hK : kernel s p (principalB₁ rho n₁) (principalB₂ rho n₂)
      (principalB₁ rho n₁*ratio₁ rho) (principalB₂ rho n₂*ratio₂ rho)=
      g*(s+p*j rho)*principalB₁ rho n₁*principalB₂ rho n₂ := by
    rw [mul_comm (principalB₁ rho n₁) (ratio₁ rho),
      mul_comm (principalB₂ rho n₂) (ratio₂ rho),hk,good_kernel_jacobian rho hrho]
  rw [hK]
  unfold principalB₁ principalB₂ delta₁ delta₂
  have hi : (lam₁ rho-mu₁ rho)⁻¹*(lam₂ rho-mu₂ rho)⁻¹=
      ((lam₁ rho-mu₁ rho)*(lam₂ rho-mu₂ rho))⁻¹ := by rw [PowerSeries.mul_inv_rev]; ring
  calc
    _ = lam₁ rho^(n₁+1)*lam₂ rho^(n₂+1)*(phi rho)⁻¹^m*(s+p*j rho)*
      (g*Schett.FormalCoefficientChange.jacobian (phiUnit rho hrho)*
      ((lam₁ rho-mu₁ rho)⁻¹*(lam₂ rho-mu₂ rho)⁻¹)) := by ring
    _ = _ := by rw [hi,cancel_discriminants rho hrho,pow_succ]; ring

/-- Evaluating the finite side polynomial commutes with its scalar embedding. -/
theorem sideB_eval (v : R) (n : ℕ) (x : PowerSeries R) :
    (sideB (C v) n).eval x=Polynomial.aeval x (sideB v n) := by
  induction n using Nat.twoStepInduction with
  | zero => simp
  | one => simp [Polynomial.algebraMap_apply]
  | more n ih ih1 =>
    simp only [sideB_step,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_C,
      Polynomial.eval_X,map_add,map_mul,Polynomial.aeval_C,Polynomial.aeval_X,ih,ih1]
    rfl

theorem sideD_eval (v : R) (n : ℕ) (x : PowerSeries R) :
    (sideD (C v) n).eval x=Polynomial.aeval x (sideD v n) := by
  cases n with
  | zero => simp
  | succ n =>
    cases n with
    | zero => simp
    | succ n => simp only [show n+1+1=n+2 by omega,sideD_step,Polynomial.eval_mul,
      Polynomial.eval_X,map_mul,Polynomial.aeval_X,sideB_eval]

/-- Exact transformed activity kernel before truncating its Binet branches. -/
theorem activityKernel_eval (rho s p : R) (n₁ n₂ : ℕ) :
    Polynomial.aeval (activity rho) (activityKernel rho 1 s p n₁ n₂)=
      kernel (C s) (C p) ((sideB (C rho) n₁).eval (activity rho))
        ((sideB (1 : PowerSeries R) n₂).eval (activity rho))
        ((sideD (C rho) n₁).eval (activity rho))
        ((sideD (1 : PowerSeries R) n₂).eval (activity rho)) := by
  rw [activityKernel_eq]
  simp only [kernel,map_sub,map_mul,map_add,map_ofNat,Polynomial.aeval_C,
    ← sideB_eval,← sideD_eval,map_one]
  rfl

/-- Generic strict-index forest contraction. This includes the entire B=0
physical branch, where the fixed first internal count is positive. -/
theorem activityKernel_contraction_strict (rho : R) (hrho : rho≠0) (s p : R)
    (n₁ n₂ m : ℕ) (hm₁ : m<n₁) (hm₂ : m<n₂) :
    (activityKernel rho 1 s p n₁ n₂).coeff m=
      coeff m (lam₁ rho^(n₁+1)*lam₂ rho^(n₂+1)*(phi rho)⁻¹^(m+1)*(C s+C p*j rho)) := by
  rw [← activity_coefficient_change rho hrho m,activityKernel_eval]
  have hB₁ := ordinary₁_remainder rho hrho n₁
  have hB₂ := ordinary₂_remainder rho n₂
  have hD₁ := marked₁_remainder rho hrho n₁ (by omega)
  have hD₂ := marked₂_remainder rho n₂ (by omega)
  have hpow₁ : (X : PowerSeries R)^(m+1) ∣ X^(n₁+1) := pow_dvd_pow X (by omega)
  have hpow₂ : (X : PowerSeries R)^(m+1) ∣ X^(n₂+1) := pow_dvd_pow X (by omega)
  have hd₁ : (X : PowerSeries R)^(m+1) ∣ X^n₁ := pow_dvd_pow X (by omega)
  have hd₂ : (X : PowerSeries R)^(m+1) ∣ X^n₂ := pow_dvd_pow X (by omega)
  have hk := kernel_remainder (C s) (C p) _ _ _ _ _ _ _ _ (m+1)
    (hpow₁.trans hB₁) (hpow₂.trans hB₂) (hd₁.trans hD₁) (hd₂.trans hD₂)
  have hkm := (dvd_mul_of_dvd_left hk ((phi rho)⁻¹^m*
    Schett.FormalCoefficientChange.jacobian (phiUnit rho hrho)))
  have hz := PowerSeries.X_pow_dvd_iff.mp hkm m (by omega)
  rw [sub_mul,map_sub,sub_eq_zero] at hz
  have hc := principal_kernel_contraction rho hrho n₁ n₂ m (by omega) (by omega) (C s) (C p)
  rw [← mul_assoc,← mul_assoc] at hz
  rw [hz,hc]

/-- One marked remainder times a zero-constant marked side gains the missing order. -/
theorem mixed_remainder (A B : PowerSeries R) (m : ℕ) (hA : X^m ∣ A) (hB : X ∣ B) :
    X^(m+1) ∣ A*B := by
  rcases hA with ⟨a,ha⟩
  rcases hB with ⟨b,hb⟩
  refine ⟨a*b, ?_⟩
  rw [ha,hb,pow_succ]
  ring

/-- The complete corner kernel has no marked cross term when p=0.
Its marked-product correction still gains an order from the other side. -/
theorem kernel_remainder_zero_companion
    (s a₁ a₂ d₁ d₂ b₁ b₂ e₁ e₂ : PowerSeries R) (m : ℕ)
    (ha₁ : X^(m+1) ∣ a₁-b₁) (ha₂ : X^(m+1) ∣ a₂-b₂)
    (hd₁ : X^m ∣ d₁-e₁) (hd₂ : X^m ∣ d₂-e₂)
    (hD₂ : X ∣ d₂) (hE₁ : X ∣ e₁) :
    X^(m+1) ∣ kernel s 0 a₁ a₂ d₁ d₂-kernel s 0 b₁ b₂ e₁ e₂ := by
  have hA : X^(m+1) ∣ a₁*a₂-b₁*b₂ := by
    have ht := (dvd_mul_of_dvd_left ha₁ a₂).add (ha₂.mul_left b₁)
    convert ht using 1 <;> ring
  have hD : X^(m+1) ∣ d₁*d₂-e₁*e₂ := by
    have h1 := mixed_remainder (d₁-e₁) d₂ m hd₁ hD₂
    have h2 := mixed_remainder (d₂-e₂) e₁ m hd₂ hE₁
    convert h1.add h2 using 1 <;> ring
  have hd := (hA.sub hD).mul_left s
  convert hd using 1 <;> unfold kernel <;> ring

/-- Both actual marked sides vanish at zero activity. -/
theorem marked_eval_zero_constant (v : PowerSeries R) (n : ℕ) (rho : R) :
    constantCoeff ((sideD v n).eval (activity rho))=0 := by
  cases n with
  | zero => simp
  | succ n =>
    cases n with
    | zero => simp
    | succ n => simp [show n+1+1=n+2 by omega,sideD_step,activity]

/-- Exact boundary contraction: the forbidden negative-top side corner is
eliminated by the zero companion, before the Binet truncation. -/
theorem activityKernel_contraction_zero_companion (rho : R) (hrho : rho≠0) (s : R)
    (n₁ n₂ m : ℕ) (hn₁ : 0<n₁) (hn₂ : 0<n₂) (hm₁ : m≤n₁) (hm₂ : m≤n₂) :
    (activityKernel rho 1 s 0 n₁ n₂).coeff m=
      coeff m (lam₁ rho^(n₁+1)*lam₂ rho^(n₂+1)*(phi rho)⁻¹^(m+1)*C s) := by
  rw [← activity_coefficient_change rho hrho m,activityKernel_eval]
  have hB₁ := ordinary₁_remainder rho hrho n₁
  have hB₂ := ordinary₂_remainder rho n₂
  have hD₁ := marked₁_remainder rho hrho n₁ hn₁
  have hD₂ := marked₂_remainder rho n₂ hn₂
  have hpow₁ : (X : PowerSeries R)^(m+1) ∣ X^(n₁+1) := pow_dvd_pow X (by omega)
  have hpow₂ : (X : PowerSeries R)^(m+1) ∣ X^(n₂+1) := pow_dvd_pow X (by omega)
  have hd₁ : (X : PowerSeries R)^m ∣ X^n₁ := pow_dvd_pow X hm₁
  have hd₂ : (X : PowerSeries R)^m ∣ X^n₂ := pow_dvd_pow X hm₂
  have hD : X ∣ (sideD (1 : PowerSeries R) n₂).eval (activity rho) :=
    PowerSeries.X_dvd_iff.mpr (marked_eval_zero_constant _ n₂ rho)
  have hE : X ∣ principalD₁ rho n₁ := PowerSeries.X_dvd_iff.mpr (by simp [principalD₁,activity])
  have hk := kernel_remainder_zero_companion (C s) _ _ _ _ _ _ _ _ m
    (hpow₁.trans hB₁) (hpow₂.trans hB₂) (hd₁.trans hD₁) (hd₂.trans hD₂) hD hE
  have hkm := (dvd_mul_of_dvd_left hk ((phi rho)⁻¹^m*
    Schett.FormalCoefficientChange.jacobian (phiUnit rho hrho)))
  have hz := PowerSeries.X_pow_dvd_iff.mp hkm m (by omega)
  rw [sub_mul,map_sub,sub_eq_zero] at hz
  have hc := principal_kernel_contraction rho hrho n₁ n₂ m hn₁ hn₂ (C s) 0
  rw [← mul_assoc,← mul_assoc] at hz
  simp only [map_zero] 
  rw [hz,hc]
  simp

/-- Complete nonempty-first-row contraction, with the corner guard derived
from the actual companion binomial instead of assumed independently. -/
theorem activityKernel_contraction (rho : R) (hrho : rho≠0)
    (d m B l₁ l₂ : ℕ) (hb : 0<d+m) (hrow : 0<d+B) :
    (activityKernel rho 1 (markedChoose (d+B) B : R) ((d+B-1).choose B : R)
      (l₁+d+m) (l₂+d+m)).coeff m=
      coeff m (lam₁ rho^(l₁+d+m+1)*lam₂ rho^(l₂+d+m+1)*(phi rho)⁻¹^(m+1)*
        (C (markedChoose (d+B) B : R)+C ((d+B-1).choose B : R)*j rho)) := by
  by_cases hd : 0<d
  · exact activityKernel_contraction_strict rho hrho _ _ _ _ _ (by omega) (by omega)
  · have hd0 : d=0 := by omega
    have hB : 0<B := by omega
    subst d
    have hp : (0+B-1).choose B=0 := Nat.choose_eq_zero_of_lt (by omega)
    rw [hp]
    simpa only [Nat.cast_zero,map_zero,zero_mul,add_zero] using
      activityKernel_contraction_zero_companion rho hrho (markedChoose (0+B) B : R)
        (l₁+0+m) (l₂+0+m) m (by omega) (by omega) (by omega) (by omega)

/-- The actual fixed-first-count finite forest sum after the exact Good,
Fibonacci, coefficient-change and Jacobian contractions. -/
theorem fixed_forest_binet (rho : R) (hrho : rho≠0)
    (d m B l₁ l₂ : ℕ) (hb : 0<d+m) (hrow : 0<d+B) :
    (∑ t : Schett.ForestGood.Counts (d+m), if t.val 0=d then
      (completeKernel d B (l₁+t.val 0+t.val 2) (l₂+t.val 0+t.val 1) (t.val 1) (t.val 2) : R)*
        rho^(l₁+(d+m)-2*t.val 1)
      else 0)=
      coeff m (lam₁ rho^(l₁+d+m+1)*lam₂ rho^(l₂+d+m+1)*(phi rho)⁻¹^(m+1)*
        (C (markedChoose (d+B) B : R)+C ((d+B-1).choose B : R)*j rho)) := by
  have hf := fixed_forest_contraction rho (1 : R) d m B l₁ l₂ hrow
  simp only [one_pow,mul_one] at hf
  rw [hf,activityKernel_contraction rho hrho d m B l₁ l₂ hb hrow]

end
end Schett.ForestBinetContraction
