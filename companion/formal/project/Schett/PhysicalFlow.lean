import Schett.FiniteKernelTransfer
import Schett.FiniteCoefficientFunctional

/-! Exact parameter-retaining finite flow of the actual spectral endomorphism. -/
namespace Schett.PhysicalFlow

open Polynomial RealRooted Finset
open Schett.FiniteDifferentialTransfer Schett.FiniteSymbolTransfer
open Schett.FiniteKernelTransfer Schett.MeixnerSpectral
open Schett.KernelEuler Schett.KernelCoefficients

/-- The finite homogeneous Möbius transport. The parameter u is arbitrary. -/
noncomputable def transfer (p : ℕ) (u : ℂ) : ℂ[X]→ₗ[ℂ]ℂ[X] where
  toFun f := ∑ d ∈ range (p+1), C (f.coeff d)*(X+C u)^d*(1+C u*X)^(p-d)
  map_add' f g := by
    simp only [coeff_add, map_add, add_mul, Finset.sum_add_distrib]
  map_smul' c f := by
    simp only [Polynomial.smul_eq_C_mul, coeff_C_mul, RingHom.id_apply, map_mul, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro d hd
    ring

theorem transfer_C_mul (p : ℕ) (u c : ℂ) (f : ℂ[X]) :
    transfer p u (C c*f)=C c*transfer p u f := by
  simpa only [Polynomial.smul_eq_C_mul] using (transfer p u).map_smul c f

theorem transfer_X_pow (p d : ℕ) (u : ℂ) (hd : d≤p) :
    transfer p u (X^d)=(X+C u)^d*(1+C u*X)^(p-d) := by
  classical
  change (∑ k ∈ range (p+1), C ((X^d : ℂ[X]).coeff k)*(X+C u)^k*(1+C u*X)^(p-k))=_
  simp [coeff_X_pow, Finset.mem_range, hd]

@[simp] theorem transfer_seed (p : ℕ) (u : ℂ) :
    transfer p u (X^p)=(X+C u)^p := by simpa using transfer_X_pow p p u le_rfl

theorem weighted_leibniz (d e : ℕ) (f g : ℂ[X]) :
    vectorField (d+e) (f*g)=vectorField d f*g+f*vectorField e g := by
  simp only [vectorField, Polynomial.derivative_mul, Nat.cast_add, map_add]
  ring

theorem vectorField_shifted_pow (d : ℕ) (u : ℂ) :
    vectorField d ((X+C u)^d)=C (d : ℂ)*(X+C u)^(d-1)*(1+C u*X) := by
  cases d with
  | zero => simp [vectorField]
  | succ k =>
    unfold vectorField
    rw [Polynomial.derivative_pow]
    simp only [Polynomial.derivative_add, Polynomial.derivative_X,
      Polynomial.derivative_C, add_zero, mul_one, Nat.succ_sub_one]
    rw [pow_succ]
    ring

theorem vectorField_reciprocal_pow (d : ℕ) (u : ℂ) :
    vectorField d ((1+C u*X)^d)=C (d : ℂ)*(1+C u*X)^(d-1)*(X+C u) := by
  cases d with
  | zero => simp [vectorField]
  | succ k =>
    unfold vectorField
    rw [Polynomial.derivative_pow]
    simp only [Polynomial.derivative_add, Polynomial.derivative_one,
      Polynomial.derivative_mul, Polynomial.derivative_C, Polynomial.derivative_X,
      zero_mul, zero_add, mul_one, Nat.succ_sub_one]
    rw [pow_succ]
    ring

theorem vectorField_binomial_basis (p d : ℕ) (u : ℂ) (hd : d≤p) :
    vectorField p ((X+C u)^d*(1+C u*X)^(p-d))=
      C (d : ℂ)*(X+C u)^(d-1)*(1+C u*X)^(p-d+1)+
      C ((p-d : ℕ) : ℂ)*(X+C u)^(d+1)*(1+C u*X)^(p-d-1) := by
  have hp : d+(p-d)=p := by omega
  calc
    _ = vectorField (d+(p-d)) ((X+C u)^d*(1+C u*X)^(p-d)) := by rw [hp]
    _ = vectorField d ((X+C u)^d)*(1+C u*X)^(p-d)+
        (X+C u)^d*vectorField (p-d) ((1+C u*X)^(p-d)) := weighted_leibniz _ _ _ _
    _ = _ := by rw [vectorField_shifted_pow, vectorField_reciprocal_pow]; simp only [pow_succ]; ring

theorem vectorField_X_pow_of_le (p d : ℕ) (hd : d≤p) :
    vectorField p (X^d)=C (d : ℂ)*X^(d-1)+C ((p-d : ℕ) : ℂ)*X^(d+1) := by
  cases d with
  | zero => simp [vectorField]
  | succ k =>
    unfold vectorField
    rw [Polynomial.derivative_X_pow]
    simp only [Nat.succ_sub_one, Nat.cast_sub hd, map_sub]
    simp only [pow_succ]
    ring

theorem transfer_intertwines_X_pow (p d : ℕ) (u : ℂ) (hd : d≤p) :
    vectorField p (transfer p u (X^d))=transfer p u (vectorField p (X^d)) := by
  have hprev : C (d : ℂ)*transfer p u (X^(d-1))=
      C (d : ℂ)*(X+C u)^(d-1)*(1+C u*X)^(p-d+1) := by
    by_cases hd0 : d=0
    · simp [hd0]
    · rw [transfer_X_pow p (d-1) u (by omega), show p-(d-1)=p-d+1 by omega]
      ring
  have hnext : C ((p-d : ℕ) : ℂ)*transfer p u (X^(d+1))=
      C ((p-d : ℕ) : ℂ)*(X+C u)^(d+1)*(1+C u*X)^(p-d-1) := by
    by_cases hnext : d+1≤p
    · rw [transfer_X_pow p (d+1) u hnext, show p-(d+1)=p-d-1 by omega]
      ring
    · have heq : d=p := by omega
      simp [heq]
  rw [transfer_X_pow p d u hd, vectorField_binomial_basis p d u hd,
    vectorField_X_pow_of_le p d hd, map_add, transfer_C_mul, transfer_C_mul, hprev, hnext]

theorem transfer_intertwines (p : ℕ) (u : ℂ) (f : ℂ[X]) (hf : f.natDegree≤p) :
    vectorField p (transfer p u f)=transfer p u (vectorField p f) := by
  have hrepr := f.as_sum_range_C_mul_X_pow' (n:=p+1) (by omega)
  change vectorFieldLinear p (transfer p u f)=transfer p u (vectorFieldLinear p f)
  conv_lhs => rw [hrepr]
  conv_rhs => rw [hrepr]
  simp only [map_sum]
  apply Finset.sum_congr rfl
  intro d hd
  have hdle : d≤p := by simpa only [Finset.mem_range, Nat.lt_succ_iff] using hd
  change vectorField p (transfer p u (C (f.coeff d)*X^d))=
    transfer p u (vectorField p (C (f.coeff d)*X^d))
  rw [transfer_C_mul, vectorField_C_mul, vectorField_C_mul, transfer_C_mul,
    transfer_intertwines_X_pow p d u hdle]

theorem applySymbol_R_add_two (p : ℕ) (q : ℝ) (n : ℕ) (g : ℂ[X]) :
    applySymbol p (R q (n+2)) g=vectorField p (applySymbol p (R q (n+1)) g)+
      C (((n+1 : ℕ) : ℂ)*((n : ℂ)+(q : ℂ)))*applySymbol p (R q n) g := by
  rw [R_add_two, applySymbol_add, applySymbol_mul, applySymbol_X,
    applySymbol_mul, applySymbol_C]

theorem pushForward_R_add_two (p : ℕ) (q : ℝ) (n : ℕ) :
    pushForward p (R q (n+2))=vectorField p (pushForward p (R q (n+1)))+
      C (((n+1 : ℕ) : ℂ)*((n : ℂ)+(q : ℂ)))*pushForward p (R q n) :=
  applySymbol_R_add_two p q n (X^p)

/-- Pure degree control, without a stability premise on the spectral polynomial. -/
theorem pushForward_R_degree_le (p : ℕ) (q : ℝ) (n : ℕ) :
    (pushForward p (R q n)).natDegree≤p := by
  induction n using Nat.twoStepInduction with
  | zero => simp [pushForward]
  | one =>
    simp only [R_one, pushForward, applySymbol_X]
    exact vectorField_degree_le p (X^p) (by simp)
  | more n ih ih_succ =>
    rw [pushForward_R_add_two]
    exact (natDegree_add_le _ _).trans (max_le
      (vectorField_degree_le p _ ih_succ) ((natDegree_C_mul_le _ _).trans ih))

/-- Actual functional calculus on (rho+u)^p; u remains arbitrary throughout. -/
theorem applySymbol_R_transfer (p : ℕ) (q : ℝ) (n : ℕ) (u : ℂ) :
    applySymbol p (R q n) ((X+C u)^p)=transfer p u (pushForward p (R q n)) := by
  induction n using Nat.twoStepInduction with
  | zero => simp [pushForward]
  | one =>
    simp only [R_one, applySymbol_X, pushForward]
    rw [← transfer_seed]
    exact transfer_intertwines p u (X^p) (by simp)
  | more n ih ih_succ =>
    rw [applySymbol_R_add_two, pushForward_R_add_two, map_add, transfer_C_mul,
      ← transfer_intertwines p u _ (pushForward_R_degree_le p q (n+1)), ih_succ, ih]

/-- The normalized Meixner polynomial is the actual spectral recurrence / n!. -/
noncomputable def M (q : ℝ) (n : ℕ) : ℂ[X] := C ((n.factorial : ℂ)⁻¹)*R q n

/-- Exact cleared flow: the finite coefficient kernel is derived, not assumed. -/
theorem normalized_flow (β p n : ℕ) (u : ℂ) :
    applySymbol p (M (2*(β : ℝ)-(p : ℝ)) n) ((X+C u)^p)=transfer p u (A β p n) := by
  rw [M, applySymbol_mul, applySymbol_C, applySymbol_R_transfer,
    pushForward_R_eq_factorial_kernel, transfer_C_mul]
  have hfac : (n.factorial : ℂ)≠0 := by exact_mod_cast Nat.factorial_ne_zero n
  simp only [← mul_assoc, ← map_mul, inv_mul_cancel₀ hfac, map_one, one_mul]

open Schett.FiniteCoefficientFunctional

/-- Coefficients of a linear form to a natural power, without dividing by
its constant or linear term. -/
theorem coeff_linear_pow {S : Type*} [CommRing S] (p j : ℕ) (a b : S) :
    ((C a+C b*X)^p).coeff j=(p.choose j : S)*a^(p-j)*b^j := by
  have heq : (C a+C b*X)^p=((X+C a)^p).comp (C b*X) := by
    simp only [Polynomial.pow_comp, Polynomial.add_comp, Polynomial.X_comp, Polynomial.C_comp]
    rw [add_comm]
  rw [heq, comp_C_mul_X_coeff, coeff_X_add_C_pow]
  ring

theorem linear_pow_degree_le {S : Type*} [CommRing S] (p : ℕ) (a b : S) :
    ((C a+C b*X)^p).natDegree≤p := by
  apply natDegree_le_of_degree_le
  apply (degree_le_iff_coeff_zero _ _).mpr
  intro j hj
  have hpj : p<j := by exact_mod_cast hj
  simp [coeff_linear_pow, Nat.choose_eq_zero_of_lt hpj]

/-- Cleared bivariate seed, with z outside and rho in the coefficient ring. -/
noncomputable def flowSeed (p : ℕ) (u : ℂ) : (ℂ[X])[X] :=
  (C (X+C u : ℂ[X])+C (1+C u*X : ℂ[X])*X)^p

theorem transfer_kernel_expansion (β p n : ℕ) (u : ℂ) :
    transfer p u (A (R:=ℂ) β p n)=
      ∑ d ∈ range (p+1),
        C ((p.choose d : ℂ)*(weight β n (p-d) : ℂ))*(X+C u)^d*(1+C u*X)^(p-d) := by
  change (∑ d ∈ range (p+1), C ((A (R:=ℂ) β p n).coeff d)*(X+C u)^d*(1+C u*X)^(p-d))=_
  apply Finset.sum_congr rfl
  intro d hd
  have hdle : d≤p := by simpa only [Finset.mem_range, Nat.lt_succ_iff] using hd
  have h := congrArg (fun a : ℤ=>(a : ℂ)) (kernelCoeff_eq_weight β p n d hdle)
  push_cast at h
  rw [coeff_A, coeffA, h]

theorem transfer_kernel_coefficient (β p n : ℕ) (u : ℂ) :
    transfer p u (A (R:=ℂ) β p n)=apply β n (flowSeed p u) := by
  unfold flowSeed
  rw [transfer_kernel_expansion, apply_eq_sum β n p _
    (linear_pow_degree_le p (X+C u : ℂ[X]) (1+C u*X : ℂ[X]))]
  symm
  rw [← Finset.sum_range_reflect]
  apply Finset.sum_congr rfl
  intro d hd
  have hdle : d≤p := by simpa only [Finset.mem_range, Nat.lt_succ_iff] using hd
  have hs : p+1-1-d=p-d := by omega
  simp only [hs, coeff_linear_pow, Nat.sub_sub_self hdle, Nat.choose_symm hdle,
    map_mul, Polynomial.C_eq_natCast]
  ring

/-- The literal coefficient-extraction form of the actual normalized flow. -/
theorem normalized_flow_coefficient (β p n : ℕ) (u : ℂ) :
    applySymbol p (M (2*(β : ℝ)-(p : ℝ)) n) ((X+C u)^p)=apply β n (flowSeed p u) := by
  rw [normalized_flow, transfer_kernel_coefficient]

theorem flow_same_weight (p n : ℕ) (u : ℂ) :
    applySymbol p (M (p : ℝ) n) ((X+C u)^p)=apply p n (flowSeed p u) := by
  have hq : 2*(p : ℝ)-(p : ℝ)=(p : ℝ) := by ring
  simpa only [hq] using normalized_flow_coefficient p p n u

theorem flow_shifted_weight (p n : ℕ) (u : ℂ) :
    applySymbol p (M ((p : ℝ)+2) n) ((X+C u)^p)=apply (p+1) n (flowSeed p u) := by
  have hq : 2*((p+1 : ℕ) : ℝ)-(p : ℝ)=(p : ℝ)+2 := by push_cast; ring
  simpa only [hq] using normalized_flow_coefficient (p+1) p n u

end Schett.PhysicalFlow
