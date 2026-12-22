import Schett.PhysicalFlow
import Schett.PhysicalMarkedOperator

/-! General degree-bounded normalized physical flow, derived from the actual
shifted-power seed identity by coefficient extraction. -/
namespace Schett.GeneralPhysicalFlow

open Polynomial Finset
open Schett.PhysicalFlow Schett.FiniteSymbolTransfer Schett.FiniteDifferentialTransfer
open Schett.FiniteCoefficientFunctional

theorem linear_C_mul (T : ℂ[X]→ₗ[ℂ]ℂ[X]) (a : ℂ) (f : ℂ[X]) :
    T (C a*f)=C a*T f := by
  simpa only [Polynomial.smul_eq_C_mul] using T.map_smul a f

noncomputable def scalarSeed (p : ℕ) (T : ℂ[X]→ₗ[ℂ]ℂ[X]) (x : ℂ) : ℂ[X] :=
  ∑ d∈range (p+1), C ((p.choose d : ℂ)*(T (X^d)).eval x)*X^(p-d)

theorem scalarSeed_eval (p : ℕ) (T : ℂ[X]→ₗ[ℂ]ℂ[X]) (x u : ℂ) :
    (scalarSeed p T x).eval u=(T ((X+C u)^p)).eval x := by
  have hdeg : ((X+C u)^p : ℂ[X]).natDegree≤p := by
    simpa only [add_comm, map_one, one_mul] using linear_pow_degree_le p u (1 : ℂ)
  rw [((X+C u)^p : ℂ[X]).as_sum_range_C_mul_X_pow' (n:=p+1) (by omega)]
  simp only [scalarSeed, Polynomial.eval_finsetSum, map_sum, coeff_X_add_C_pow,
    linear_C_mul, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
    Polynomial.eval_X, map_mul, mul_assoc]
  apply Finset.sum_congr rfl
  intro d hd
  ring

theorem scalarSeed_coeff (p d : ℕ) (hd : d≤p) (T : ℂ[X]→ₗ[ℂ]ℂ[X]) (x : ℂ) :
    (scalarSeed p T x).coeff (p-d)=(p.choose d : ℂ)*(T (X^d)).eval x := by
  unfold scalarSeed
  rw [finsetSum_coeff, Finset.sum_eq_single d]
  · rw [coeff_C_mul_X_pow]
    simp only [ite_true]
  · intro k hk hkd
    have hne : p-k≠p-d := by have hk' := Finset.mem_range.mp hk; omega
    rw [coeff_C_mul_X_pow]
    exact ite_eq_right (Ne.symm hne)
  · intro hdnot
    exact (hdnot (Finset.mem_range.mpr (by omega))).elim

/-- Agreement on all shifted powers gives agreement on the entire degree box.
Both parameter and output-variable equalities are genuine polynomial
identities; the nonzero binomial coefficient is cancelled explicitly. -/
theorem linear_maps_eq_on_degree (p : ℕ) (T S : ℂ[X]→ₗ[ℂ]ℂ[X])
    (hseed : ∀ u : ℂ, T ((X+C u)^p)=S ((X+C u)^p))
    (f : ℂ[X]) (hf : f.natDegree≤p) : T f=S f := by
  have hpow : ∀ d, d≤p→T (X^d)=S (X^d) := by
    intro d hd
    apply Polynomial.funext
    intro x
    have heq : scalarSeed p T x=scalarSeed p S x := by
      apply Polynomial.funext
      intro u
      rw [scalarSeed_eval, scalarSeed_eval, hseed]
    have hc := congrArg (fun P : ℂ[X]=>P.coeff (p-d)) heq
    rw [scalarSeed_coeff p d hd T x, scalarSeed_coeff p d hd S x] at hc
    apply mul_left_cancel₀ (show (p.choose d : ℂ)≠0 by
      exact_mod_cast (Nat.ne_of_gt (Nat.choose_pos hd)))
    exact hc
  rw [f.as_sum_range_C_mul_X_pow' (n:=p+1) (by omega)]
  simp only [map_sum, linear_C_mul]
  apply Finset.sum_congr rfl
  intro d hd
  rw [hpow d (by have := Finset.mem_range.mp hd; omega)]

/-- The cleared finite Mobius substitution with rho in the coefficient ring
and the flow variable z outside. This definition uses the actual coefficients
of an arbitrary input polynomial. -/
noncomputable def clearedTransform (p : ℕ) : ℂ[X]→ₗ[ℂ](ℂ[X])[X] where
  toFun f := ∑ d∈range (p+1), C (C (f.coeff d))*(C (X : ℂ[X])+X)^d*
    (1+C (X : ℂ[X])*X)^(p-d)
  map_add' f g := by
    simp only [coeff_add, map_add, add_mul, Finset.sum_add_distrib]
  map_smul' a f := by
    simp only [RingHom.id_apply, Algebra.smul_def, Polynomial.algebraMap_apply,
      coeff_C_mul, map_mul, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro d hd
    ring

set_option maxHeartbeats 800000 in
theorem clearedTransform_seed (p : ℕ) (u : ℂ) :
    clearedTransform p ((X+C u)^p)=flowSeed p u := by
  have hform : flowSeed p u=
      ((C (X : ℂ[X])+X)+C (C u)*(1+C (X : ℂ[X])*X))^p := by
    unfold flowSeed
    congr 1
    simp only [map_add, map_mul, map_one]
    ring
  change (∑ d∈range (p+1), C (C (((X+C u)^p).coeff d))*(C (X : ℂ[X])+X)^d*
    (1+C (X : ℂ[X])*X)^(p-d))=flowSeed p u
  rw [hform]
  conv_rhs => rw [add_pow]
  apply Finset.sum_congr rfl
  intro d hd
  simp only [coeff_X_add_C_pow, map_mul, map_pow, map_natCast, mul_pow]
  ring

noncomputable def coefficientFlow (β p n : ℕ) : ℂ[X]→ₗ[ℂ]ℂ[X] where
  toFun f := apply β n (clearedTransform p f)
  map_add' f g := by
    rw [map_add]
    simpa only [phaseApply_one] using
      phaseApply_add β n (1 : ℂ[X]) (clearedTransform p f) (clearedTransform p g)
  map_smul' a f := by
    change apply β n (clearedTransform p (a•f))=a•apply β n (clearedTransform p f)
    rw [map_smul]
    simp only [Algebra.smul_def, Polynomial.algebraMap_apply]
    simpa only [phaseApply_one, Algebra.algebraMap_self, RingHom.id_apply] using
      phaseApply_C_mul β n (1 : ℂ[X]) (C a) (clearedTransform p f)

/-- General normalized physical flow on every polynomial of degree at most p.
There is no source shape, stability, generating-function, or flow assumption. -/
theorem normalized_flow_general (β p n : ℕ) (f : ℂ[X]) (hf : f.natDegree≤p) :
    applySymbol p (M (2*(β : ℝ)-(p : ℝ)) n) f=
      apply β n (clearedTransform p f) := by
  let T : ℂ[X]→ₗ[ℂ]ℂ[X] :=
    (Polynomial.aeval (vectorFieldLinear p) (M (2*(β : ℝ)-(p : ℝ)) n))
  have hs : ∀ u : ℂ, T ((X+C u)^p)=coefficientFlow β p n ((X+C u)^p) := by
    intro u
    change applySymbol p (M (2*(β : ℝ)-(p : ℝ)) n) ((X+C u)^p)=
      apply β n (clearedTransform p ((X+C u)^p))
    rw [clearedTransform_seed]
    exact normalized_flow_coefficient β p n u
  exact linear_maps_eq_on_degree p T (coefficientFlow β p n) hs f hf

theorem flow_same_weight_general (p n : ℕ) (f : ℂ[X]) (hf : f.natDegree≤p) :
    applySymbol p (M (p : ℝ) n) f=apply p n (clearedTransform p f) := by
  have hq : 2*(p : ℝ)-(p : ℝ)=(p : ℝ) := by ring
  simpa only [hq] using normalized_flow_general p p n f hf

theorem flow_shifted_weight_general (p n : ℕ) (f : ℂ[X]) (hf : f.natDegree≤p) :
    applySymbol p (M ((p : ℝ)+2) n) f=apply (p+1) n (clearedTransform p f) := by
  have hq : 2*((p+1 : ℕ) : ℝ)-(p : ℝ)=(p : ℝ)+2 := by push_cast; ring
  simpa only [hq] using normalized_flow_general (p+1) p n f hf

/-- Evaluation of the cleared substitution is the existing finite homogeneous
Mobius transport, so no separate transport convention is introduced. -/
theorem eval_clearedTransform (p : ℕ) (u : ℂ) (f : ℂ[X]) :
    (clearedTransform p f).eval (C u)=transfer p u f := by
  change (∑ d∈range (p+1), C (C (f.coeff d))*(C (X : ℂ[X])+X)^d*
    (1+C (X : ℂ[X])*X)^(p-d)).eval (C u)=
      ∑ d∈range (p+1), C (f.coeff d)*(X+C u)^d*(1+C u*X)^(p-d)
  simp only [Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_pow,
    Polynomial.eval_add, Polynomial.eval_one, Polynomial.eval_C, Polynomial.eval_X]
  apply Finset.sum_congr rfl
  intro d hd
  rw [mul_comm (X : ℂ[X]) (C u)]

/-- Signed normalized flow includes the exact zero convention at negative
indices, as required by the manuscript layer sums. -/
theorem normalized_flow_signed (β p : ℕ) (n : ℤ) (f : ℂ[X]) (hf : f.natDegree≤p) :
    Schett.PhysicalMarkedOperator.applyM p (2*(β : ℝ)-(p : ℝ)) n f=
      Schett.PhysicalOperatorSymbol.L β n (clearedTransform p f) := by
  cases n with
  | ofNat k => exact normalized_flow_general β p k f hf
  | negSucc k =>
    simp [Schett.PhysicalMarkedOperator.applyM, Schett.PhysicalMarkedOperator.spectralM,
      Schett.PhysicalOperatorSymbol.L, applySymbol]

theorem flow_same_weight_signed (p : ℕ) (n : ℤ) (f : ℂ[X]) (hf : f.natDegree≤p) :
    Schett.PhysicalMarkedOperator.applyM p (p : ℝ) n f=
      Schett.PhysicalOperatorSymbol.L p n (clearedTransform p f) := by
  have hq : 2*(p : ℝ)-(p : ℝ)=(p : ℝ) := by ring
  simpa only [hq] using normalized_flow_signed p p n f hf

theorem flow_shifted_weight_signed (p : ℕ) (n : ℤ) (f : ℂ[X]) (hf : f.natDegree≤p) :
    Schett.PhysicalMarkedOperator.applyM p ((p : ℝ)+2) n f=
      Schett.PhysicalOperatorSymbol.L (p+1) n (clearedTransform p f) := by
  have hq : 2*((p+1 : ℕ) : ℝ)-(p : ℝ)=(p : ℝ)+2 := by push_cast; ring
  simpa only [hq] using normalized_flow_signed (p+1) p n f hf

/-- The j-source uses degree p-2 and the same spectral parameter p. -/
theorem flow_lower_weight_signed (p : ℕ) (hp : 2≤p) (n : ℤ) (f : ℂ[X])
    (hf : f.natDegree≤p-2) :
    Schett.PhysicalMarkedOperator.applyM (p-2) (p : ℝ) n f=
      Schett.PhysicalOperatorSymbol.L (p-1) n (clearedTransform (p-2) f) := by
  have hq : 2*((p-1 : ℕ) : ℝ)-((p-2 : ℕ) : ℝ)=(p : ℝ) := by
    rw [Nat.cast_sub (by omega : 1≤p), Nat.cast_sub hp]
    push_cast
    ring
  simpa only [hq] using normalized_flow_signed (p-1) (p-2) n f hf

end Schett.GeneralPhysicalFlow
