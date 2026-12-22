import RealRooted.MultiplierSequence.PolyaSchur.LaguerrePolya.Derivative
import Mathlib.Analysis.SpecialFunctions.Trigonometric.EulerSineProd
import Mathlib.Analysis.Normed.Module.MultipliableUniformlyOn
import Mathlib.Analysis.PSeries
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp

/-!
A genuine Laguerre–Pólya witness for complex sine and cosine. Euler's finite
sine products split over the reals; their convergence is upgraded to locally
uniform convergence by a summable compact-uniform product bound. No sine or
cosine LP property or unproved locally uniform limit is a premise.
-/
namespace Schett.CosineLaguerrePolya

open Polynomial RealRooted Filter Topology

noncomputable def eulerTerm (k : Nat) (z : ℂ) : ℂ := -z^2/((k : ℂ)+1)^2
noncomputable def eulerProduct (z : ℂ) : ℂ := ∏' k : Nat, (1+eulerTerm k z)

/-- An explicit split quadratic with roots ±(k+1). -/
noncomputable def eulerFactor (k : Nat) : ℝ[X] :=
  Polynomial.C (-(((k : ℝ)+1)^2)⁻¹)*
    ((X-Polynomial.C ((k : ℝ)+1))*(X+Polynomial.C ((k : ℝ)+1)))

noncomputable def eulerApprox (n : Nat) : ℝ[X] :=
  ∏ k ∈ Finset.range n, eulerFactor k

theorem eulerFactor_splits (k : Nat) : (eulerFactor k).Splits :=
  Polynomial.Splits.mul (Polynomial.Splits.C _)
    ((Polynomial.Splits.X_sub_C _).mul (Polynomial.Splits.X_add_C _))

theorem eulerApprox_splits (n : Nat) : (eulerApprox n).Splits :=
  Polynomial.Splits.prod (fun k _ => eulerFactor_splits k)

theorem eulerFactor_eval (k : Nat) (z : ℂ) :
    ((eulerFactor k).map Complex.ofRealHom).eval z=1+eulerTerm k z := by
  have hk : ((k : ℂ)+1)≠0 := by
    exact_mod_cast (show (k : ℝ)+1≠0 by positivity)
  simp only [eulerFactor, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_sub,
    Polynomial.map_add, Polynomial.map_X, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_sub, Polynomial.eval_add, Polynomial.eval_X]
  change ((-(((k : ℝ)+1)^2)⁻¹ : ℝ) : ℂ)*
    ((z-(((k : ℝ)+1 : ℝ) : ℂ))*(z+(((k : ℝ)+1 : ℝ) : ℂ)))=1+eulerTerm k z
  unfold eulerTerm
  push_cast
  field_simp
  ring

theorem eulerApprox_eval (n : Nat) (z : ℂ) :
    ((eulerApprox n).map Complex.ofRealHom).eval z=
      ∏ k ∈ Finset.range n, (1+eulerTerm k z) := by
  simp only [eulerApprox, Polynomial.map_prod, Polynomial.eval_prod]
  exact Finset.prod_congr rfl (fun k _ => eulerFactor_eval k z)

/-- The shifted inverse-square majorant is summable. -/
theorem inverse_square_summable :
    Summable (fun k : Nat => 1/((k : ℝ)+1)^2) := by
  have h : Summable (fun k : Nat => 1/(k : ℝ)^2) :=
    Real.summable_one_div_nat_pow.mpr (by norm_num)
  have hi : Function.Injective (fun k : Nat => k+1) := fun _ _ h => Nat.add_right_cancel h
  simpa only [Function.comp_def, Nat.cast_add, Nat.cast_one] using h.comp_injective hi

/-- Actual locally uniform convergence of the finite Euler products. -/
theorem eulerProduct_locally_uniform :
    TendstoLocallyUniformly
      (fun n : Nat => fun z : ℂ => ∏ k ∈ Finset.range n, (1+eulerTerm k z))
      eulerProduct atTop := by
  apply tendstoLocallyUniformly_iff_forall_isCompact.mpr
  intro K hK
  obtain ⟨R, hR⟩ := hK.isBounded.subset_closedBall 0
  have hu : Summable (fun k : Nat => R^2*(1/((k : ℝ)+1)^2)) :=
    inverse_square_summable.mul_left (R^2)
  have hbound : ∀ᶠ k : Nat in atTop, ∀ z ∈ K,
      ‖eulerTerm k z‖≤R^2*(1/((k : ℝ)+1)^2) := by
    apply Eventually.of_forall
    intro k z hz
    have hzR : ‖z‖≤R := by simpa using hR hz
    have hR0 : 0≤R := le_trans (norm_nonneg z) hzR
    have hsq : ‖z‖^2≤R^2 := by
      simpa only [pow_two] using mul_le_mul hzR hzR (norm_nonneg z) hR0
    have hk : ‖(k : ℂ)+1‖=(k : ℝ)+1 := by
      simpa only [Nat.cast_add, Nat.cast_one] using Complex.norm_natCast (k+1)
    calc
      ‖eulerTerm k z‖=‖z‖^2/((k : ℝ)+1)^2 := by
        simp only [eulerTerm, norm_div, norm_neg, norm_pow, hk]
      _≤R^2/((k : ℝ)+1)^2 := div_le_div_of_nonneg_right hsq (sq_nonneg _)
      _=R^2*(1/((k : ℝ)+1)^2) := by ring
  have hcts : ∀ k : Nat, ContinuousOn (eulerTerm k) K := by
    intro k
    unfold eulerTerm
    fun_prop
  exact (Summable.hasProdUniformlyOn_nat_one_add hK hu hbound hcts).tendstoUniformlyOn_finsetRange

/-- Every real splitting polynomial, viewed as a complex function, is LP. -/
theorem polynomial_isLP (p : ℝ[X]) (hp : p.Splits) :
    IsLaguerrePolya (fun z : ℂ => (p.map Complex.ofRealHom).eval z) := by
  refine ⟨fun _ => p, fun _ => Or.inr hp, ?_⟩
  intro u hu x
  refine ⟨Set.univ, Filter.univ_mem, ?_⟩
  filter_upwards [] with n z
  intro _
  exact refl_mem_uniformity hu

theorem eulerProduct_isLP : IsLaguerrePolya eulerProduct := by
  refine ⟨eulerApprox, fun n => Or.inr (eulerApprox_splits n), ?_⟩
  convert eulerProduct_locally_uniform using 1
  funext n z
  exact eulerApprox_eval n z

/-- Euler's pointwise sine product identifies the independently established
locally uniform product; no unproved uniform sine limit is invoked. -/
theorem eulerProduct_sine_identity (z : ℂ) :
    (Real.pi : ℂ)*z*eulerProduct z=Complex.sin ((Real.pi : ℂ)*z) := by
  have hp := eulerProduct_locally_uniform.tendstoLocallyUniformlyOn.tendsto_at (Set.mem_univ z)
  have hmul : Tendsto
      (fun n : Nat => (Real.pi : ℂ)*z*∏ k ∈ Finset.range n, (1+eulerTerm k z))
      atTop (𝓝 ((Real.pi : ℂ)*z*eulerProduct z)) := tendsto_const_nhds.mul hp
  have heuler := Complex.tendsto_euler_sin_prod z
  apply tendsto_nhds_unique hmul
  convert heuler using 1
  funext n
  apply congrArg (fun w : ℂ => (Real.pi : ℂ)*z*w)
  apply Finset.prod_congr rfl
  intro k hk
  unfold eulerTerm
  ring

theorem sine_pi_isLP : IsLaguerrePolya (fun z : ℂ => Complex.sin ((Real.pi : ℂ)*z)) := by
  have hid : IsLaguerrePolya (fun z : ℂ => z) := by
    simpa only [Polynomial.map_X, Polynomial.eval_X] using
      polynomial_isLP X Polynomial.Splits.X
  have hpi := hid.const_mul_real Real.pi
  have hprod := hpi.mul eulerProduct_isLP
  convert hprod using 1
  funext z
  exact (eulerProduct_sine_identity z).symm

/-- Complex sine has an actual real-rooted polynomial approximation sequence. -/
theorem sine_isLP : IsLaguerrePolya Complex.sin := by
  have h := sine_pi_isLP.comp_affine_real (Real.pi⁻¹) 0
  convert h using 1
  funext z
  congr 1
  push_cast
  field_simp
  ring

/-- Complex cosine is LP, by the checked derivative closure applied to sine. -/
theorem cosine_isLP : IsLaguerrePolya Complex.cos := by
  have h := sine_isLP.deriv
  convert h using 1
  funext z
  exact (Complex.hasDerivAt_sin z).deriv.symm

/-- Arbitrary finite powers of complex cosine are LP. -/
theorem cosine_pow_isLP (L : Nat) : IsLaguerrePolya (fun z : ℂ => (Complex.cos z)^L) := by
  induction L with
  | zero =>
      simpa only [Polynomial.map_one, Polynomial.eval_one, pow_zero] using
        polynomial_isLP 1 Polynomial.Splits.one
  | succ L ih =>
      convert ih.mul cosine_isLP using 1
      funext z
      exact pow_succ (Complex.cos z) L

end Schett.CosineLaguerrePolya
