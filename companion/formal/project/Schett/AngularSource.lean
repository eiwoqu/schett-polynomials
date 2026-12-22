import Schett.CosineLaguerrePolya
import Schett.MeixnerRecurrence
import RealRooted.Hermite.Poulain

/-!
Real-rooted finite constant-coefficient symbols act on Laguerre–Pólya entire
functions. This is the Hermite–Poulain direction P(D)f, obtained by applying
the checked polynomial theorem to the actual LP approximants and passing
locally uniformly through finitely many derivatives. It is not the distinct
Taylor-symbol operator direction.

The actual angular source is F_n=P_n^e(D)(cos^L)/n!. Zero-aware LP membership
is asserted here; nonvanishing, angular coefficient identities, Wronskian
orientation, and S/Q inequalities are not assumed or claimed.
-/
namespace Schett.AngularSource

open Polynomial RealRooted Filter Topology
open Schett.CosineLaguerrePolya Schett.MeixnerRecurrence

/-- A constant sequence of functions converges locally uniformly to itself. -/
theorem locally_uniform_constant (f : ℂ → ℂ) :
    TendstoLocallyUniformly (fun _ : Nat => f) f atTop := by
  intro u hu x
  refine ⟨Set.univ, Filter.univ_mem, ?_⟩
  filter_upwards [] with n z
  intro _
  exact refl_mem_uniformity hu

/-- Constant complex multiplication is uniformly continuous, so it preserves
local uniform convergence without an extra boundedness premise. -/
theorem locally_uniform_const_mul {G : Nat → ℂ → ℂ} {g : ℂ → ℂ}
    (h : TendstoLocallyUniformly G g atTop) (a : ℂ) :
    TendstoLocallyUniformly (fun m z => a*G m z) (fun z => a*g z) atTop := by
  have hc : UniformContinuous (fun w : ℂ => a*w) := by
    simpa only [smul_eq_mul] using
      (show UniformContinuous (fun w : ℂ => a • w) from uniformContinuous_const_smul a)
  simpa only [Function.comp_def] using hc.comp_tendstoLocallyUniformly h

/-- Finite sums of locally uniformly converging sequences converge locally
uniformly. The functions are summed in their natural Pi spaces. -/
theorem locally_uniform_sum {ι : Type*} (s : Finset ι)
    (G : ι → Nat → ℂ → ℂ) (g : ι → ℂ → ℂ) :
    (∀ k∈s, TendstoLocallyUniformly (G k) (g k) atTop) →
      TendstoLocallyUniformly (∑ k ∈ s, G k) (∑ k ∈ s, g k) atTop := by
  classical
  induction s using Finset.induction with
  | empty =>
      intro h
      simp only [Finset.sum_empty]
      convert locally_uniform_constant (0 : ℂ → ℂ) using 1
  | @insert k s hk ih =>
      intro h
      rw [Finset.sum_insert hk, Finset.sum_insert hk]
      exact (h k (Finset.mem_insert_self k s)).add
        (ih (fun j hj => h j (Finset.mem_insert_of_mem hj)))

/-- Every fixed derivative order of the actual real-polynomial LP
approximants converges locally uniformly to that derivative of the limit. -/
theorem locally_uniform_polynomial_derivatives {p : Nat → ℝ[X]} {f : ℂ → ℂ}
    (hlim : TendstoLocallyUniformly
      (fun m z => ((p m).map Complex.ofRealHom).eval z) f atTop) (k : Nat) :
    TendstoLocallyUniformly
      (fun m z => (((Polynomial.derivative^[k]) (p m)).map Complex.ofRealHom).eval z)
      ((deriv^[k]) f) atTop := by
  induction k with
  | zero => simpa only [Function.iterate_zero, id_eq] using hlim
  | succ k ih =>
      have hd := (tendstoLocallyUniformlyOn_univ.mpr ih).deriv
        (Eventually.of_forall (fun m =>
          (Polynomial.differentiable
            ((((Polynomial.derivative^[k]) (p m)).map Complex.ofRealHom))).differentiableOn))
        isOpen_univ
      rw [tendstoLocallyUniformlyOn_univ] at hd
      convert hd using 1
      · funext m z
        simp only [Function.comp_apply, Function.iterate_succ_apply', Polynomial.deriv,
          ← Polynomial.derivative_map]
      · simp only [Function.iterate_succ_apply']

/-- The finite constant-coefficient differential action P(D)f, with the
symbol's actual real coefficients and ordinary iterates of complex deriv. -/
noncomputable def differentialAction (symbol : ℝ[X]) (f : ℂ → ℂ) : ℂ → ℂ :=
  ∑ k ∈ Finset.range (symbol.natDegree+1),
    fun z => (symbol.coeff k : ℂ)*((deriv^[k]) f) z

@[simp] theorem differentialAction_apply (symbol : ℝ[X]) (f : ℂ → ℂ) (z : ℂ) :
    differentialAction symbol f z=
      ∑ k ∈ Finset.range (symbol.natDegree+1),
        (symbol.coeff k : ℂ)*((deriv^[k]) f) z := by
  simp only [differentialAction, Finset.sum_apply]

/-- Polynomial-to-entire Hermite–Poulain closure, with its real-rooted symbol
hypothesis proved separately at every actual application below. -/
theorem differentialAction_isLP (symbol : ℝ[X]) (hsymbol : symbol.Splits)
    {f : ℂ → ℂ} (hf : IsLaguerrePolya f) :
    IsLaguerrePolya (differentialAction symbol f) := by
  by_cases hz : symbol=0
  · subst symbol
    have heq : differentialAction 0 f=0 := by
      funext z
      simp [differentialAction_apply]
    rw [heq]
    exact IsLaguerrePolya.zero
  rcases hf with ⟨p, hp, hlim⟩
  refine ⟨fun m => HermitePoulain.applyAsDifferentialOperator symbol (p m), ?_, ?_⟩
  · intro m
    have hs : (p m).Splits := (hp m).elim (fun h => h ▸ Polynomial.Splits.zero) id
    by_cases hpm : p m=0
    · left
      simp [hpm]
    · exact HermitePoulain.differential_operator_preserves_real_rooted ⟨hz, hsymbol⟩ ⟨hpm, hs⟩
  · have hk := locally_uniform_polynomial_derivatives hlim
    have hs := locally_uniform_sum (Finset.range (symbol.natDegree+1))
      (fun k m z => (symbol.coeff k : ℂ)*
        (((Polynomial.derivative^[k]) (p m)).map Complex.ofRealHom).eval z)
      (fun k z => (symbol.coeff k : ℂ)*((deriv^[k]) f) z)
      (fun k _ => locally_uniform_const_mul (hk k) (symbol.coeff k : ℂ))
    convert hs using 1
    · funext m z
      simp only [HermitePoulain.applyAsDifferentialOperator, Polynomial.map_sum,
        Polynomial.eval_finsetSum, Polynomial.map_mul, Polynomial.map_C,
        Polynomial.eval_mul, Polynomial.eval_C, Finset.sum_apply, Complex.ofRealHom_eq_coe]
    · rfl

/-- Actual entire angular source P_n^e(D)cos^L/n!, rather than an LP target
predicate or a function selected by an existence theorem. -/
noncomputable def F (e : ℝ) (L n : Nat) : ℂ → ℂ :=
  fun z => (((n.factorial : ℝ)⁻¹ : ℝ) : ℂ)*
    differentialAction (P e n) (fun w : ℂ => (Complex.cos w)^L) z

/-- LP membership of the actual source follows from the independently proved
cosine approximation and the actual nonnegative-parameter recurrence roots. -/
theorem F_isLP (e : ℝ) (he : 0≤e) (L n : Nat) : IsLaguerrePolya (F e L n) := by
  have h := differentialAction_isLP (P e n) (splits_of_nonneg e he n) (cosine_pow_isLP L)
  exact h.const_mul_real ((n.factorial : ℝ)⁻¹)

/-- The actual entire source takes real values on the real axis. -/
theorem F_im_eq_zero (e : ℝ) (he : 0≤e) (L n : Nat) (x : ℝ) :
    (F e L n (x : ℂ)).im=0 := by
  have hc := (F_isLP e he L n).conj (x : ℂ)
  have hi := congrArg Complex.im hc
  simp only [Complex.star_def, Complex.conj_ofReal, Complex.conj_im] at hi
  linarith

/-- The real angular source, exactly the real restriction of P_n^e(D)cos^L/n!. -/
noncomputable def realF (e : ℝ) (L n : Nat) (x : ℝ) : ℝ := (F e L n (x : ℂ)).re

theorem ofReal_realF (e : ℝ) (he : 0≤e) (L n : Nat) (x : ℝ) :
    (realF e L n x : ℂ)=F e L n (x : ℂ) := by
  apply Complex.ext
  · rfl
  · exact (F_im_eq_zero e he L n x).symm

end Schett.AngularSource
