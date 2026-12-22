import Mathlib.Analysis.Complex.PhragmenLindelof
import Mathlib.Analysis.SpecificLimits.RCLike
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Polynomial.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! A strict-boundary scalar bridge to joint three-state stability. -/
namespace Schett.ScalarThreeStateBridge

open Polynomial Filter Bornology
open scoped Topology

/-- Equal-degree polynomial ratios have their exact finite limit at complex
infinity. This supplies the bridge's infinity condition algebraically. -/
theorem polynomial_ratio_tendsto (P Q : ℂ[X]) (hdegree : P.natDegree=Q.natDegree) :
    Tendsto (fun z=>P.eval z/Q.eval z) (cobounded ℂ)
      (𝓝 (P.leadingCoeff/Q.leadingCoeff)) := by
  have h := (Polynomial.isEquivalent_cobounded_leading_monomial (P:=P)).div
    (Polynomial.isEquivalent_cobounded_leading_monomial (P:=Q))
  have hz : ∀ᶠ z : ℂ in cobounded ℂ, z∉({0} : Set ℂ) := isBounded_singleton
  have heq : (fun z=>P.leadingCoeff*z^P.natDegree/(Q.leadingCoeff*z^Q.natDegree))
      =ᶠ[cobounded ℂ] (fun _=>P.leadingCoeff/Q.leadingCoeff) := by
    filter_upwards [hz] with z hz
    have hz0 : z≠0 := by simpa using hz
    rw [hdegree, mul_div_mul_right _ _ (pow_ne_zero _ hz0)]
  exact (h.congr_right heq).tendsto_const

/-- A half-plane minimum principle with a finite limit at infinity. No sign
or strictness assumption is imposed on that limit. -/
theorem re_nonneg_of_boundary_of_tendsto (f : ℂ→ℂ)
    (hf : DiffContOnCl ℂ f {z : ℂ | 0<z.re})
    (hboundary : ∀ x : ℝ, 0≤(f (x*Complex.I)).re)
    (l : ℂ) (hlim : Tendsto f (cobounded ℂ) (𝓝 l))
    (z : ℂ) (hz : 0≤z.re) : 0≤(f z).re := by
  let g : ℂ→ℂ := fun w=>Complex.exp (-f w)
  have hg : DiffContOnCl ℂ g {z : ℂ | 0<z.re} :=
    ⟨hf.differentiableOn.neg.cexp, hf.continuousOn.neg.cexp⟩
  have hglim : Tendsto g (cobounded ℂ) (𝓝 (Complex.exp (-l))) :=
    Complex.continuous_exp.continuousAt.tendsto.comp hlim.neg
  have hbig : ∃ c<(2 : ℝ), ∃ B,
      g =O[cobounded ℂ ⊓ 𝓟 {z : ℂ | 0<z.re}]
        (fun z=>Real.exp (B*‖z‖^c)) := by
    refine ⟨0, by norm_num, 0, ?_⟩
    simpa only [zero_mul, Real.exp_zero] using
      (hglim.isBigO_one ℝ).mono inf_le_left
  have hreal : IsBoundedUnder (·≤·) atTop (fun x : ℝ=>‖g x‖) :=
    (hglim.comp (RCLike.tendsto_ofReal_atTop_cobounded ℂ)).norm.isBoundedUnder_le
  have hbound : ∀ x : ℝ, ‖g (x*Complex.I)‖≤1 := by
    intro x
    simp only [g, Complex.norm_exp, Complex.neg_re, Real.exp_le_one_iff]
    exact neg_nonpos.mpr (hboundary x)
  have h := PhragmenLindelof.right_half_plane_of_bounded_on_real hg hbig hreal hbound hz
  simpa only [g, Complex.norm_exp, Complex.neg_re, Real.exp_le_one_iff, neg_nonpos] using h

/-- The denominator is nonzero inside from strict positive-realness of B/C. -/
theorem denominator_ne_zero (B C t : ℂ) (hC : C≠0)
    (hB : 0<(B/C).re) (ht : 0<t.re) : B+t*C≠0 := by
  intro hz
  have heq : (B+t*C)/C=B/C+t := by field_simp
  rw [hz, zero_div] at heq
  have hr := congrArg Complex.re heq
  simp only [Complex.zero_re, Complex.add_re] at hr
  linarith

/-- Strict delta excludes boundary poles even when C vanishes there. -/
theorem boundary_denominator_ne_zero (a b c : ℝ) (t : ℂ)
    (hdelta : 0<a*b+c^2) (ht : 0<t.re) :
    (b : ℂ)+Complex.I*t*c≠0 := by
  intro hz
  have him := congrArg Complex.im hz
  simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.I_re,
    Complex.I_im, Complex.ofReal_re, zero_mul, one_mul,
    mul_zero, zero_add, Complex.zero_im] at him
  have hc : c=0 := (mul_eq_zero.mp him).resolve_left (ne_of_gt ht)
  have hre := congrArg Complex.re hz
  simp only [hc, Complex.ofReal_zero, mul_zero, add_zero, Complex.ofReal_re,
    Complex.zero_re] at hre
  simp [hc, hre] at hdelta

/-- Exact boundary real part of the scalar quotient. -/
theorem boundary_quotient_re (a b c : ℝ) (t : ℂ) :
    (((t*a+Complex.I*c)/((b : ℂ)+Complex.I*t*c)).re)=
      t.re*(a*b+c^2)/Complex.normSq ((b : ℂ)+Complex.I*t*c) := by
  simp only [Complex.div_re, Complex.add_re, Complex.add_im, Complex.mul_re,
    Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
    Complex.I_im, zero_mul, mul_zero, one_mul, add_zero, zero_add,
    zero_sub, sub_zero]
  ring

theorem quotient_phase (a b c : ℝ) (ω t : ℂ) (hω : ω≠0) :
    (t*(ω*a)+ω*Complex.I*c)/(ω*b+t*(ω*Complex.I*c))=
      (t*a+Complex.I*c)/((b : ℂ)+Complex.I*t*c) := by
  calc
    _ = (ω*(t*a+Complex.I*c))/(ω*((b : ℂ)+Complex.I*t*c)) := by
      congr 1 <;> ring
    _ = _ := mul_div_mul_left _ _ hω

/-- A scalar positive-real quotient prevents every RHP three-state zero. -/
theorem threeState_ne_zero_of_quotient (A B C t u : ℂ)
    (hden : B+t*C≠0) (hquot : 0≤((t*A+C)/(B+t*C)).re) (hu : 0<u.re) :
    t*A+C+u*(B+t*C)≠0 := by
  have hsum : u+(t*A+C)/(B+t*C)≠0 := by
    intro hz
    have hr := congrArg Complex.re hz
    simp only [Complex.add_re, Complex.zero_re] at hr
    linarith
  have heq : t*A+C+u*(B+t*C)=(B+t*C)*(u+(t*A+C)/(B+t*C)) := by
    field_simp
    ring
  rw [heq]
  exact mul_ne_zero hden hsum

/-- A strict-delta bridge. Boundary root cases are included explicitly via
`boundary_denominator_ne_zero`. The sole infinity hypothesis is existence of
a finite limit of the displayed rational quotient, not its stability or sign. -/
theorem threeState_stable_of_strict_delta (A B C : ℂ[X])
    (a b c : ℝ→ℝ) (ω : ℂ) (hω : ω≠0)
    (hA : ∀ x : ℝ, A.eval (x*Complex.I)=ω*a x)
    (hB : ∀ x : ℝ, B.eval (x*Complex.I)=ω*b x)
    (hC : ∀ x : ℝ, C.eval (x*Complex.I)=ω*Complex.I*c x)
    (hdelta : ∀ x : ℝ, 0<a x*b x+c x^2)
    (hCstable : ∀ z : ℂ, 0<z.re→C.eval z≠0)
    (hBPR : ∀ z : ℂ, 0<z.re→0<(B.eval z/C.eval z).re)
    (hinfinity : ∀ t : ℂ, 0<t.re→∃ l : ℂ,
      Tendsto (fun z=>(t*A.eval z+C.eval z)/(B.eval z+t*C.eval z))
        (cobounded ℂ) (𝓝 l)) :
    ∀ z t u : ℂ, 0<z.re→0<t.re→0<u.re→
      t*A.eval z+C.eval z+u*(B.eval z+t*C.eval z)≠0 := by
  intro z t u hz ht hu
  have hboundaryden (x : ℝ) : B.eval (x*Complex.I)+t*C.eval (x*Complex.I)≠0 := by
    rw [hB, hC]
    have heq : ω*(b x : ℂ)+t*(ω*Complex.I*c x)=
      ω*((b x : ℂ)+Complex.I*t*c x) := by ring
    rw [heq]
    exact mul_ne_zero hω (boundary_denominator_ne_zero _ _ _ t (hdelta x) ht)
  have hclosedden (w : ℂ) (hw : 0≤w.re) : B.eval w+t*C.eval w≠0 := by
    by_cases hwp : 0<w.re
    · exact denominator_ne_zero _ _ t (hCstable w hwp) (hBPR w hwp) ht
    · have hwr : w.re=0 := by linarith
      have heq : w=(w.im : ℂ)*Complex.I := by
        apply Complex.ext <;> simp [hwr, Complex.mul_re, Complex.mul_im]
      rw [heq]
      exact hboundaryden w.im
  let f : ℂ→ℂ := fun w=>(t*A.eval w+C.eval w)/(B.eval w+t*C.eval w)
  have hdiff : DiffContOnCl ℂ f {w : ℂ | 0<w.re} := by
    apply DifferentiableOn.diffContOnCl
    rw [Complex.closure_setOfPred_lt_re]
    intro w hw
    exact ((A.differentiableAt.const_mul t).add C.differentiableAt).div
      (B.differentiableAt.add (C.differentiableAt.const_mul t)) (hclosedden w hw)
      |>.differentiableWithinAt
  have hboundary : ∀ x : ℝ, 0≤(f (x*Complex.I)).re := by
    intro x
    dsimp [f]
    rw [hA, hB, hC, quotient_phase _ _ _ ω t hω, boundary_quotient_re]
    exact div_nonneg (mul_nonneg ht.le (hdelta x).le) (Complex.normSq_nonneg _)
  obtain ⟨l, hl⟩ := hinfinity t ht
  have hquot := re_nonneg_of_boundary_of_tendsto f hdiff hboundary l hl z hz.le
  exact threeState_ne_zero_of_quotient _ _ _ t u (hclosedden z hz.le) hquot hu

end Schett.ScalarThreeStateBridge
