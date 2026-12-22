import Schett.FiniteCoefficientFunctional
import RealRooted.LiebSokalPointwise

/-! Coordinate logarithmic derivatives of actual joint RHP stable polynomials
have nonnegative real part. Constant coordinate slices are included. -/
namespace Schett.RightHalfPlaneLogDerivative

open Polynomial RealRooted
open Schett.FiniteCoefficientFunctional

 theorem reciprocal_difference_re_pos (z r : ℂ) (hz : 0 < z.re) (hr : r.re ≤ 0) :
    0 < (1/(z-r)).re := by
  have hdiff : 0 < (z-r).re := by simp only [Complex.sub_re]; linarith
  have hne : z-r≠0 := by intro h; simp only [h, Complex.zero_re] at hdiff; linarith
  rw [one_div, Complex.inv_re]
  exact div_pos hdiff (Complex.normSq_pos.mpr hne)

 theorem polynomial_log_derivative_re_nonneg (p : ℂ[X])
    (hp : IsRightHalfPlaneStable p) (z : ℂ) (hz : 0 < z.re) :
    0 ≤ (p.derivative.eval z/p.eval z).re := by
  have hpz := hp z hz
  have hpne : p≠0 := by
    intro h
    apply hpz
    simp only [h, Polynomial.eval_zero]
  have hr : ∀r∈p.roots, r.re ≤ 0 := by
    intro r hr
    exact le_of_not_gt (fun hpos => hp r hpos ((Polynomial.mem_roots hpne).mp hr))
  rw [(IsAlgClosed.splits p).eval_derivative_div_eval_of_ne_zero hpz]
  have hs : 0 ≤ (p.roots.map (fun r => (1/(z-r)).re)).sum := by
    apply Multiset.sum_nonneg
    intro t ht
    obtain ⟨r, hrmem, rfl⟩ := Multiset.mem_map.mp ht
    exact (reciprocal_difference_re_pos z r hz (hr r hrmem)).le
  have heq : (p.roots.map (fun r => 1/(z-r))).sum.re=
      (p.roots.map (fun r => (1/(z-r)).re)).sum := by
    change Complex.reAddGroupHom ((p.roots.map (fun r => 1/(z-r))).sum)=_
    rw [map_multiset_sum Complex.reAddGroupHom]
    simp only [Multiset.map_map, Function.comp_def]
    rfl
  rwa [heq]

 theorem coordinate_log_derivative_re_nonneg {σ : Type*} {P : MvPolynomial σ ℂ}
    (hP : MvRightHalfPlaneStable P) (i : σ) (z : σ→ℂ) (hz : ∀j, 0 < (z j).re) :
    0 ≤ (MvPolynomial.eval z (MvPolynomial.pderiv i P)/MvPolynomial.eval z P).re := by
  classical
  let p : ℂ[X] := affineLineRestriction
    (Function.update z i 0) (Function.update (0 : σ→ℂ) i 1) P
  have hp : IsRightHalfPlaneStable p := by
    intro t ht
    dsimp [p]
    rw [eval_affineLineRestriction_coordinate]
    apply hP
    intro j
    by_cases hji : j=i
    · subst j
      simpa using ht
    · simp [hji, hz j]
  have hratio := polynomial_log_derivative_re_nonneg p hp (z i) (hz i)
  dsimp [p] at hratio
  rw [affineLineRestriction_derivative_coordinate,
    eval_affineLineRestriction_coordinate,
    eval_affineLineRestriction_coordinate] at hratio
  simpa using hratio

 theorem nonzero_pencil_of_ratio (a b y : ℂ) (ha : a≠0)
    (hRe : 0 ≤ (b/a).re) (hy : 0 < y.re) : a+y*b≠0 := by
  have hyne : y≠0 := by intro h; simp only [h, Complex.zero_re] at hy; linarith
  intro hzero
  have hratio : b/a= -(1/y) := by
    field_simp
    linear_combination hzero
  have hinv : 0 < (1/y).re := by
    rw [one_div, Complex.inv_re]
    exact div_pos hy (Complex.normSq_pos.mpr hyne)
  rw [hratio, Complex.neg_re] at hRe
  linarith

 theorem stable_pencil_of_ratio {σ : Type*} (P Q : MvPolynomial σ ℂ)
    (hP : MvRightHalfPlaneStable P)
    (hRe : ∀z : σ→ℂ, (∀i, 0 < (z i).re) →
      0 ≤ (MvPolynomial.eval z Q/MvPolynomial.eval z P).re) :
    MvRightHalfPlaneStable
      (MvPolynomial.rename some P+MvPolynomial.X none*MvPolynomial.rename some Q) := by
  intro z hz
  simp only [MvPolynomial.eval_add, MvPolynomial.eval_mul, MvPolynomial.eval_X,
    MvPolynomial.eval_rename]
  exact nonzero_pencil_of_ratio _ _ _ (hP (z∘some) (fun i=>hz (some i)))
    (hRe (z∘some) (fun i=>hz (some i))) (hz none)

end Schett.RightHalfPlaneLogDerivative
