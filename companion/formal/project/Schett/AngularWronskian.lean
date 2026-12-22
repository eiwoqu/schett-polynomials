import Schett.AngularSource
import RealRooted.MultiplierSequence.PolyaSchur.LaguerrePolya.Inequality

/-! The actual normalized angular source satisfies its differential recurrence.
Laguerre's inequality and an exact telescoping identity orient all consecutive
Wronskians, including parameter zero and arbitrary derivative index. -/
namespace Schett.AngularWronskian

open Polynomial RealRooted Filter Topology
open Schett.AngularSource Schett.CosineLaguerrePolya Schett.MeixnerRecurrence

/-- Finite differential actions commute with the actual LP approximation limit;
no root hypothesis on the symbol is needed for this analytic identity. -/
theorem action_locally_uniform {p : Nat → ℝ[X]} {f : ℂ → ℂ}
    (hlim : TendstoLocallyUniformly
      (fun m z => ((p m).map Complex.ofRealHom).eval z) f atTop) (symbol : ℝ[X]) :
    TendstoLocallyUniformly
      (fun m z => ((HermitePoulain.applyAsDifferentialOperator symbol (p m)).map
        Complex.ofRealHom).eval z) (differentialAction symbol f) atTop := by
  have hk := locally_uniform_polynomial_derivatives hlim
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

 theorem polynomial_action_recurrence (e : ℝ) (n : Nat) (g : ℝ[X]) :
    HermitePoulain.applyAsDifferentialOperator (P e (n+2)) g =
      (HermitePoulain.applyAsDifferentialOperator (P e (n+1)) g).derivative -
        Polynomial.C (((n+1 : Nat) : ℝ)*((n : ℝ)+e))*
          HermitePoulain.applyAsDifferentialOperator (P e n) g := by
  rw [P_add_two, sub_eq_add_neg, ← neg_mul, ← map_neg,
    HermitePoulain.applyAsDifferentialOperator_add,
    HermitePoulain.applyAsDifferentialOperator_X_mul,
    HermitePoulain.applyAsDifferentialOperator_C_mul]
  simp only [map_neg, neg_mul, sub_eq_add_neg]

 theorem action_recurrence {f : ℂ → ℂ} (hf : IsLaguerrePolya f)
    (e : ℝ) (n : Nat) (z : ℂ) :
    differentialAction (P e (n+2)) f z =
      deriv (differentialAction (P e (n+1)) f) z -
        (((n+1 : Nat) : ℂ)*((n : ℂ)+(e : ℂ)))*differentialAction (P e n) f z := by
  rcases hf with ⟨p, hp, hlim⟩
  have h0 := action_locally_uniform hlim (P e n)
  have h1 := action_locally_uniform hlim (P e (n+1))
  have h2 := action_locally_uniform hlim (P e (n+2))
  have hd := locally_uniform_polynomial_derivatives h1 1
  simp only [Function.iterate_one] at hd
  have hdz := hd.tendstoLocallyUniformlyOn.tendsto_at (Set.mem_univ z)
  have h0z := h0.tendstoLocallyUniformlyOn.tendsto_at (Set.mem_univ z)
  have h2z := h2.tendstoLocallyUniformlyOn.tendsto_at (Set.mem_univ z)
  have hsub := hdz.sub
    (tendsto_const_nhds.mul h0z (a := (((n+1 : Nat) : ℂ)*((n : ℂ)+(e : ℂ)))))
  apply tendsto_nhds_unique h2z
  convert hsub using 1
  funext m
  have h := congrArg (fun q : ℝ[X] => (q.map Complex.ofRealHom).eval z)
    (polynomial_action_recurrence e n (p m))
  simpa only [Polynomial.map_sub, Polynomial.eval_sub, Polynomial.map_mul,
    Polynomial.map_C, Polynomial.eval_mul, Polynomial.eval_C,
    Complex.ofRealHom_eq_coe, Complex.ofReal_mul, Complex.ofReal_natCast,
    Complex.ofReal_add] using h

noncomputable def H (e : ℝ) (L n : Nat) : ℂ → ℂ :=
  differentialAction (P e n) (fun z : ℂ => Complex.cos z ^ L)

 theorem factorial_mul_F (e : ℝ) (L n : Nat) (z : ℂ) :
    (n.factorial : ℂ)*F e L n z=H e L n z := by
  have hn : (n.factorial : ℂ)≠0 := by exact_mod_cast Nat.factorial_ne_zero n
  simp only [F, H, Complex.ofReal_inv, Complex.ofReal_natCast]
  rw [← mul_assoc, mul_inv_cancel₀ hn, one_mul]

 theorem F_zero (e : ℝ) (L : Nat) : F e L 0=(fun z : ℂ => Complex.cos z ^ L) := by
  funext z
  simp [F, differentialAction_apply]

 theorem F_one (e : ℝ) (L : Nat) : F e L 1=deriv (F e L 0) := by
  rw [F_zero]
  funext z
  simp [F, differentialAction_apply, Finset.sum_range_succ]

/-- Normalized differential recurrence for the actual entire source. -/
theorem F_recurrence (e : ℝ) (he : 0≤e) (L n : Nat) (z : ℂ) :
    ((n+2 : Nat) : ℂ)*F e L (n+2) z =
      deriv (F e L (n+1)) z - ((n : ℂ)+(e : ℂ))*F e L n z := by
  have hraw := action_recurrence (cosine_pow_isLP L) e n z
  change H e L (n+2) z = deriv (H e L (n+1)) z - _*H e L n z at hraw
  have hfun : H e L (n+1)=(fun w => ((n+1).factorial : ℂ)*F e L (n+1) w) :=
    funext (fun w => (factorial_mul_F e L (n+1) w).symm)
  have hd : deriv (H e L (n+1)) z =
      ((n+1).factorial : ℂ)*deriv (F e L (n+1)) z := by
    rw [hfun]
    exact ((F_isLP e he L (n+1)).differentiable z).hasDerivAt.const_mul _ |>.deriv
  rw [← factorial_mul_F e L (n+2) z, ← factorial_mul_F e L n z, hd] at hraw
  have hfac1 : ((n+1).factorial : ℂ)=((n+1 : Nat) : ℂ)*(n.factorial : ℂ) := by
    rw [Nat.factorial_succ]
    push_cast
    rfl
  have hfac2 : ((n+2).factorial : ℂ)=((n+2 : Nat) : ℂ)*((n+1).factorial : ℂ) := by
    rw [show n+2=(n+1)+1 by omega, Nat.factorial_succ]
    push_cast
    ring
  have hne : ((n+1).factorial : ℂ)≠0 := by exact_mod_cast Nat.factorial_ne_zero (n+1)
  apply mul_left_cancel₀ hne
  calc
    _ = ((n+2).factorial : ℂ)*F e L (n+2) z := by rw [hfac2]; ring
    _ = _ := hraw
    _ = _ := by rw [hfac1]; ring

 theorem F_deriv_recurrence (e : ℝ) (he : 0≤e) (L n : Nat) (z : ℂ) :
    deriv (F e L (n+1)) z = ((n+2 : Nat) : ℂ)*F e L (n+2) z +
      ((n : ℂ)+(e : ℂ))*F e L n z := by
  have h := F_recurrence e he L n z
  linear_combination -h

 theorem F_second_deriv_recurrence (e : ℝ) (he : 0≤e) (L n : Nat) (z : ℂ) :
    deriv (deriv (F e L (n+1))) z =
      ((n+2 : Nat) : ℂ)*deriv (F e L (n+2)) z +
        ((n : ℂ)+(e : ℂ))*deriv (F e L n) z := by
  have hfun := funext (F_deriv_recurrence e he L n)
  rw [hfun]
  exact ((((F_isLP e he L (n+2)).differentiable z).hasDerivAt.const_mul _).add
    (((F_isLP e he L n).differentiable z).hasDerivAt.const_mul _)).deriv

/-- Orientation F_n' F_(n+1) - F_n F_(n+1)', at a real argument. -/
noncomputable def W (e : ℝ) (L n : Nat) (x : ℝ) : ℝ :=
  (deriv (F e L n) (x : ℂ)).re * (F e L (n+1) (x : ℂ)).re -
    (F e L n (x : ℂ)).re * (deriv (F e L (n+1)) (x : ℂ)).re

 theorem wronskian_step (e : ℝ) (he : 0≤e) (L n : Nat) (x : ℝ) :
    ((n+2 : Nat) : ℝ)*W e L (n+1) x =
      (deriv (F e L (n+1)) (x : ℂ)).re^2 -
        (F e L (n+1) (x : ℂ)).re *
          (deriv (deriv (F e L (n+1))) (x : ℂ)).re +
            ((n : ℝ)+e)*W e L n x := by
  have h1 := congrArg Complex.re (F_deriv_recurrence e he L n (x : ℂ))
  have h2 := congrArg Complex.re (F_second_deriv_recurrence e he L n (x : ℂ))
  simp only [Complex.add_re, Complex.mul_re, Complex.natCast_re,
    Complex.natCast_im, Complex.ofReal_re, Complex.ofReal_im, Complex.add_im,
    add_zero, zero_mul, sub_zero] at h1 h2
  dsimp [W]
  simp only [show n+1+1=n+2 by omega]
  rw [h1, h2]
  ring

/-- Actual consecutive angular Wronskians are nonnegative for every n and L.
There is no upper bound on n relative to the cosine power, and e=0 is included. -/
theorem wronskian_nonneg (e : ℝ) (he : 0≤e) (L n : Nat) (x : ℝ) :
    0≤W e L n x := by
  induction n with
  | zero =>
      have h := (F_isLP e he L 0).laguerre_form_nonneg x
      simpa only [W, Nat.zero_add, F_one, pow_two] using h
  | succ n ih =>
      have hlag := (F_isLP e he L (n+1)).laguerre_form_nonneg x
      have hc : 0≤(n : ℝ)+e := add_nonneg (Nat.cast_nonneg n) he
      have hp : 0<((n+2 : Nat) : ℝ) := by positivity
      have hs := wronskian_step e he L n x
      have hprod : 0≤((n+2 : Nat) : ℝ)*W e L (n+1) x := by
        rw [hs]
        exact add_nonneg hlag (mul_nonneg hc ih)
      exact nonneg_of_mul_nonneg_right hprod hp

/-- Derivative of the exact real restriction, for real-variable downstream use. -/
theorem realF_hasDerivAt (e : ℝ) (he : 0≤e) (L n : Nat) (x : ℝ) :
    HasDerivAt (realF e L n) (deriv (F e L n) (x : ℂ)).re x := by
  exact ((F_isLP e he L n).differentiable (x : ℂ)).hasDerivAt.real_of_complex

theorem realF_deriv (e : ℝ) (he : 0≤e) (L n : Nat) :
    deriv (realF e L n)=(fun x : ℝ => (deriv (F e L n) (x : ℂ)).re) :=
  funext (fun x => (realF_hasDerivAt e he L n x).deriv)

theorem real_wronskian_nonneg (e : ℝ) (he : 0≤e) (L n : Nat) (x : ℝ) :
    0≤deriv (realF e L n) x * realF e L (n+1) x -
      realF e L n x * deriv (realF e L (n+1)) x := by
  simpa only [realF_deriv e he, realF, W] using wronskian_nonneg e he L n x

end Schett.AngularWronskian
