import Schett.KernelEuler
import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Topology.Order.Basic

/-!
Actual initial positivity of the finite-kernel Turan expression. The common
lowest coefficient is derived from the explicit binomial source, not assumed.
-/
namespace Schett.KernelInitialPositive

open Polynomial
open Schett.KernelCoefficients Schett.KernelEuler
open Filter Set
open scoped Topology

/-- Two real polynomials with a common first possible degree and a positive
product of their coefficients at that degree have positive product to the
right of zero. No nonzero constant-term hypothesis on the original pair. -/
theorem polynomial_product_pos_right_of_lowest (P Q : ℝ[X]) (d : Nat)
    (hP : ∀ k<d, P.coeff k=0) (hQ : ∀ k<d, Q.coeff k=0)
    (hcoeff : 0<P.coeff d*Q.coeff d) :
    ∃ epsilon : ℝ, 0<epsilon ∧ ∀ x : ℝ, 0<x → x<epsilon → 0<P.eval x*Q.eval x := by
  obtain ⟨P0, hP0⟩ := (Polynomial.X_pow_dvd_iff).mpr hP
  obtain ⟨Q0, hQ0⟩ := (Polynomial.X_pow_dvd_iff).mpr hQ
  have hpcoeff : P.coeff d=P0.coeff 0 := by
    rw [hP0]
    simpa using Polynomial.coeff_X_pow_mul P0 d 0
  have hqcoeff : Q.coeff d=Q0.coeff 0 := by
    rw [hQ0]
    simpa using Polynomial.coeff_X_pow_mul Q0 d 0
  have hzero : 0<P0.eval 0*Q0.eval 0 := by
    simpa only [← Polynomial.coeff_zero_eq_eval_zero, hpcoeff, hqcoeff] using hcoeff
  have hcont : ContinuousAt (fun x : ℝ => P0.eval x*Q0.eval x) 0 :=
    P0.continuousAt.mul Q0.continuousAt
  have hevent : ∀ᶠ x : ℝ in 𝓝 0, 0<P0.eval x*Q0.eval x :=
    hcont.eventually_const_lt hzero
  obtain ⟨l, u, hlu, hsub⟩ := hevent.exists_Ioo_subset
  refine ⟨u, hlu.2, ?_⟩
  intro x hx hxu
  have hpq := hsub ⟨lt_trans hlu.1 hx, hxu⟩
  have hpow : 0<x^d := pow_pos hx d
  calc
    P.eval x*Q.eval x=x^d*x^d*(P0.eval x*Q0.eval x) := by
      rw [hP0, hQ0]
      simp only [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X]
      ring
    _>0 := mul_pos (mul_pos hpow hpow) hpq

/-- The actual common lowest source degree, including every n>D boundary. -/
def lowestDegree (D n : Nat) : Nat := if n≤D then D-n else (D+n)%2

/-- The stated degree belongs to the exact binomial-convolution support. -/
theorem lowestDegree_support (D n : Nat) (hD : 1≤D) :
    coefficientSupport D n (lowestDegree D n) := by
  unfold lowestDegree coefficientSupport
  split_ifs <;> omega

/-- Every smaller degree is absent from the actual source support. -/
theorem below_lowestDegree_not_support (D n k : Nat) (hk : k<lowestDegree D n) :
    ¬coefficientSupport D n k := by
  unfold lowestDegree at hk
  unfold coefficientSupport
  split_ifs at hk <;> omega

/-- Strict positivity of each unrotated coefficient on its support, including
all n and all positive weights. -/
theorem kernelCoeff_pos_on_support (p D n d : Nat) (hp : 1≤p)
    (hs : coefficientSupport D n d) : 0<kernelCoeff p D n d := by
  have hc : 0<D.choose d := Nat.choose_pos hs.1
  have hm : 0<Nat.multichoose p (seriesIndex D n d) := by
    rw [Nat.multichoose_eq]
    apply Nat.choose_pos
    omega
  have hc' : (0 : Int)<(D.choose d : Int) := by exact_mod_cast hc
  have hm' : (0 : Int)<(Nat.multichoose p (seriesIndex D n d) : Int) := by exact_mod_cast hm
  rw [kernelCoeff, if_pos hs]
  exact mul_pos hc' hm'

/-- The common real phase has square one, at every coefficient index. -/
theorem rotationSign_mul_self (D n d : Nat) : rotationSign D n d*rotationSign D n d=1 := by
  unfold rotationSign
  rw [← pow_add, ← two_mul, pow_mul]
  simp

/-- The actual lowest rotated coefficients have strictly positive product. -/
theorem lowest_rotated_coeff_product_pos (p D n : Nat) (hp : 1≤p) (hD : 1≤D) :
    0<(a (R:=ℝ) p D n).coeff (lowestDegree D n)*
      (b (R:=ℝ) p D n).coeff (lowestDegree D n) := by
  let d := lowestDegree D n
  have hs := lowestDegree_support D n hD
  have hA := kernelCoeff_pos_on_support p D n d hp hs
  have hB := kernelCoeff_pos_on_support (p+1) D n d (by omega) hs
  have hint : 0<rotatedCoeffA p D n d*rotatedCoeffB p D n d := by
    calc
      rotatedCoeffA p D n d*rotatedCoeffB p D n d=
          (rotationSign D n d*rotationSign D n d)*
          (kernelCoeff p D n d*kernelCoeff (p+1) D n d) := by
        dsimp [rotatedCoeffA, rotatedCoeffB, coeffA, coeffB]
        ring
      _=kernelCoeff p D n d*kernelCoeff (p+1) D n d := by rw [rotationSign_mul_self]; ring
      _>0 := mul_pos hA hB
  simp only [coeff_a, coeff_b]
  exact_mod_cast hint

/-- Every coefficient below the common source degree vanishes after rotation. -/
theorem rotated_coeff_below_lowest_zero (p D n k : Nat) (hk : k<lowestDegree D n) :
    (a (R:=ℝ) p D n).coeff k=0 ∧ (b (R:=ℝ) p D n).coeff k=0 := by
  have hs := below_lowestDegree_not_support D n k hk
  simp [rotatedCoeffA, rotatedCoeffB, coeffA, coeffB, kernelCoeff, hs]

/-- Actual A/B product positivity near zero, with no sign hypothesis. -/
theorem kernel_ab_initial_positive (p D n : Nat) (hp : 1≤p) (hD : 1≤D) :
    ∃ epsilon : ℝ, 0<epsilon ∧ ∀ x : ℝ, 0<x → x<epsilon →
      0<(a (R:=ℝ) p D n).eval x*(b p D n).eval x := by
  apply polynomial_product_pos_right_of_lowest (a p D n) (b p D n) (lowestDegree D n)
  · intro k hk
    exact (rotated_coeff_below_lowest_zero p D n k hk).1
  · intro k hk
    exact (rotated_coeff_below_lowest_zero p D n k hk).2
  · exact lowest_rotated_coeff_product_pos p D n hp hD

/-- The missing initial Turan premise follows from the actual finite source. -/
theorem kernel_initial_positive (p D n : Nat) (hp : 1≤p) (hD : 1≤D) :
    ∃ epsilon : ℝ, 0<epsilon ∧ ∀ x : ℝ, 0<x → x<epsilon →
      0<(a (R:=ℝ) p D n).eval x*(b p D n).eval x+((c p D n).eval x)^2 := by
  obtain ⟨epsilon, hepsilon, hpos⟩ := kernel_ab_initial_positive p D n hp hD
  refine ⟨epsilon, hepsilon, ?_⟩
  intro x hx hxe
  have hab := hpos x hx hxe
  nlinarith [sq_nonneg ((c (R:=ℝ) p D n).eval x)]

end Schett.KernelInitialPositive
