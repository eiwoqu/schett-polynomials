import Schett.RootTransfer
import Schett.TreePolynomial
import Mathlib.Algebra.Polynomial.Degree.SmallDegree

/-! Constant and linear original slices, with their zero-polynomial boundary
kept explicit. These are proved directly from the original coefficients. -/

namespace Schett

open Polynomial

theorem nonpositive_real_zeros_of_constant {q : ℝ[X]} (hq : q≠0)
    (hd : q.natDegree=0) : HasNonpositiveRealZeros q := by
  have hc := eq_C_of_natDegree_eq_zero hd
  have hc0 : q.coeff 0≠0 := by
    intro hz
    apply hq
    rw [hc,hz,map_zero]
  intro z hz
  rw [hc] at hz
  have hzero : q.coeff 0=0 := by simpa using hz
  exact False.elim (hc0 hzero)

theorem nonpositive_real_zeros_of_nonneg_linear {q : ℝ[X]} (hq : q≠0)
    (hd : q.natDegree≤1) (h0 : 0≤q.coeff 0) (h1 : 0≤q.coeff 1) :
    HasNonpositiveRealZeros q := by
  have hlin := eq_X_add_C_of_natDegree_le_one hd
  by_cases hc1 : q.coeff 1=0
  · have hc : q=C (q.coeff 0) := by simpa [hc1] using hlin
    apply nonpositive_real_zeros_of_constant hq
    rw [hc]
    exact natDegree_C _
  · have h1pos : 0<q.coeff 1 := lt_of_le_of_ne h1 (Ne.symm hc1)
    intro z hz
    rw [hlin] at hz
    simp only [eval₂_add,eval₂_mul,eval₂_X,eval₂_C] at hz
    change (q.coeff 1:ℂ)*z+(q.coeff 0:ℂ)=0 at hz
    have hr := congrArg Complex.re hz
    have hi := congrArg Complex.im hz
    simp only [Complex.mul_re,Complex.mul_im,
      Complex.add_re,Complex.add_im,Complex.ofReal_re,Complex.ofReal_im,
      Complex.zero_re,Complex.zero_im,zero_mul,mul_zero,sub_zero,add_zero,zero_add] at hr hi
    constructor
    · exact (mul_eq_zero.mp hi).resolve_left hc1
    · by_contra hn
      have := mul_pos h1pos (lt_of_not_ge hn)
      linarith

theorem Q_nonpositive_real_zeros_of_degree_le_one (a b i : ℕ) (hq : Q a b i≠0)
    (hd : (Q a b i).natDegree≤1) : HasNonpositiveRealZeros (Q a b i) :=
  nonpositive_real_zeros_of_nonneg_linear hq hd
    (Q_coeff_nonneg a b i 0) (Q_coeff_nonneg a b i 1)

theorem Q_nonpositive_real_zeros_of_top_support (a b i : ℕ) (hq : Q a b i≠0)
    (hi : (a+b)/2 ≤ i+1) : HasNonpositiveRealZeros (Q a b i) := by
  apply Q_nonpositive_real_zeros_of_degree_le_one a b i hq
  have := Q_natDegree_le a b i
  omega

end Schett
