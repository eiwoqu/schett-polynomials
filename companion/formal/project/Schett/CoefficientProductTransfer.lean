import Schett.FunctionalPolarization
import Schett.AllPhysicalKernels

/-! Exact coefficient-functionals on arbitrary finite products, including
their paired and three-state positive-real quotients. -/
namespace Schett.CoefficientProductTransfer

open Polynomial Finset RealRooted
open Schett.FiniteCoefficientFunctional Schett.FunctionalPolarization
open Schett.KernelEuler Schett.KernelCoefficients Schett.KernelPairs

noncomputable def functional (p n : ℕ) : ℂ[X]→ₗ[ℂ]ℂ where
  toFun := apply p n
  map_add' f g := by simp [apply,mul_add,Finset.sum_add_distrib]
  map_smul' c f := by
    simp only [apply,coeff_smul,smul_eq_mul,RingHom.id_apply,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k hk
    ring

@[simp] theorem functional_X_pow (p n k : ℕ) :
    functional p n (X^k)=(weight p n k : ℂ) := by
  change apply p n (X^k)=_
  simpa only [monomial_one_right_eq_X_pow,mul_one] using apply_monomial p n k (1:ℂ)

theorem symbol_functional (p D n : ℕ) : symbol D (functional p n)=A p D n := by
  rw [← binomialSymbol_eq_kernel]
  simp [symbol,binomialSymbol]

@[simp] theorem symbol_add (D : ℕ) (S T : ℂ[X]→ₗ[ℂ]ℂ) :
    symbol D (S+T)=symbol D S+symbol D T := by
  simp [symbol,mul_add,map_add,Finset.sum_add_distrib]

@[simp] theorem symbol_smul (D : ℕ) (t : ℂ) (T : ℂ[X]→ₗ[ℂ]ℂ) :
    symbol D (t • T)=C t*symbol D T := by
  simp only [symbol,LinearMap.smul_apply,smul_eq_mul,Finset.mul_sum,C_mul_monomial]
  apply Finset.sum_congr rfl
  intro k hk
  congr 1
  ring

noncomputable def previous (p n : ℕ) : ℂ[X]→ₗ[ℂ]ℂ :=
  if n=0 then 0 else functional (p+1) (n-1)

@[simp] theorem previous_zero (p : ℕ) : previous p 0=0 := by simp [previous]
@[simp] theorem previous_succ (p n : ℕ) : previous p (n+1)=functional (p+1) n := by
  simp [previous]

theorem symbol_previous (p D n : ℕ) : symbol D (previous p n)=Ckernel p D n := by
  cases n with
  | zero =>
    ext d
    simp [symbol,previous,Ckernel,finitePolynomial,coeffC]
  | succ n => rw [previous_succ,symbol_functional,Ckernel_succ]

noncomputable def product {ι : Type*} [Fintype ι] (z : ι→ℂ) : ℂ[X] :=
  ∏ i,(1+C (z i)*X)

theorem functional_product_ne_zero {ι : Type*} [Fintype ι]
    (p n : ℕ) (hD : 0<Fintype.card ι) (hbound : Fintype.card ι≤2*p)
    (z : ι→ℂ) (hz : ∀i,0<(z i).re) : functional p n (product z)≠0 := by
  apply functional_one_add_product_ne_zero
  rw [symbol_functional]
  exact Schett.FiniteKernelTransfer.kernel_stable p _ n hD hbound
  exact hz

theorem cross_pencil_product_ne_zero {ι : Type*} [Fintype ι]
    (p k : ℕ) (hD : 0<Fintype.card ι) (hbound : Fintype.card ι≤2*p)
    (z : ι→ℂ) (hz : ∀i,0<(z i).re) (t : ℂ) (ht : 0≤t.re) :
    functional p (k+1) (product z)+t*functional (p+1) k (product z)≠0 := by
  change (functional p (k+1)+t • functional (p+1) k) (product z)≠0
  apply functional_one_add_product_ne_zero
  rw [symbol_add,symbol_smul,symbol_functional,symbol_functional,← Ckernel_succ]
  exact cross_weight_kernel_pencil p _ k hD hbound t ht
  exact hz

theorem same_pencil_product_ne_zero {ι : Type*} [Fintype ι]
    (p k : ℕ) (hD : 0<Fintype.card ι) (hbound : Fintype.card ι≤2*p)
    (z : ι→ℂ) (hz : ∀i,0<(z i).re) (t : ℂ) (ht : 0≤t.re) :
    functional p (k+1) (product z)+t*functional p k (product z)≠0 := by
  change (functional p (k+1)+t • functional p k) (product z)≠0
  apply functional_one_add_product_ne_zero
  rw [symbol_add,symbol_smul,symbol_functional,symbol_functional]
  exact same_weight_kernel_pencil p _ k hD hbound t ht
  exact hz

theorem ratio_re_pos_of_pencils (a b : ℂ) (hb : b≠0)
    (h : ∀t:ℂ,0≤t.re→a+t*b≠0) : 0<(a/b).re := by
  by_contra hn
  have ht : 0≤(-(a/b)).re := by simpa only [Complex.neg_re] using neg_nonneg.mpr (le_of_not_gt hn)
  apply h (-(a/b)) ht
  field_simp [hb]
  ring

theorem cross_product_ratio_re_pos {ι : Type*} [Fintype ι]
    (p k : ℕ) (hD : 0<Fintype.card ι) (hbound : Fintype.card ι≤2*p)
    (z : ι→ℂ) (hz : ∀i,0<(z i).re) :
    0<(functional p (k+1) (product z)/functional (p+1) k (product z)).re := by
  apply ratio_re_pos_of_pencils
  · exact functional_product_ne_zero (p+1) k hD (by omega) z hz
  · exact cross_pencil_product_ne_zero p k hD hbound z hz

theorem same_product_ratio_re_pos {ι : Type*} [Fintype ι]
    (p k : ℕ) (hD : 0<Fintype.card ι) (hbound : Fintype.card ι≤2*p)
    (z : ι→ℂ) (hz : ∀i,0<(z i).re) :
    0<(functional p (k+1) (product z)/functional p k (product z)).re := by
  apply ratio_re_pos_of_pencils
  · exact functional_product_ne_zero p k hD hbound z hz
  · exact same_pencil_product_ne_zero p k hD hbound z hz

theorem threeState_product_ne_zero {ι : Type*} [Fintype ι]
    (p n : ℕ) (hp : 1≤p) (hD : 1≤Fintype.card ι)
    (hdegree : Fintype.card ι+1≤2*p) (hoverlap : 2*Fintype.card ι≤3*p+1)
    (z : ι→ℂ) (hz : ∀i,0<(z i).re) (t u : ℂ) (ht : 0<t.re) (hu : 0<u.re) :
    t*functional p n (product z)+previous p n (product z)+
      u*(functional (p+1) n (product z)+t*previous p n (product z))≠0 := by
  change (t • functional p n+previous p n+
    u • (functional (p+1) n+t • previous p n)) (product z)≠0
  apply functional_one_add_product_ne_zero
  · rw [symbol_add,symbol_add,symbol_smul,symbol_smul,symbol_add,symbol_smul,
      symbol_functional,symbol_functional,symbol_previous]
    intro w hw
    simp only [eval_add,eval_mul,eval_C]
    exact Schett.AllPhysicalKernels.finite_threeState_stable_overlap p _ n
      hp hD hdegree hoverlap w t u hw ht hu
  · exact hz

theorem threeState_denominator_ne_zero {ι : Type*} [Fintype ι]
    (p n : ℕ) (hD : 0<Fintype.card ι) (hbound : Fintype.card ι≤2*(p+1))
    (z : ι→ℂ) (hz : ∀i,0<(z i).re) (t : ℂ) (ht : 0≤t.re) :
    functional (p+1) n (product z)+t*previous p n (product z)≠0 := by
  cases n with
  | zero => simpa using functional_product_ne_zero (p+1) 0 hD hbound z hz
  | succ n =>
    simpa only [previous_succ] using same_pencil_product_ne_zero (p+1) n hD hbound z hz t ht

theorem threeState_product_ratio_nonneg {ι : Type*} [Fintype ι]
    (p n : ℕ) (hp : 1≤p) (hD : 1≤Fintype.card ι)
    (hdegree : Fintype.card ι+1≤2*p) (hoverlap : 2*Fintype.card ι≤3*p+1)
    (z : ι→ℂ) (hz : ∀i,0<(z i).re) (t : ℂ) (ht : 0<t.re) :
    0≤((t*functional p n (product z)+previous p n (product z))/
      (functional (p+1) n (product z)+t*previous p n (product z))).re := by
  let a := t*functional p n (product z)+previous p n (product z)
  let b := functional (p+1) n (product z)+t*previous p n (product z)
  have hb : b≠0 := threeState_denominator_ne_zero p n hD (by omega) z hz t (le_of_lt ht)
  change 0≤(a/b).re
  by_contra hn
  have hu : 0<(-(a/b)).re := by simpa only [Complex.neg_re] using neg_pos.mpr (lt_of_not_ge hn)
  have h := threeState_product_ne_zero p n hp hD hdegree hoverlap z hz t (-(a/b)) ht hu
  change a+(-(a/b))*b≠0 at h
  apply h
  field_simp [hb]
  ring

end Schett.CoefficientProductTransfer
