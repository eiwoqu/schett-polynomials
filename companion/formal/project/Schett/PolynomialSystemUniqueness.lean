import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Data.Finset.Max
import Mathlib.Tactic

/-! A polynomial proof of uniqueness at an ordinary point of a homogeneous
linear differential system. Minimal root multiplicity replaces an analytic
ODE existence/uniqueness assumption. -/

namespace Schett.PolynomialSystemUniqueness

open Polynomial

theorem no_common_root {ι : Type*} [Fintype ι] (F lead : ι → ℝ[X])
    (M : ι → ι → ℝ[X]) (hne : ∃ i, F i ≠ 0)
    (hode : ∀ i, lead i*(F i).derivative=∑ j, M i j*F j)
    (x : ℝ) (hlead : ∀ i, (lead i).eval x ≠ 0) :
    ¬∀ i, (F i).IsRoot x := by
  classical
  intro hroot
  let s : Finset ι := Finset.univ.filter fun i => F i ≠ 0
  have hs : s.Nonempty := by
    obtain ⟨i, hi⟩ := hne
    exact ⟨i, by simp [s, hi]⟩
  obtain ⟨i, hi, hmin⟩ := Finset.exists_min_image s (fun j => (F j).rootMultiplicity x) hs
  have hFi : F i ≠ 0 := (Finset.mem_filter.mp hi).2
  have hm : 0 < (F i).rootMultiplicity x := (Polynomial.rootMultiplicity_pos hFi).mpr (hroot i)
  have hdiv : ∀ j, (X-C x)^(F i).rootMultiplicity x ∣ F j := by
    intro j
    by_cases hj : F j=0
    · rw [hj]
      exact dvd_zero _
    · exact (Polynomial.le_rootMultiplicity_iff hj).mp (hmin j (by simp [s, hj]))
  have hRHS : (X-C x)^(F i).rootMultiplicity x ∣ ∑ j, M i j*F j := by
    apply Finset.dvd_sum
    intro j _
    exact dvd_mul_of_dvd_right (hdiv j) _
  rw [← hode i] at hRHS
  have hleadne : lead i ≠ 0 := fun h => hlead i (by simp [h])
  have hdne : (F i).derivative ≠ 0 := by
    intro hd
    have he := Polynomial.eq_C_of_derivative_eq_zero hd
    have hr := hroot i
    rw [he] at hr
    simp only [Polynomial.IsRoot.def, Polynomial.eval_C] at hr
    exact hFi (by rw [he, hr, Polynomial.C_0])
  have hmult := (Polynomial.le_rootMultiplicity_iff (mul_ne_zero hleadne hdne)).mpr hRHS
  rw [Polynomial.rootMultiplicity_mul (mul_ne_zero hleadne hdne),
    Polynomial.rootMultiplicity_eq_zero (hlead i), zero_add,
    Polynomial.derivative_rootMultiplicity_of_root (hroot i)] at hmult
  omega

end Schett.PolynomialSystemUniqueness
