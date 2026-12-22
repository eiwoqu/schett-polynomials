import Schett.RootTransfer
import Mathlib.Algebra.Polynomial.Reverse

/-! The direct Cayley orientation can be retained using reflection at the
formal degree, without assuming reciprocal symmetry of the original slice. -/
namespace Schett

 theorem nonpositive_real_zeros_of_reflect {q : Polynomial ℝ} {d : ℕ}
    (hdegree : q.natDegree≤d) (hreflect : HasNonpositiveRealZeros (q.reflect d)) :
    HasNonpositiveRealZeros q := by
  intro z hz
  by_cases hzero : z=0
  · subst z
    simp
  letI : Invertible z := invertibleOfNonzero hzero
  have hr : (q.reflect d).eval₂ (algebraMap ℝ ℂ) z⁻¹=0 := by
    simpa only [invOf_eq_inv] using
      (Polynomial.eval₂_reflect_eq_zero_iff (algebraMap ℝ ℂ) z d q hdegree).mpr hz
  have hloc := hreflect z⁻¹ hr
  have hn : 0<Complex.normSq z := Complex.normSq_pos.mpr hzero
  rw [Complex.inv_im,Complex.inv_re] at hloc
  constructor
  · have hz' := (div_eq_zero_iff).mp hloc.1
    rcases hz' with him | hnorm
    · linarith
    · exact False.elim ((ne_of_gt hn) hnorm)
  · simpa using (div_le_iff₀ hn).mp hloc.2

 theorem nonpositive_real_zeros_of_stable_or_zero_reflected_output
    {q : Polynomial ℝ} {d ε : ℕ} {Y : Polynomial ℂ} {k : ℂ}
    (hdegree : q.natDegree≤d) (hq : q≠0) (hk : k≠0)
    (hidentity : Y=Polynomial.C k*parityLiftPolynomial (q.reflect d) ε)
    (hstable : Y=0 ∨ ∀w:ℂ,0<w.re→Y.eval w≠0) : HasNonpositiveRealZeros q := by
  apply nonpositive_real_zeros_of_reflect hdegree
  exact nonpositive_real_zeros_of_stable_or_zero_output
    (fun h=>hq (Polynomial.reflect_eq_zero_iff.mp h)) hk hidentity hstable

 theorem parityLift_reflect_eval (q : Polynomial ℝ) (d ε : ℕ)
    (hdegree : q.natDegree≤d) (w : ℂ) (hw : w≠0) :
    (parityLiftPolynomial (q.reflect d) ε).eval w=
      w^(2*d+ε)*q.eval₂ (algebraMap ℝ ℂ) (w⁻¹^2) := by
  letI : Invertible (w⁻¹^2) := invertibleOfNonzero (pow_ne_zero _ (inv_ne_zero hw))
  have he := Polynomial.eval₂_reflect_mul_pow (algebraMap ℝ ℂ) (w⁻¹^2) d q hdegree
  simp only [invOf_eq_inv,inv_pow,inv_inv] at he
  rw [parityLiftPolynomial_eval]
  simp only [inv_pow]
  rw [← he]
  simp only [pow_add,pow_mul]
  field_simp

end Schett
