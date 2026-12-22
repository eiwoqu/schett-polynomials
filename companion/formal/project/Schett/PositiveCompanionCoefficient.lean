import Schett.PositiveMarkedSide
import Mathlib.Analysis.Complex.Basic

/-! Exact coefficient Euler relation of the inseparable positive-B pair. -/
namespace Schett.PositiveCompanionCoefficient

open Polynomial Schett.PhysicalParameters Schett.MarkedSidePolynomial

 theorem companion_coefficient_real (a b i ell : ℕ) (ha : 0<a)
    (hB : 1≤oddCount a b i) (hsupport : i+1≤(a+b)/2) :
    (oddCount a b i : ℝ)*(physicalCompanion a b i).coeff ell=
      ((gamma a b i+ell : ℕ) : ℝ)*(physicalPhi a b i).coeff ell := by
  have hne : (oddCount a b i : ℝ)≠0 := by exact_mod_cast (show oddCount a b i≠0 by omega)
  rw [Schett.PositiveMarkedSide.physical_companion_identity a b i ha hB hsupport,
    Polynomial.coeff_C_mul,Polynomial.coeff_add,Schett.KernelEuler.coeff_X_derivative,
    Polynomial.coeff_C_mul]
  rw [Nat.cast_add]
  field_simp
  ring

 theorem companion_coefficient_complex (a b i ell : ℕ) (ha : 0<a)
    (hB : 1≤oddCount a b i) (hsupport : i+1≤(a+b)/2) :
    (oddCount a b i : ℂ)*((physicalCompanion a b i).coeff ell : ℂ)=
      ((gamma a b i+ell : ℕ) : ℂ)*((physicalPhi a b i).coeff ell : ℂ) := by
  exact_mod_cast companion_coefficient_real a b i ell ha hB hsupport

end Schett.PositiveCompanionCoefficient
