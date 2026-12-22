import Schett.JointDifferentialTransfer
import Schett.FunctionalPolarization

/-! The polynomial coefficient-contraction part of the B=0 branch.
The literal source and original-tree normalization are separate identities. -/
namespace Schett.ZeroOddCountContraction

open MvPolynomial
open Schett.FiniteCoefficientFunctional Schett.JointDifferentialTransfer

noncomputable def z : MvPolynomial (Option Unit) ℂ := X none
noncomputable def rho : MvPolynomial (Option Unit) ℂ := X (some ())
noncomputable def N : MvPolynomial (Option Unit) ℂ := (rho+z)*(1+rho*z)

theorem one_add_mul_ne_zero (a b : ℂ) (ha : 0<a.re) (hb : 0<b.re) : 1+a*b≠0 := by
  have hbn : b≠0 := by intro h; simpa [h] using hb
  have hi := Schett.FunctionalPolarization.re_inv_pos b hb
  have hn : a+b⁻¹≠0 := by
    intro h
    have hp : 0<(a+b⁻¹).re := by simpa only [Complex.add_re] using add_pos ha hi
    simpa [h] using hp
  have he : 1+a*b=(a+b⁻¹)*b := by field_simp [hbn]; ring
  rw [he]
  exact mul_ne_zero hn hbn

theorem N_stable : MvRightHalfPlaneStable N := by
  intro v hv
  simp only [N,rho,z,map_mul,map_add,map_one,eval_X]
  apply mul_ne_zero
  · intro h
    have hp : 0<(v (some ())+v none).re := by
      simpa only [Complex.add_re] using add_pos (hv (some ())) (hv none)
    simpa [h] using hp
  · exact one_add_mul_ne_zero _ _ (hv (some ())) (hv none)

theorem N_degree : N.degreeOf none≤2 := by
  have h1 : (rho+z).degreeOf none≤1 := (degreeOf_add_le _ _ _).trans (by simp [rho,z,degreeOf_X])
  have h2 : (rho*z).degreeOf none≤1 := (degreeOf_mul_le _ _ _).trans (by simp [rho,z,degreeOf_X])
  have h3 : (1+rho*z).degreeOf none≤1 := (degreeOf_add_le _ _ _).trans (max_le (by simp) h2)
  exact (degreeOf_mul_le none _ _).trans (by omega)

noncomputable def numerator (A C : ℕ) (F : MvPolynomial (Option Unit) ℂ) :
    MvPolynomial (Option Unit) ℂ := z*N^C*jointField (4*(A+1)) F

noncomputable def contraction (A C : ℕ) (F : MvPolynomial (Option Unit) ℂ) :
    MvPolynomial Unit ℂ := coefficient (2*(A+C+1)+1) C (numerator A C F)

theorem numerator_degree (A C : ℕ) (F : MvPolynomial (Option Unit) ℂ)
    (hdegree : F.degreeOf none≤4*(A+1)) :
    (numerator A C F).degreeOf none≤4*(A+1)+2*C+1 := by
  have hfield := jointField_degree (4*(A+1)) F hdegree
  have hpower : (N^C).degreeOf none≤2*C := by
    exact (degreeOf_pow_le none N C).trans (by nlinarith [N_degree])
  have hfirst : (z*N^C).degreeOf none≤1+2*C :=
    (degreeOf_mul_le _ _ _).trans (by simpa [z] using Nat.add_le_add_left hpower 1)
  exact (degreeOf_mul_le none _ _).trans (by omega)

theorem numerator_stable (A C : ℕ) (F : MvPolynomial (Option Unit) ℂ)
    (hdegree : F.degreeOf none≤4*(A+1)) (hF : MvRightHalfPlaneStable F) :
    MvRightHalfPlaneStable (numerator A C F) := by
  intro v hv
  simp only [numerator,z,map_mul,map_pow,eval_X]
  exact mul_ne_zero (mul_ne_zero (by intro h; simpa [h] using hv none)
    (pow_ne_zero C (N_stable v hv)))
    (jointField_stable (4*(A+1)) (by omega) F hdegree hF v hv)

theorem contraction_stable_or_zero (A C : ℕ) (F : MvPolynomial (Option Unit) ℂ)
    (hdegree : F.degreeOf none≤4*(A+1)) (hF : MvRightHalfPlaneStable F) :
    MvRightHalfPlaneStableOrZero (contraction A C F) := by
  exact coefficient_stable_or_zero (2*(A+C+1)+1) (4*(A+1)+2*C+1) C (by omega)
    (numerator A C F) (numerator_degree A C F hdegree) (numerator_stable A C F hdegree hF)

end Schett.ZeroOddCountContraction
