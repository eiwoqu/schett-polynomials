import Schett.FiniteCoefficientFunctional

/-! The actual polar vector field in one variable, with arbitrary polynomial
spectators retained jointly. Used by the zero odd-count branch. -/
namespace Schett.JointDifferentialTransfer

open Polynomial RealRooted
open Schett.FiniteCoefficientFunctional Schett.FiniteDifferentialTransfer

noncomputable def fieldOver {R : Type*} [CommRing R] (D : ℕ) (f : R[X]) : R[X] :=
  (1-X^2)*f.derivative+C (D:R)*X*f

theorem map_fieldOver {R S : Type*} [CommRing R] [CommRing S]
    (φ : R→+*S) (D : ℕ) (f : R[X]) :
    (fieldOver D f).map φ=fieldOver D (f.map φ) := by
  simp [fieldOver,Polynomial.derivative_map]

theorem fieldOver_degree_le {R : Type*} [CommRing R] (D : ℕ) (f : R[X])
    (hf : f.natDegree≤D) : (fieldOver D f).natDegree≤D := by
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro j hj
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j≠0)
  have he : fieldOver D f=f.derivative+X*(C (D:R)*f-X*f.derivative) := by
    unfold fieldOver
    ring
  rw [he,coeff_add,coeff_derivative,coeff_X_mul,coeff_sub,coeff_C_mul,
    Schett.KernelEuler.coeff_X_derivative]
  have hz : f.coeff (k+1+1)=0 := coeff_eq_zero_of_natDegree_lt (by omega)
  rw [hz,zero_mul,zero_add]
  rcases eq_or_lt_of_le (by omega : D≤k) with heq | hlt
  · rw [heq]
    ring
  · rw [coeff_eq_zero_of_natDegree_lt (hf.trans_lt hlt)]
    ring

noncomputable def jointField {σ : Type*} (D : ℕ) (F : MvPolynomial (Option σ) ℂ) :
    MvPolynomial (Option σ) ℂ :=
  (MvPolynomial.optionEquivLeft ℂ σ).symm
    (fieldOver D (MvPolynomial.optionEquivLeft ℂ σ F))

theorem jointField_degree {σ : Type*} (D : ℕ) (F : MvPolynomial (Option σ) ℂ)
    (hdegree : F.degreeOf none≤D) : (jointField D F).degreeOf none≤D := by
  rw [← MvPolynomial.natDegree_optionEquivLeft]
  simp only [jointField,AlgEquiv.apply_symm_apply]
  apply fieldOver_degree_le
  simpa only [MvPolynomial.natDegree_optionEquivLeft] using hdegree

theorem jointField_eval {σ : Type*} (D : ℕ) (F : MvPolynomial (Option σ) ℂ)
    (z : σ→ℂ) (w : ℂ) :
    MvPolynomial.eval (fun i=>Option.elim i w z) (jointField D F)=
      (vectorField D ((MvPolynomial.optionEquivLeft ℂ σ F).map (MvPolynomial.eval z))).eval w := by
  rw [MvPolynomial.optionEquivLeft_elim_eval]
  simp only [jointField,AlgEquiv.apply_symm_apply,map_fieldOver]
  rfl

theorem jointField_stable {σ : Type*} (D : ℕ) (hD : 0<D)
    (F : MvPolynomial (Option σ) ℂ) (hdegree : F.degreeOf none≤D)
    (hF : MvRightHalfPlaneStable F) : MvRightHalfPlaneStable (jointField D F) := by
  intro z hz
  let P := (MvPolynomial.optionEquivLeft ℂ σ F).map (MvPolynomial.eval (fun i=>z (some i)))
  have hPdegree : P.natDegree≤D := natDegree_map_le.trans
    (by simpa only [MvPolynomial.natDegree_optionEquivLeft] using hdegree)
  have hP : IsRightHalfPlaneStable P := by
    intro w hw
    have hs := hF (fun i=>Option.elim i w (fun j=>z (some j))) (by
      intro i
      cases i with
      | none => exact hw
      | some j => exact hz (some j))
    rw [MvPolynomial.optionEquivLeft_elim_eval] at hs
    exact hs
  have h := shifted_preserves_stability_of_nonneg D hD 0 (by simp) P hPdegree hP (z none) (hz none)
  have he : z=(fun i=>Option.elim i (z none) (fun j=>z (some j))) := by
    funext i
    cases i <;> rfl
  rw [he,jointField_eval]
  simpa only [shifted,map_zero,zero_mul,add_zero] using h

theorem coefficient_jointField_stable_or_zero {σ : Type*} [Fintype σ]
    (p D n : ℕ) (hD : 0<D) (hbound : D≤2*p)
    (F : MvPolynomial (Option σ) ℂ) (hdegree : F.degreeOf none≤D)
    (hF : MvRightHalfPlaneStable F) :
    MvRightHalfPlaneStableOrZero (coefficient p n (jointField D F)) :=
  coefficient_stable_or_zero p D n hbound (jointField D F)
    (jointField_degree D F hdegree) (jointField_stable D hD F hdegree hF)

end Schett.JointDifferentialTransfer
