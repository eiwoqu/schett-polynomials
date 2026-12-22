import Schett.MarkedSidePolynomial

/-! The physical marked side for every positive odd-count parameter,
including i=0 with even a+b. The B=0 branch is not included. -/
namespace Schett.PositiveMarkedSide

open Polynomial Schett.PhysicalParameters Schett.MarkedSidePolynomial

theorem derivative_parameter_identity_positive (a b i : ℕ)
    (hB : 1 ≤ oddCount a b i) : 1 ≤ oddCount a b i ∧
      derivativeShift a b i+removed a b i=oddCount a b i-1+gamma a b i := by
  refine ⟨hB, ?_⟩
  simp only [derivativeShift, halfTail, alpha, epsilon, removed, deltaIndex, oddCount, gamma] at *
  omega

theorem extractIndex_pos (a b i : ℕ) (hb : 0 < b) (hB : 1 ≤ oddCount a b i) :
    1 ≤ extractIndex a b i := by
  simp only [extractIndex,halfTail,alpha,oddCount,epsilon] at *
  omega

theorem physical_a0_nonneg (a b i : ℕ) :
    0 ≤ 2*(removed a b i : ℝ)+1-(alpha a : ℝ) := by
  have h : alpha a ≤ 1 := by unfold alpha; omega
  have h' : (alpha a : ℝ) ≤ 1 := by exact_mod_cast h
  have hr : 0 ≤ (removed a b i : ℝ) := by positivity
  linarith

 theorem physical_marking_parameters (a b i : Nat) (ha : 0 < a) (hB : 1 ≤ oddCount a b i)
    (hsupport : i+1 ≤ (a+b)/2) :
    removed a b i ≤ (originalF a).natDegree ∧
    derivativeShift a b i+removed a b i=oddCount a b i-1+gamma a b i ∧
    removed a b i*gamma a b i=0 ∧
    (originalF a).natDegree-removed a b i=markerDegree a b i := by
  have hpar := original_parameter_identities a b i ha hsupport
  have hrA := hpar.2.2.2.2.2.1
  have hK := hpar.2.2.2.2.2.2.2.2.1
  simp only [remaining] at hK
  refine ⟨?_, (derivative_parameter_identity_positive a b i hB).2, removed_mul_gamma a b i, ?_⟩
  · rw [originalF_natDegree a ha]
    omega
  · rw [originalF_natDegree a ha]
    unfold markerDegree remaining
    omega

 theorem physicalPhi_natDegree (a b i : Nat) (ha : 0 < a) (hB : 1 ≤ oddCount a b i)
    (hsupport : i+1 ≤ (a+b)/2) :
    (physicalPhi a b i).natDegree=markerDegree a b i := by
  have h := physical_marking_parameters a b i ha hB hsupport
  exact (phi_natDegree (originalF a) (fun j hj => originalF_coeff_pos a j ha hj)
    (derivativeShift a b i) (oddCount a b i-1) (removed a b i) (gamma a b i) h.1 h.2.1).trans h.2.2.2

 theorem physicalPhi_coeff_zero_pos (a b i : Nat) (ha : 0 < a) (hB : 1 ≤ oddCount a b i)
    (hsupport : i+1 ≤ (a+b)/2) : 0 < (physicalPhi a b i).coeff 0 := by
  have h := physical_marking_parameters a b i ha hB hsupport
  exact phi_coeff_pos (originalF a) (fun j hj => originalF_coeff_pos a j ha hj)
    (derivativeShift a b i) (oddCount a b i-1) (removed a b i) (gamma a b i)
      h.1 h.2.1 0 (Nat.zero_le _)

 theorem physicalPhi_splits (a b i : Nat) (ha : 0 < a) (hB : 1 ≤ oddCount a b i)
    (hsupport : i+1 ≤ (a+b)/2) : (physicalPhi a b i).Splits := by
  have h := physical_marking_parameters a b i ha hB hsupport
  exact phi_splits (originalF a) (originalF_splits a) (derivativeShift a b i)
    (oddCount a b i-1) (removed a b i) (gamma a b i) h.1 h.2.1 h.2.2.1

 theorem physicalPhi_roots_neg (a b i : Nat) (ha : 0 < a) (hB : 1 ≤ oddCount a b i)
    (hsupport : i+1 ≤ (a+b)/2) (x : ℝ) (hx : (physicalPhi a b i).IsRoot x) : x < 0 := by
  have h := physical_marking_parameters a b i ha hB hsupport
  exact phi_roots_neg (originalF a) (fun j hj => originalF_coeff_pos a j ha hj)
    (derivativeShift a b i) (oddCount a b i-1) (removed a b i) (gamma a b i) h.1 h.2.1 x hx

 theorem physical_forced_factor (a b i : Nat) (ha : 0 < a) (hB : 1 ≤ oddCount a b i)
    (hsupport : i+1 ≤ (a+b)/2) :
    physicalMarked a b i=X^(removed a b i)*physicalPhi a b i := by
  have h := physical_marking_parameters a b i ha hB hsupport
  exact marked_forced_factor (originalF a) (derivativeShift a b i) (oddCount a b i-1)
    (removed a b i) (gamma a b i) h.1 h.2.1 h.2.2.1

 theorem physical_phi_derivative_identity (a b i : Nat) (ha : 0 < a) (hB : 1 ≤ oddCount a b i)
    (hsupport : i+1 ≤ (a+b)/2) :
    X^(gamma a b i)*physicalPhi a b i=
      Polynomial.C (((oddCount a b i-1).factorial : ℝ)⁻¹)*
        ((Polynomial.derivative^[oddCount a b i-1]) (X^(derivativeShift a b i)*originalF a)) := by
  have h := physical_marking_parameters a b i ha hB hsupport
  exact phi_derivative_identity (originalF a) (derivativeShift a b i) (oddCount a b i-1)
    (removed a b i) (gamma a b i) h.1 h.2.1 h.2.2.1

 theorem physical_companion_identity (a b i : Nat) (ha : 0 < a) (hB : 1 ≤ oddCount a b i)
    (hsupport : i+1 ≤ (a+b)/2) :
    physicalCompanion a b i=Polynomial.C ((oddCount a b i : ℝ)⁻¹)*
      (X*(physicalPhi a b i).derivative+Polynomial.C (gamma a b i : ℝ)*physicalPhi a b i) := by
  have h := physical_marking_parameters a b i ha hB hsupport
  have hB := (derivative_parameter_identity_positive a b i hB).1
  simpa only [physicalCompanion, physicalPhi, Nat.sub_add_cancel hB] using
    companion_normalized_identity (originalF a) (derivativeShift a b i) (oddCount a b i-1)
      (removed a b i) (gamma a b i) h.1 h.2.1

theorem physicalPhi_coeff (a b i j : Nat) (ha : 0 < a) (hB : 1 ≤ oddCount a b i)
    (hsupport : i+1 ≤ (a+b)/2) :
    (physicalPhi a b i).coeff j=
      ((derivativeShift a b i+removed a b i+j).choose (oddCount a b i-1) : ℝ)*
        (originalF a).coeff (removed a b i+j) := by
  have h := physical_marking_parameters a b i ha hB hsupport
  exact phi_coeff (originalF a) (derivativeShift a b i) (oddCount a b i-1) (removed a b i) j h.1

theorem physicalCompanion_coeff (a b i j : Nat) (ha : 0 < a) (hB : 1 ≤ oddCount a b i)
    (hsupport : i+1 ≤ (a+b)/2) :
    (physicalCompanion a b i).coeff j=
      ((derivativeShift a b i+removed a b i+j).choose (oddCount a b i) : ℝ)*
        (originalF a).coeff (removed a b i+j) := by
  have h := physical_marking_parameters a b i ha hB hsupport
  have hB := (derivative_parameter_identity_positive a b i hB).1
  simpa only [physicalCompanion, companion, Nat.sub_add_cancel hB] using
    phi_coeff (originalF a) (derivativeShift a b i) (oddCount a b i-1+1) (removed a b i) j h.1

theorem physicalPhi_coeff_pos (a b i j : Nat) (ha : 0 < a) (hB : 1 ≤ oddCount a b i)
    (hsupport : i+1 ≤ (a+b)/2) (hj : j ≤ markerDegree a b i) :
    0 < (physicalPhi a b i).coeff j := by
  have h := physical_marking_parameters a b i ha hB hsupport
  apply phi_coeff_pos (originalF a) (fun k hk => originalF_coeff_pos a k ha hk)
    (derivativeShift a b i) (oddCount a b i-1) (removed a b i) (gamma a b i) h.1 h.2.1 j
  rwa [h.2.2.2]

theorem physicalPhi_eval_zero_pos (a b i : Nat) (ha : 0 < a) (hB : 1 ≤ oddCount a b i)
    (hsupport : i+1 ≤ (a+b)/2) : 0 < (physicalPhi a b i).eval 0 := by
  rw [← Polynomial.coeff_zero_eq_eval_zero]
  exact physicalPhi_coeff_zero_pos a b i ha hB hsupport

theorem physicalPhi_leadingCoeff_pos (a b i : Nat) (ha : 0 < a) (hB : 1 ≤ oddCount a b i)
    (hsupport : i+1 ≤ (a+b)/2) : 0 < (physicalPhi a b i).leadingCoeff := by
  rw [Polynomial.leadingCoeff, physicalPhi_natDegree a b i ha hB hsupport]
  exact physicalPhi_coeff_pos a b i _ ha hB hsupport (le_refl _)

end Schett.PositiveMarkedSide
