import Schett.ForestBinetContraction
import Schett.PositiveMarkedSide

/-! Physical scalar parameters of the actual forest contraction. -/
namespace Schett.PositiveForestParameters

open Schett.PhysicalParameters Schett.MarkedSidePolynomial Schett.PositiveMarkedSide
open Schett.ThreeTypeGood

theorem forest_size_split (a b i : ℕ) : b=gamma a b i+extractIndex a b i := by
  simp only [gamma,deltaIndex,halfTail,epsilon,alpha,extractIndex]
  omega

theorem row_parameter_balance (a b i : ℕ) :
    oddCount a b i+kappa a b i=extractIndex a b i+2*removed a b i+1 := by
  simp only [oddCount,kappa,gamma,deltaIndex,halfTail,epsilon,alpha,extractIndex,removed]
  omega

/-- Every retained source order fixes the actual first forest internal count. -/
theorem root_flow (a b i ell : ℕ) :
    (2*(removed a b i+ell)+1-alpha a)+b=
      oddCount a b i+2*(gamma a b i+ell) := by
  have hs := forest_size_split a b i
  have hp := row_parameter_balance a b i
  have hα : alpha a≤1 := by unfold alpha; omega
  unfold kappa at hp
  omega

/-- Before the forced source order, the first-row flow has no natural solution. -/
theorem no_root_flow_before_forced (a b i j t : ℕ) (hj : j<removed a b i) :
    (2*j+1-alpha a)+b≠oddCount a b i+2*t := by
  have hs := forest_size_split a b i
  have hp := row_parameter_balance a b i
  have hz := removed_mul_gamma a b i
  have hα : alpha a≤1 := by unfold alpha; omega
  have hγ : gamma a b i=0 := by
    rcases mul_eq_zero.mp hz with h | h
    · omega
    · exact h
  unfold kappa at hp
  omega

/-- Both first-row Good bins are literally the actual marked source coefficients. -/
theorem marked_row_source (a b i ell : ℕ) (ha : 0<a) (hB : 1≤oddCount a b i)
    (hsupport : i+1≤(a+b)/2) :
    (markedChoose (gamma a b i+ell+oddCount a b i) (oddCount a b i) : ℝ)*
      (originalF a).coeff (removed a b i+ell)=(physicalPhi a b i).coeff ell := by
  have hp := (derivative_parameter_identity_positive a b i hB).2
  rw [physicalPhi_coeff a b i ell ha hB hsupport]
  unfold markedChoose
  rw [if_pos ⟨by omega,by omega⟩]
  have he : gamma a b i+ell+oddCount a b i-1=
      derivativeShift a b i+removed a b i+ell := by omega
  rw [he]
  simp

theorem companion_row_source (a b i ell : ℕ) (ha : 0<a) (hB : 1≤oddCount a b i)
    (hsupport : i+1≤(a+b)/2) :
    (((gamma a b i+ell+oddCount a b i-1).choose (oddCount a b i) : ℕ) : ℝ)*
      (originalF a).coeff (removed a b i+ell)=(physicalCompanion a b i).coeff ell := by
  have hp := (derivative_parameter_identity_positive a b i hB).2
  rw [physicalCompanion_coeff a b i ell ha hB hsupport]
  have he : gamma a b i+ell+oddCount a b i-1=
      derivativeShift a b i+removed a b i+ell := by omega
  rw [he]

end Schett.PositiveForestParameters
