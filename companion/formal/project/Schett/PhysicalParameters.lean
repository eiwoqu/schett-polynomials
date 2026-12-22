import Schett.TreePolynomial
import Schett.ParameterCover

/-! Physical parameters are computed from the original tree indices.
All subtraction identities are stated without hiding truncation. -/

namespace Schett.PhysicalParameters

def halfA (a : ℕ) := a/2
def alpha (a : ℕ) := a%2
def epsilon (a b : ℕ) := (a+b)%2
def halfTail (a b : ℕ) := (alpha a+b)/2
def deltaIndex (a b : ℕ) := halfTail a b+epsilon a b-alpha a
def removed (a b i : ℕ) := i-deltaIndex a b
def remaining (a b i : ℕ) := halfA a-removed a b i
def sliceRest (a b i : ℕ) := i-removed a b i
def extractIndex (a b i : ℕ) := min (halfTail a b+i) b
def gamma (a b i : ℕ) := deltaIndex a b-i
def kappa (a b i : ℕ) := gamma a b i+alpha a
def weight (a b i : ℕ) := 2*(remaining a b i+kappa a b i)
def markerDegree (a b i : ℕ) := remaining a b i+alpha a-1
def oddCount (a b i : ℕ) := 2*i+1-epsilon a b
def derivativeShift (a b i : ℕ) := halfTail a b+i-alpha a
def residualDegree (a b i : ℕ) := (a+b)/2-i
def radiusDegree (a b i : ℕ) := residualDegree a b i+epsilon a b

theorem nonconstant_support (a b i : ℕ) (hdeg : 0<(Q a b i).natDegree) :
    i+1≤(a+b)/2 := by
  have := Q_natDegree_le a b i
  omega

theorem original_parameter_identities (a b i : ℕ) (ha : 0<a)
    (hsupport : i+1≤(a+b)/2) :
    a=2*halfA a+alpha a ∧ alpha a≤1 ∧ epsilon a b≤1 ∧
    (a+b)/2=halfA a+halfTail a b ∧
    deltaIndex a b+alpha a=halfTail a b+epsilon a b ∧
    removed a b i≤halfA a ∧
    remaining a b i+removed a b i=halfA a ∧
    sliceRest a b i+removed a b i=i ∧
    1≤remaining a b i+alpha a ∧
    alpha a≤kappa a b i ∧
    kappa a b i+2*sliceRest a b i=extractIndex a b i+epsilon a b ∧
    oddCount a b i+kappa a b i=extractIndex a b i+2*removed a b i+1 ∧
    radiusDegree a b i=remaining a b i+kappa a b i ∧
    1≤radiusDegree a b i ∧
    markerDegree a b i+1=remaining a b i+alpha a ∧
    2*(markerDegree a b i+1)≤weight a b i := by
  simp only [halfA, alpha, epsilon, halfTail, deltaIndex, removed, remaining, sliceRest,
    gamma, kappa, extractIndex, oddCount, residualDegree, radiusDegree, markerDegree, weight]
  omega

theorem removed_mul_gamma (a b i : ℕ) : removed a b i*gamma a b i=0 := by
  have h : removed a b i=0 ∨ gamma a b i=0 := by unfold removed gamma; omega
  rcases h with h | h <;> simp [h]

theorem derivative_parameter_identity (a b i : ℕ) (hi : 1≤i) :
    1≤oddCount a b i ∧
      derivativeShift a b i+removed a b i=oddCount a b i-1+gamma a b i := by
  simp only [derivativeShift, halfTail, alpha, epsilon, removed, deltaIndex, oddCount, gamma]
  omega

theorem original_source_cover (a b i n : ℕ) (ha : 0<a)
    (hdeg : 0<(Q a b i).natDegree) :
    let p := weight a b i
    let m := markerDegree a b i
    let D := p+m-1
    2*(m+1)≤p ∧ p+m+1≤2*p ∧
      (ParameterCover.DirectRange D n ∨ ParameterCover.MotherRange p D n ∨
        ParameterCover.BarrierRange p D n) := by
  have hs := (original_parameter_identities a b i ha (nonconstant_support a b i hdeg))
  have hk : 1≤remaining a b i+alpha a := hs.2.2.2.2.2.2.2.2.1
  have hκ : alpha a≤kappa a b i := hs.2.2.2.2.2.2.2.2.2.1
  exact ParameterCover.actual_source_cover (remaining a b i) (kappa a b i) (alpha a) n hk hκ

end Schett.PhysicalParameters
