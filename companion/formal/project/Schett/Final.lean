import Schett.PositiveOriginalIdentity
import Schett.ActualZeroOddCountIdentity
import Schett.PolynomialBoundary

/-! Full original two-label Schett theorem. The finite original tree polynomial
is used literally, with positive label multiplicities and every nonzero slice. -/
namespace Schett

/-- Every nonzero original two-label Schett polynomial has only nonpositive
real zeros, for every positive a,b and every natural slice index. -/
theorem twoLabel_nonpositiveRealZeros (a b i : ℕ) (ha : 0 < a) (hb : 0 < b)
    (hq : Q a b i ≠ 0) : HasNonpositiveRealZeros (Q a b i) := by
  by_cases hd : (Q a b i).natDegree ≤ 1
  · exact Q_nonpositive_real_zeros_of_degree_le_one a b i hq hd
  have hs : i+1 ≤ (a+b)/2 := PhysicalParameters.nonconstant_support a b i (by omega)
  by_cases hB : PhysicalParameters.oddCount a b i=0
  · exact ActualZeroOddCountIdentity.zero_odd_nonpositive_real_zeros a b i ha hb hB hs hq
  · exact PositiveOriginalIdentity.positive_nonpositive_real_zeros a b i ha hb (by omega) hs hq

end Schett
