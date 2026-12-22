import Schett.CoreCoefficientFactorization
import Schett.CorrelatedPhysicalSource

/-! The core coefficient product in the literal a-indexed original sources. -/
namespace Schett.OriginalCoreFactorization

open Schett.ThreeTypeGood Schett.CoreCoefficientFactorization
open Schett.PhysicalParameters Schett.MarkedSidePolynomial Schett.CorrelatedPhysicalSource

 theorem original_core (a j k l : ℕ) (ha : 0<a) (hsum : j+k+l=halfA a) :
    (a:ℝ)*(count 1 0 0 (halfA a+alpha a-j) (halfA a-k) (halfA a-l):ℝ)=
      (originalF a).coeff j*(originalSide a).coeff k*(originalSide a).coeff l := by
  have halpha : alpha a<2 := Nat.mod_lt _ (by omega)
  have haeq : 2*halfA a+alpha a=a := by unfold halfA alpha; omega
  by_cases hα : alpha a=0
  · have hA : 0<halfA a := by omega
    have h := even_core (halfA a) j k l hA hsum
    have he : (a:ℝ)=2*(halfA a:ℝ) := by exact_mod_cast (show a=2*halfA a by omega)
    simpa [originalF,originalSide,hα,he] using h
  · have hα1 : alpha a=1 := by omega
    have h := odd_core (halfA a) j k l hsum
    have he : (a:ℝ)=2*(halfA a:ℝ)+1 := by exact_mod_cast (show a=2*halfA a+1 by omega)
    simpa [originalF,originalSide,hα,hα1,he] using h

 theorem original_core_indices (a s0 s1 s2 : ℕ) (ha : 0<a)
    (hsum : s0+s1+s2=a) (h0 : s0≤halfA a+alpha a)
    (h1 : s1≤halfA a) (h2 : s2≤halfA a) :
    (a:ℝ)*(count 1 0 0 s0 s1 s2:ℝ)=
      (originalF a).coeff (halfA a+alpha a-s0)*
      (originalSide a).coeff (halfA a-s1)*(originalSide a).coeff (halfA a-s2) := by
  have haeq : 2*halfA a+alpha a=a := by unfold halfA alpha; omega
  have hj : (halfA a+alpha a-s0)+(halfA a-s1)+(halfA a-s2)=halfA a := by omega
  have h := original_core a (halfA a+alpha a-s0) (halfA a-s1) (halfA a-s2) ha hj
  simpa only [Nat.sub_sub_self h0,Nat.sub_sub_self h1,Nat.sub_sub_self h2] using h

 theorem original_core_zero_outside (a s0 s1 s2 : ℕ) (hsum : s0+s1+s2=a)
    (hout : halfA a+alpha a<s0 ∨ halfA a<s1 ∨ halfA a<s2) :
    count 1 0 0 s0 s1 s2=0 := by
  have halpha : alpha a<2 := Nat.mod_lt _ (by omega)
  have haeq : 2*halfA a+alpha a=a := by unfold halfA alpha; omega
  unfold count
  rcases hout with h | h | h
  · exact raw_zero_of_first_lt (by omega)
  · exact raw_zero_of_second_lt (by omega)
  · exact raw_zero_of_third_lt (by omega)

end Schett.OriginalCoreFactorization
