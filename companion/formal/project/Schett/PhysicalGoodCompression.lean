import Schett.ThreeTypeGoodBinomial

/-! Exact denominator-cleared core identities. No zero-denominator extension
is used to replace the original guarded Good coefficient. -/
namespace Schett.PhysicalGoodCompression

open Schett.ThreeTypeGood

theorem core_determinant_numerator {S : Type*} [CommRing S] (s0 s1 s2 : S) :
    (1+s1+s2)*(s0+s2)*(s0+s1)-s0*s1*(s0+s1)-s0*s2*(s0+s2)-
      s1*s2*(1+s1+s2)-2*s0*s1*s2=(s0+s1+s2)*s0 := by ring

theorem core_count_clear (s0 s1 s2 : ℕ) :
    (((1+s1+s2:ℕ):ℤ)*(s0+s2)*(s0+s1))*count 1 0 0 s0 s1 s2=
      ((s0+s1+s2:ℕ):ℤ)*s0*
        (((1+s1+s2).choose s0:ℤ)*((s0+s2).choose s1:ℤ)*((s0+s1).choose s2:ℤ)) := by
  have h := raw_clear (1+s1+s2) (s0+s2) (s0+s1) s0 s1 s2
  push_cast at h ⊢
  rw [core_determinant_numerator] at h
  simpa only [count,Nat.zero_add,Nat.cast_add] using h

theorem core_count_zero_first (s1 s2 : ℕ) (hn : 0<s1+s2) :
    count 1 0 0 0 s1 s2=0 := by
  rw [count_leaf_first 1 0 0 0 s1 s2 (by omega)]
  simp only [Nat.sub_self,Nat.lt_irrefl,ite_false,add_zero]
  rw [count_empty,if_neg (by omega)]

theorem core_denominator_pos (s0 s1 s2 : ℕ) (hs0 : 0<s0) :
    0<(((1+s1+s2:ℕ):ℤ)*(s0+s2)*(s0+s1)) := by
  have h0 : 0<(s0:ℤ) := by exact_mod_cast hs0
  positivity

/-- Rational version is used only where its denominator is proved positive. -/
theorem core_count_fraction (s0 s1 s2 : ℕ) (hs0 : 0<s0) :
    (count 1 0 0 s0 s1 s2:ℚ)=
      ((s0+s1+s2:ℕ):ℚ)*s0*
        (((1+s1+s2).choose s0:ℚ)*((s0+s2).choose s1:ℚ)*((s0+s1).choose s2:ℚ))/
      (((1+s1+s2:ℕ):ℚ)*(s0+s2)*(s0+s1)) := by
  have hd : (((1+s1+s2:ℕ):ℚ)*(s0+s2)*(s0+s1))≠0 := by
    have hp := core_denominator_pos s0 s1 s2 hs0
    exact ne_of_gt (by exact_mod_cast hp)
  apply (eq_div_iff hd).mpr
  have hc := core_count_clear s0 s1 s2
  have hcQ := congrArg (fun x:ℤ=>(x:ℚ)) hc
  push_cast at hcQ ⊢
  linear_combination hcQ

end Schett.PhysicalGoodCompression
