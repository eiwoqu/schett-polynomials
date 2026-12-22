import Schett.PhysicalGoodCompression
import Schett.SideCoefficientFormula

/-! Original core Good coefficient equals the product of the three actual
Chebyshev-side coefficients, with the original factor a retained. -/
namespace Schett.CoreCoefficientFactorization

open Schett.ThreeTypeGood Schett.PhysicalGoodCompression
open Schett.SidePolynomials Schett.MarkedSidePolynomial Schett.SideCoefficientFormula

 theorem product_from_clear {S : Type*} [Field S]
    (N0 N1 N2 a s B0 B1 B2 C f g h : S) (hN : N0*N1*N2≠0)
    (hC : (N0*N1*N2)*C=a*s*(B0*B1*B2))
    (hf : N0*f=s*B0) (hg : N1*g=a*B1) (hh : N2*h=a*B2) :
    a*C=f*g*h := by
  apply mul_left_cancel₀ hN
  calc
    (N0*N1*N2)*(a*C)=a*((N0*N1*N2)*C) := by ring
    _=a*(a*s*(B0*B1*B2)) := by rw [hC]
    _=(N0*f)*(N1*g)*(N2*h) := by rw [hf,hg,hh]; ring
    _=(N0*N1*N2)*(f*g*h) := by ring

 theorem even_core (A j k l : ℕ) (hA : 0<A) (hsum : j+k+l=A) :
    (2*A:ℝ)*(count 1 0 0 (A-j) (A-k) (A-l):ℝ)=
      (evenF A).coeff j*(evenSide A).coeff k*(evenSide A).coeff l := by
  have hj : j≤A := by omega
  have hk : k≤A := by omega
  have hl : l≤A := by omega
  have hN0 : 1+(A-k)+(A-l)=A+j+1 := by omega
  have hN1 : (A-j)+(A-l)=A+k := by omega
  have hN2 : (A-j)+(A-k)=A+l := by omega
  have hsum' : (A-j)+(A-k)+(A-l)=2*A := by omega
  have hb0 : (A+j+1).choose (A-j)=(A+j+1).choose (2*j+1) :=
    Nat.choose_symm_of_eq_add (by omega)
  have hb1 : (A+k).choose (A-k)=(A+k).choose (2*k) :=
    Nat.choose_symm_of_eq_add (by omega)
  have hb2 : (A+l).choose (A-l)=(A+l).choose (2*l) :=
    Nat.choose_symm_of_eq_add (by omega)
  have hC : ((A+j+1:ℝ)*(A+k)*(A+l))*(count 1 0 0 (A-j) (A-k) (A-l):ℝ)=
      (2*A:ℝ)*((A:ℝ)-j)*
        (((A+j+1).choose (2*j+1):ℝ)*((A+k).choose (2*k):ℝ)*((A+l).choose (2*l):ℝ)) := by
    have hc := core_count_clear (A-j) (A-k) (A-l)
    simp only [← Nat.cast_add] at hc
    rw [hsum',hN0,hN1,hN2,hb0,hb1,hb2] at hc
    have hcR := congrArg (fun z:ℤ=>(z:ℝ)) hc
    push_cast [Nat.cast_sub hj,Nat.cast_sub hk,Nat.cast_sub hl] at hcR
    linear_combination hcR
  have hf : (A+j+1:ℝ)*(evenF A).coeff j=
      ((A:ℝ)-j)*((A+j+1).choose (2*j+1):ℝ) := by
    rw [evenF_coeff_choose_pos A j hA]
    have ht := choose_weighted_same (A+j) (2*j+1)
    push_cast at ht
    linear_combination ht
  have hN : (A+j+1:ℝ)*(A+k)*(A+l)≠0 := by
    have hAR : 0<(A:ℝ) := by exact_mod_cast hA
    positivity
  exact product_from_clear _ _ _ _ _ _ _ _ _ _ _ _ hN hC hf
    (evenSide_coeff_clear_pos A k hA) (evenSide_coeff_clear_pos A l hA)

 theorem odd_core (A j k l : ℕ) (hsum : j+k+l=A) :
    (2*A+1:ℝ)*(count 1 0 0 (A+1-j) (A-k) (A-l):ℝ)=
      (oddF A).coeff j*(oddSide A).coeff k*(oddSide A).coeff l := by
  have hj : j≤A+1 := by omega
  have hk : k≤A := by omega
  have hl : l≤A := by omega
  have hN0 : 1+(A-k)+(A-l)=A+j+1 := by omega
  have hN1 : (A+1-j)+(A-l)=A+k+1 := by omega
  have hN2 : (A+1-j)+(A-k)=A+l+1 := by omega
  have hsum' : (A+1-j)+(A-k)+(A-l)=2*A+1 := by omega
  have hb0 : (A+j+1).choose (A+1-j)=(A+j+1).choose (2*j) :=
    Nat.choose_symm_of_eq_add (by omega)
  have hb1 : (A+k+1).choose (A-k)=(A+k+1).choose (2*k+1) :=
    Nat.choose_symm_of_eq_add (by omega)
  have hb2 : (A+l+1).choose (A-l)=(A+l+1).choose (2*l+1) :=
    Nat.choose_symm_of_eq_add (by omega)
  have hC : ((A+j+1:ℝ)*(A+k+1)*(A+l+1))*(count 1 0 0 (A+1-j) (A-k) (A-l):ℝ)=
      (2*A+1:ℝ)*((A:ℝ)+1-j)*
        (((A+j+1).choose (2*j):ℝ)*((A+k+1).choose (2*k+1):ℝ)*((A+l+1).choose (2*l+1):ℝ)) := by
    have hc := core_count_clear (A+1-j) (A-k) (A-l)
    simp only [← Nat.cast_add] at hc
    rw [hsum',hN0,hN1,hN2,hb0,hb1,hb2] at hc
    have hcR := congrArg (fun z:ℤ=>(z:ℝ)) hc
    push_cast [Nat.cast_sub hj,Nat.cast_sub hk,Nat.cast_sub hl] at hcR
    linear_combination hcR
  have hf : (A+j+1:ℝ)*(oddF A).coeff j=
      ((A:ℝ)+1-j)*((A+j+1).choose (2*j):ℝ) := by
    rw [oddF_coeff_choose]
    have ht := choose_weighted_same (A+j) (2*j)
    push_cast at ht
    linear_combination ht
  have hN : (A+j+1:ℝ)*(A+k+1)*(A+l+1)≠0 := by positivity
  exact product_from_clear _ _ _ _ _ _ _ _ _ _ _ _ hN hC hf
    (oddSide_coeff_upper A k) (oddSide_coeff_upper A l)

end Schett.CoreCoefficientFactorization
