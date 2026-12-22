import Schett.KernelDegreeContiguity

/-! The adjacent-index, raised-degree identity follows from the literal
binomial and multichoose coefficients, including the zero extraction index. -/

namespace Schett.KernelAdjacentDegree

open Polynomial Schett.KernelCoefficients Schett.KernelEuler
open Schett.KernelIndexRecurrence Schett.KernelDegreeContiguity

theorem multichoose_previous (p j : ℕ) :
    p*Nat.multichoose (p+1) j=(j+1)*Nat.multichoose p (j+1) := by
  rw [multichoose_weight, multichoose_next]

theorem choose_adjacent_relation (D d n j : ℕ) (heq : n+(d+1)=D+2*j) :
    ((n+1:ℕ):ℤ)*((D+1).choose (d+1):ℤ)=
      (((D+1:ℕ):ℤ)+2*(j:ℤ))*(D.choose (d+1):ℤ)+2*(j:ℤ)*(D.choose d:ℤ) := by
  have hpas := congrArg (fun t : ℕ => (t:ℤ)) (Nat.choose_succ_succ' D d)
  have hcomb := congrArg (fun t : ℕ => (t:ℤ)) (Nat.add_one_mul_choose_eq D d)
  push_cast at hpas hcomb ⊢
  have hn : (n:ℤ)=(D:ℤ)+2*(j:ℤ)-(d:ℤ)-1 := by omega
  rw [hn]
  have hpas' := congrArg (fun t : ℤ => ((D:ℤ)+1+2*(j:ℤ))*t) hpas
  nlinarith only [hpas',hcomb]

theorem adjacent_coeff_zero (p D n : ℕ) :
    ((n+1:ℕ):ℤ)*kernelCoeff p (D+1) (n+1) 0 =
      ((2*p:ℕ):ℤ)*kernelCoeff (p+1) D n 0-
        (((2*p:ℕ):ℤ)-((D+1:ℕ):ℤ))*kernelCoeff p D n 0 := by
  by_cases hs : coefficientSupport D n 0
  · let j := seriesIndex D n 0
    have heq : n=D+2*j := by
      have := (support_equation D n 0 hs).2
      simpa [j] using this
    rw [kernelCoeff_of_index p (D+1) (n+1) 0 j (by omega),
      kernelCoeff_of_index (p+1) D n 0 j (by omega),
      kernelCoeff_of_index p D n 0 j (by omega)]
    have hm := congrArg (fun t : ℕ => (t:ℤ)) (multichoose_weight p j)
    simp only [Nat.choose_zero_right, Nat.cast_one, one_mul]
    push_cast at hm ⊢
    have hn : (n:ℤ)=(D:ℤ)+2*(j:ℤ) := by omega
    rw [hn]
    nlinarith only [hm]
  · have hs' : ¬coefficientSupport (D+1) (n+1) 0 := by
      unfold coefficientSupport at *
      omega
    simp [kernelCoeff,hs,hs']

theorem adjacent_coeff_succ (p D n d : ℕ) :
    ((n+1:ℕ):ℤ)*kernelCoeff p (D+1) (n+1) (d+1) =
      ((2*p:ℕ):ℤ)*(kernelCoeff (p+1) D n (d+1)+coeffC p D n d)-
        (((2*p:ℕ):ℤ)-((D+1:ℕ):ℤ))*kernelCoeff p D n (d+1) := by
  by_cases hs : coefficientSupport (D+1) (n+1) (d+1)
  · let j := seriesIndex (D+1) (n+1) (d+1)
    have hd := hs.1
    have heq : n+(d+1)=D+2*j := by
      have := (support_equation (D+1) (n+1) (d+1) hs).2
      dsimp [j]
      omega
    rw [kernelCoeff_of_index p (D+1) (n+1) (d+1) j (by omega),
      kernelCoeff_of_index (p+1) D n (d+1) j heq,
      kernelCoeff_of_index p D n (d+1) j heq]
    have hchoose := choose_adjacent_relation D d n j heq
    cases hj : j with
    | zero =>
      have hC : coeffC p D n d=0 := by
        by_cases hn : n=0
        · simp [coeffC,hn]
        · have hc : ¬coefficientSupport D (n-1) d := by unfold coefficientSupport; omega
          simp [coeffC,hn,kernelCoeff,hc]
      rw [hC]
      rw [hj] at hchoose
      simp only [Nat.multichoose_zero_right,Nat.cast_one,mul_one,mul_zero,add_zero] at hchoose ⊢
      linear_combination hchoose
    | succ k =>
      have hn : n≠0 := by omega
      have hC : coeffC p D n d=(D.choose d:ℤ)*(Nat.multichoose (p+1) k:ℤ) := by
        rw [coeffC,if_neg hn,kernelCoeff_of_index (p+1) D (n-1) d k (by omega)]
      rw [hC]
      rw [hj] at hchoose
      have hmB := congrArg (fun t : ℕ => (t:ℤ)) (multichoose_weight p (k+1))
      have hmC := congrArg (fun t : ℕ => (t:ℤ)) (multichoose_previous p k)
      have hch := congrArg (fun t : ℤ => t*(Nat.multichoose p (k+1):ℤ)) hchoose
      have hB := congrArg (fun t : ℤ => 2*(D.choose (d+1):ℤ)*t) hmB
      have hC' := congrArg (fun t : ℤ => 2*(D.choose d:ℤ)*t) hmC
      push_cast at hch hB hC' ⊢
      nlinarith only [hch,hB,hC']
  · have h0 : ¬coefficientSupport D n (d+1) := by unfold coefficientSupport at *; omega
    have hC : coeffC p D n d=0 := by
      by_cases hn : n=0
      · simp [coeffC,hn]
      · have hc : ¬coefficientSupport D (n-1) d := by unfold coefficientSupport at *; omega
        simp [coeffC,hn,kernelCoeff,hc]
    simp [kernelCoeff,hs,h0,hC]

theorem degree_succ_V {R : Type*} [CommRing R] (p D n : ℕ) :
    C ((n+1:ℕ):R)*A p (D+1) (n+1)=
      C ((2*p:ℕ):R)*(B p D n+X*Ckernel p D n)-
        C (((2*p:ℕ):R)-((D+1:ℕ):R))*A p D n := by
  ext d
  rw [Polynomial.coeff_sub,Polynomial.coeff_C_mul,Polynomial.coeff_C_mul,
    Polynomial.coeff_C_mul,Polynomial.coeff_add,coeff_A,coeff_A,coeff_B]
  cases d with
  | zero =>
    rw [Polynomial.coeff_X_mul_zero,add_zero]
    have h := congrArg (fun t : ℤ => (t:R)) (adjacent_coeff_zero p D n)
    simp only [coeffA, coeffB]
    push_cast at h ⊢
    exact h
  | succ d =>
    rw [Polynomial.coeff_X_mul,coeff_Ckernel]
    have h := congrArg (fun t : ℤ => (t:R)) (adjacent_coeff_succ p D n d)
    simp only [coeffA, coeffB]
    push_cast at h ⊢
    exact h

end Schett.KernelAdjacentDegree
