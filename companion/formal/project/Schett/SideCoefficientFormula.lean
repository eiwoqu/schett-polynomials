import Schett.MarkedSidePolynomial
import Mathlib.Data.Nat.Choose.Basic

/-! Literal binomial coefficients of the original shifted Chebyshev sources. -/
namespace Schett.SideCoefficientFormula

open Polynomial Schett.SidePolynomials Schett.MarkedSidePolynomial

noncomputable def second (A : ℕ) : ℝ[X] :=
  (Chebyshev.S ℝ (A:ℤ)).comp (X+2)

@[simp] theorem second_zero : second 0=1 := by simp [second]
@[simp] theorem second_one : second 1=X+2 := by simp [second]

theorem second_step (A : ℕ) : second (A+2)=(X+2)*second (A+1)-second A := by
  simp only [second,Nat.cast_add,Nat.cast_ofNat,Nat.cast_one,Chebyshev.S_add_two,
    Polynomial.sub_comp,Polynomial.mul_comp,Polynomial.X_comp]

theorem choose_second_difference (N r : ℕ) :
    (N+2).choose (r+2)+N.choose (r+2)=N.choose r+2*(N+1).choose (r+2) := by
  simp only [show N+2=(N+1)+1 by omega,show r+2=(r+1)+1 by omega,
    Nat.choose_succ_succ,Nat.succ_eq_add_one]
  omega

theorem second_coeff (A j : ℕ) : (second A).coeff j=((A+j+1).choose (2*j+1):ℝ) := by
  induction A using Nat.twoStepInduction generalizing j with
  | zero =>
    by_cases hj : j=0
    · subst j; simp
    · rw [second_zero,Polynomial.coeff_one,if_neg hj]
      rw [Nat.choose_eq_zero_of_lt (by omega)]
      simp
  | one =>
    cases j with
    | zero => norm_num
    | succ j =>
      cases j with
      | zero => norm_num
      | succ j =>
        rw [second_one]
        simp [Polynomial.coeff_add,Polynomial.coeff_X,
          Nat.choose_eq_zero_of_lt (show 1+(j+2)+1<2*(j+2)+1 by omega)]
  | more A hA hA1 =>
    rw [second_step]
    rw [add_mul,Polynomial.coeff_sub,Polynomial.coeff_add]
    have ht : ((2:ℝ[X])*second (A+1)).coeff j=2*(second (A+1)).coeff j := by
      rw [← Polynomial.C_ofNat,Polynomial.coeff_C_mul]
    rw [ht,hA1,hA]
    cases j with
    | zero => simp; ring
    | succ j =>
      rw [Polynomial.coeff_X_mul,hA1]
      have hc := choose_second_difference (A+j+2) (2*j+1)
      have hcR : (((A+j+2+2).choose (2*j+1+2):ℝ)+
          ((A+j+2).choose (2*j+1+2):ℝ))=
          ((A+j+2).choose (2*j+1):ℝ)+2*((A+j+2+1).choose (2*j+1+2):ℝ) := by
        exact_mod_cast hc
      simp only [Nat.succ_eq_add_one,Nat.add_assoc,Nat.add_left_comm,Nat.add_comm,
        Nat.mul_add,Nat.mul_one] at hcR ⊢
      norm_num at hcR ⊢
      linarith only [hcR]

theorem oddSide_second (A : ℕ) :
    oddSide (A+1)=second (A+1)+second A := by
  simp [oddSide,second,Polynomial.add_comp]

theorem oddSide_coeff (A j : ℕ) : (oddSide A).coeff j=
    ((A+j+1).choose (2*j+1):ℝ)+((A+j).choose (2*j+1):ℝ) := by
  cases A with
  | zero =>
    rw [oddSide_zero]
    by_cases hj : j=0
    · subst j; simp
    · simp [Polynomial.coeff_one,hj,Nat.choose_eq_zero_of_lt (show j+1<2*j+1 by omega),
        Nat.choose_eq_zero_of_lt (show j<2*j+1 by omega)]
  | succ A =>
    rw [oddSide_second,Polynomial.coeff_add,second_coeff,second_coeff]
    simp only [Nat.add_assoc,Nat.add_left_comm,Nat.add_comm]

theorem choose_weighted_step (N r : ℕ) :
    (r+1:ℝ)*((N+1).choose (r+1):ℝ)=(N+1:ℝ)*(N.choose r:ℝ) := by
  exact_mod_cast (by simpa only [Nat.mul_comm] using (Nat.add_one_mul_choose_eq N r).symm :
    (r+1)*(N+1).choose (r+1)=(N+1)*N.choose r)

theorem oddSide_coeff_clear (A j : ℕ) :
    (2*(j:ℝ)+1)*(oddSide A).coeff j=
      (2*(A:ℝ)+1)*((A+j).choose (2*j):ℝ) := by
  rw [oddSide_coeff]
  have h1 := choose_weighted_step (A+j) (2*j)
  have h2 := Nat.choose_succ_succ (A+j) (2*j)
  have h2R : (((A+j+1).choose (2*j+1):ℝ))=
      ((A+j).choose (2*j):ℝ)+((A+j).choose (2*j+1):ℝ) := by exact_mod_cast h2
  push_cast at h1
  linear_combination 2*h1-(2*(j:ℝ)+1)*h2R

theorem oddF_coeff_choose (A j : ℕ) :
    (oddF A).coeff j=((A+j).choose (2*j):ℝ) := by
  rw [Schett.MarkedSidePolynomial.oddF_coeff]
  have h := oddSide_coeff_clear A j
  have hn : 2*(A:ℝ)+1≠0 := ne_of_gt (by positivity)
  field_simp
  linear_combination h

theorem evenSide_second (A : ℕ) : evenSide (A+2)=second (A+2)-second A := by
  have hc := Chebyshev.C_eq_S_sub_X_mul_S ℝ ((A:ℤ)+2)
  have hs := Chebyshev.S_add_two ℝ (A:ℤ)
  have he : Chebyshev.C ℝ ((A:ℤ)+2)=Chebyshev.S ℝ ((A:ℤ)+2)-Chebyshev.S ℝ (A:ℤ) := by
    rw [show (A:ℤ)+2-1=(A:ℤ)+1 by ring] at hc
    linear_combination hc+hs
  have hh := congrArg (fun p:ℝ[X]=>p.comp (X+2)) he
  simpa only [evenSide,second,Nat.cast_add,Nat.cast_ofNat,Polynomial.sub_comp] using hh

theorem evenSide_coeff_succ (A j : ℕ) : (evenSide (A+1)).coeff j=
    ((A+j+1).choose (2*j):ℝ)+((A+j).choose (2*j):ℝ) := by
  cases A with
  | zero =>
    cases j with
    | zero => norm_num
    | succ j =>
      cases j with
      | zero => norm_num
      | succ j =>
        simp [Polynomial.coeff_add,Polynomial.coeff_X,
          Nat.choose_eq_zero_of_lt (show j+2+1<2*(j+2) by omega),
          Nat.choose_eq_zero_of_lt (show j+2<2*(j+2) by omega)]
  | succ A =>
    rw [show A+1+1=A+2 by omega,evenSide_second,Polynomial.coeff_sub,second_coeff,second_coeff]
    have h1 := Nat.choose_succ_succ (A+j+2) (2*j)
    have h2 := Nat.choose_succ_succ (A+j+1) (2*j)
    have h1R : ((A+j+3).choose (2*j+1):ℝ)=
        ((A+j+2).choose (2*j):ℝ)+((A+j+2).choose (2*j+1):ℝ) := by exact_mod_cast h1
    have h2R : ((A+j+2).choose (2*j+1):ℝ)=
        ((A+j+1).choose (2*j):ℝ)+((A+j+1).choose (2*j+1):ℝ) := by exact_mod_cast h2
    simp only [Nat.succ_eq_add_one,Nat.add_assoc,Nat.add_left_comm,Nat.add_comm] at h1R h2R ⊢
    norm_num at h1R h2R ⊢
    linarith only [h1R,h2R]

theorem choose_weighted_same (N r : ℕ) :
    (N+1:ℝ)*(N.choose r:ℝ)=((N:ℝ)+1-r)*((N+1).choose r:ℝ) := by
  cases r with
  | zero => simp
  | succ r =>
    have h1 := choose_weighted_step N r
    have h2 := Nat.choose_succ_succ N r
    have h2R : ((N+1).choose (r+1):ℝ)=(N.choose r:ℝ)+(N.choose (r+1):ℝ) := by exact_mod_cast h2
    push_cast
    linear_combination h1-(N+1:ℝ)*h2R

theorem evenSide_coeff_clear (A j : ℕ) :
    (A+1+j:ℝ)*(evenSide (A+1)).coeff j=
      (2*(A+1):ℝ)*((A+j+1).choose (2*j):ℝ) := by
  rw [evenSide_coeff_succ]
  have h := choose_weighted_same (A+j) (2*j)
  push_cast at h
  linear_combination h

theorem evenF_coeff_choose (A j : ℕ) :
    (evenF (A+1)).coeff j=((A+j+1).choose (2*j+1):ℝ) := by
  simp only [evenF,Polynomial.coeff_C_mul,Polynomial.coeff_derivative]
  have h0 := evenSide_coeff_clear A (j+1)
  have h1 := choose_weighted_step (A+j+1) (2*j+1)
  have hn : (A+1:ℝ)≠0 := ne_of_gt (by positivity)
  have hN : (A+1+(j+1):ℝ)≠0 := ne_of_gt (by positivity)
  push_cast at h0 h1 ⊢
  have hi : A+(j+1)+1=A+j+1+1 := by omega
  rw [hi] at h0
  have hi2 : 2*(j+1)=2*j+1+1 := by omega
  rw [hi2] at h0
  field_simp
  nlinarith only [h0,h1]

theorem oddSide_coeff_upper (A j : ℕ) :
    (A+j+1:ℝ)*(oddSide A).coeff j=
      (2*(A:ℝ)+1)*((A+j+1).choose (2*j+1):ℝ) := by
  rw [oddSide_coeff]
  have h := choose_weighted_same (A+j) (2*j+1)
  push_cast at h
  linear_combination h

theorem evenSide_coeff_clear_pos (A j : ℕ) (hA : 0<A) :
    (A+j:ℝ)*(evenSide A).coeff j=(2*A:ℝ)*((A+j).choose (2*j):ℝ) := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : A≠0)
  simpa only [Nat.succ_eq_add_one,Nat.cast_add,Nat.cast_one,Nat.add_assoc,
    Nat.add_left_comm,Nat.add_comm] using evenSide_coeff_clear n j

theorem evenF_coeff_choose_pos (A j : ℕ) (hA : 0<A) :
    (evenF A).coeff j=((A+j).choose (2*j+1):ℝ) := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : A≠0)
  simpa only [Nat.succ_eq_add_one,Nat.add_assoc,Nat.add_left_comm,Nat.add_comm]
    using evenF_coeff_choose n j

end Schett.SideCoefficientFormula
