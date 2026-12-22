import RealRooted.Favard
import Mathlib.RingTheory.Polynomial.Chebyshev
import Mathlib.Tactic.LinearCombination

/-! The actual shifted Chebyshev side polynomials have strictly negative
real roots. The degree-zero normalization of the even family is retained. -/

namespace Schett.SidePolynomials

open Polynomial RealRooted

noncomputable def evenSide (n : ℕ) : ℝ[X] :=
  (Chebyshev.C ℝ (n:ℤ)).comp (X+2)

noncomputable def oddSide (n : ℕ) : ℝ[X] :=
  (Chebyshev.S ℝ (n:ℤ)+Chebyshev.S ℝ ((n:ℤ)-1)).comp (X+2)

@[simp] theorem evenSide_zero : evenSide 0=2 := by simp [evenSide]
@[simp] theorem evenSide_one : evenSide 1=X+2 := by simp [evenSide]
@[simp] theorem oddSide_zero : oddSide 0=1 := by simp [oddSide,Chebyshev.S_neg_one]
@[simp] theorem oddSide_one : oddSide 1=X+3 := by norm_num [oddSide]; ring

theorem evenSide_add_two (n : ℕ) :
    evenSide (n+2)=(X+2)*evenSide (n+1)-evenSide n := by
  simp only [evenSide,Nat.cast_add,Nat.cast_ofNat,Nat.cast_one,Chebyshev.C_add_two,
    Polynomial.sub_comp,Polynomial.mul_comp,Polynomial.X_comp]

theorem oddSide_add_two (n : ℕ) :
    oddSide (n+2)=(X+2)*oddSide (n+1)-oddSide n := by
  have hraw : Chebyshev.S ℝ ((n:ℤ)+2)+Chebyshev.S ℝ ((n:ℤ)+1)=
      X*(Chebyshev.S ℝ ((n:ℤ)+1)+Chebyshev.S ℝ (n:ℤ))-
        (Chebyshev.S ℝ (n:ℤ)+Chebyshev.S ℝ ((n:ℤ)-1)) := by
    linear_combination Chebyshev.S_add_two ℝ (n:ℤ)+Chebyshev.S_add_one ℝ (n:ℤ)
  have h := congrArg (fun P : ℝ[X] => P.comp (X+2)) hraw
  simpa [oddSide,Polynomial.add_comp,Polynomial.sub_comp,Polynomial.mul_comp,
    show (n:ℤ)+2-1=(n:ℤ)+1 by ring] using h

noncomputable def evenFavard (n : ℕ) : ℝ[X] := if n=0 then 1 else evenSide n

theorem even_favard : SatisfiesFavardRecurrence evenFavard (fun _=>-2)
    (fun n=>if n=1 then 2 else 1) := by
  refine ⟨by simp [evenFavard],?_,?_⟩
  · simp [evenFavard,Polynomial.C_ofNat]
  · intro n
    cases n with
    | zero => simp [evenFavard,evenSide_add_two,Polynomial.C_ofNat]
    | succ n => simp [evenFavard,evenSide_add_two,Polynomial.C_ofNat]

theorem odd_favard : SatisfiesFavardRecurrence oddSide
    (fun n=>if n=0 then -3 else -2) (fun _=>1) := by
  refine ⟨oddSide_zero,?_,?_⟩
  · simp [Polynomial.C_ofNat]
  · intro n
    simpa [Polynomial.C_ofNat] using oddSide_add_two n

theorem evenSide_splits (n : ℕ) : (evenSide n).Splits := by
  cases n with
  | zero => rw [evenSide_zero,←Polynomial.C_ofNat]; exact Polynomial.Splits.C _
  | succ n =>
    have h := (isRealRooted_of_favard even_favard (fun k=>by split_ifs <;> norm_num) (n+1)).2
    simpa [evenFavard] using h

theorem oddSide_splits (n : ℕ) : (oddSide n).Splits :=
  (isRealRooted_of_favard odd_favard (fun _=>by norm_num) n).2

theorem evenSide_monic (n : ℕ) (hn : 1≤n) : (evenSide n).Monic := by
  simpa [evenFavard,show n≠0 by omega] using even_favard.monic n

theorem oddSide_monic (n : ℕ) : (oddSide n).Monic := odd_favard.monic n

theorem evenSide_natDegree (n : ℕ) : (evenSide n).natDegree=n := by
  cases n with
  | zero => simp
  | succ n => simpa [evenFavard] using even_favard.natDegree_eq (n+1)

theorem oddSide_natDegree (n : ℕ) : (oddSide n).natDegree=n := odd_favard.natDegree_eq n

theorem evenSide_eval_ge_two (x : ℝ) (hx : 0≤x) (n : ℕ) :
    2≤(evenSide n).eval x ∧ (evenSide n).eval x≤(evenSide (n+1)).eval x := by
  induction n with
  | zero => simpa using hx
  | succ n ih =>
    have hstep := congrArg (fun P : ℝ[X]=>P.eval x) (evenSide_add_two n)
    simp only [Polynomial.eval_sub,Polynomial.eval_mul,Polynomial.eval_add,
      Polynomial.eval_X,Polynomial.eval_ofNat] at hstep
    have hp := mul_nonneg hx (show 0≤(evenSide (n+1)).eval x by linarith [ih.1,ih.2])
    constructor
    · exact ih.1.trans ih.2
    · nlinarith only [hstep,ih.2,hp]

theorem oddSide_eval_ge_one (x : ℝ) (hx : 0≤x) (n : ℕ) :
    1≤(oddSide n).eval x ∧ (oddSide n).eval x≤(oddSide (n+1)).eval x := by
  induction n with
  | zero => simp; linarith
  | succ n ih =>
    have hstep := congrArg (fun P : ℝ[X]=>P.eval x) (oddSide_add_two n)
    simp only [Polynomial.eval_sub,Polynomial.eval_mul,Polynomial.eval_add,
      Polynomial.eval_X,Polynomial.eval_ofNat] at hstep
    have hp := mul_nonneg hx (show 0≤(oddSide (n+1)).eval x by linarith [ih.1,ih.2])
    constructor
    · exact ih.1.trans ih.2
    · nlinarith only [hstep,ih.2,hp]

theorem evenSide_roots_neg (n : ℕ) (x : ℝ) (hx : (evenSide n).IsRoot x) : x<0 := by
  by_contra hn
  have h := (evenSide_eval_ge_two x (le_of_not_gt hn) n).1
  rw [Polynomial.IsRoot.def] at hx
  linarith

theorem oddSide_roots_neg (n : ℕ) (x : ℝ) (hx : (oddSide n).IsRoot x) : x<0 := by
  by_contra hn
  have h := (oddSide_eval_ge_one x (le_of_not_gt hn) n).1
  rw [Polynomial.IsRoot.def] at hx
  linarith

end Schett.SidePolynomials
