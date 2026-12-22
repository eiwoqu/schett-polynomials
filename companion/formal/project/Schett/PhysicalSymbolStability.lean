import Schett.PhysicalProductRatios
import Schett.PhysicalOperatorSymbol

/-! Stability of the entire physical symbol, from positive-real summands
with the exact common denominator retained. -/
namespace Schett.PhysicalSymbolStability

open Polynomial Finset
open Schett.PhysicalOperatorSymbol Schett.PhysicalProductRatios
open Schett.CoefficientProductTransfer

theorem H0_eq_H {σ : Type*} [Fintype σ] (p : ℕ) (V : ℂ) (t : σ→ℂ) :
    H0 p V t=H p V t := rfl

theorem Hi_eq_H {σ : Type*} [Fintype σ] [DecidableEq σ]
    (p : ℕ) (V : ℂ) (t : σ→ℂ) (i : σ) :
    Hi p V t i=H p V (fun j:{j:σ//j≠i}=>t j) := by
  classical
  unfold Hi H seed Ti
  congr 1
  convert Finset.prod_subtype (univ.erase i) (p:=fun j:σ=>j≠i)
    (F:=inferInstance) (by simp) (fun j=>1+C (t j)*X) using 1
  congr 1
  ext j
  simp

theorem L_successor_minus_one (p k : ℕ) (f : ℂ[X]) :
    L p (((k+1:ℕ):ℤ)-1) f=functional p k f := by
  rw [show (((k+1:ℕ):ℤ)-1)=(k:ℤ) by omega,L_nat]
  rfl

theorem L_successor_minus_two (p k : ℕ) (f : ℂ[X]) :
    L (p+1) (((k+1:ℕ):ℤ)-2) f=previous p k f := by
  cases k with
  | zero => rw [L_neg _ _ (by norm_num),previous_zero]; rfl
  | succ k =>
    rw [show (((k+1+1:ℕ):ℤ)-2)=(k:ℤ) by omega,L_nat,previous_succ]
    rfl

theorem P1_successor {σ : Type*} [Fintype σ] (p k : ℕ) (V : ℂ) (t : σ→ℂ) :
    P1 p (k+1) V t=functional (p+1) k (H p V t) := by
  rw [P1,L_successor_minus_one,H0_eq_H]

theorem P1_ne_zero {σ : Type*} [Fintype σ]
    (p k : ℕ) (hstrong : 2*(Fintype.card σ+1)≤p)
    (V : ℂ) (hV : 0<V.re) (t : σ→ℂ) (ht : ∀i,0<(t i).re) :
    P1 p (k+1) V t≠0 := by
  rw [P1_successor]
  exact H_functional_ne_zero p (p+1) k (by omega) (by omega) V hV t ht

theorem quotient_re_nonneg {σ : Type*} [Fintype σ]
    (p k : ℕ) (hstrong : 2*(Fintype.card σ+1)≤p) (a0 : ℝ) (ha0 : 0≤a0)
    (V : ℂ) (hV : 0<V.re) (t : σ→ℂ) (ht : ∀i,0<(t i).re) :
    0≤(P0 p (k+1) (a0:ℂ) V t/P1 p (k+1) V t).re := by
  classical
  have hfirst := le_of_lt (H_cross_ratio_pos p k hstrong V hV t ht)
  have hsecond := H_previous_ratio_nonneg p k hstrong V hV t ht
  have heach : ∀i:σ,0≤((t i*functional p k (Hi p V t i)+previous p k (Hi p V t i))/
      P1 p (k+1) V t).re := by
    intro i
    rw [P1_expansion p (k+1) V t i,L_successor_minus_one,L_successor_minus_two,Hi_eq_H]
    exact H_omitted_three_ratio_nonneg p k hstrong V hV t ht i
  rw [P0_expansion,L_nat,L_successor_minus_two]
  simp_rw [L_successor_minus_one,L_successor_minus_two]
  change 0≤(((a0:ℂ)*functional p (k+1) (H p V t)+2*previous p k (H p V t)+
    2*∑i:σ,(t i*functional p k (Hi p V t i)+previous p k (Hi p V t i))) /
      P1 p (k+1) V t).re
  have hsum : 0≤∑i:σ,((t i*functional p k (Hi p V t i)+previous p k (Hi p V t i))/
      P1 p (k+1) V t).re := Finset.sum_nonneg (fun i hi=>heach i)
  have he : (((a0:ℂ)*functional p (k+1) (H p V t)+2*previous p k (H p V t)+
      2*∑i:σ,(t i*functional p k (Hi p V t i)+previous p k (Hi p V t i))) /
        P1 p (k+1) V t).re =
      a0*(functional p (k+1) (H p V t)/functional (p+1) k (H p V t)).re+
        2*(previous p k (H p V t)/functional (p+1) k (H p V t)).re+
        2*∑i:σ,((t i*functional p k (Hi p V t i)+previous p k (Hi p V t i))/
          P1 p (k+1) V t).re := by
    simp [add_div,mul_div_assoc,Finset.sum_div,Complex.add_re,Complex.mul_re,P1_successor]
  rw [he]
  positivity

theorem affine_ne_zero (a b y : ℂ) (hb : b≠0) (hr : 0≤(a/b).re) (hy : 0<y.re) :
    a+y*b≠0 := by
  have hq : a/b+y≠0 := by
    intro hz
    have hpos : 0<(a/b+y).re := by simpa only [Complex.add_re] using add_pos_of_nonneg_of_pos hr hy
    simpa [hz] using hpos
  have he : a+y*b=(a/b+y)*b := by field_simp [hb]
  rw [he]
  exact mul_ne_zero hq hb

theorem full_symbol_ne_zero {σ : Type*} [Fintype σ]
    (p c : ℕ) (hc : 1≤c) (hstrong : 2*(Fintype.card σ+1)≤p)
    (a0 : ℝ) (ha0 : 0≤a0) (V : ℂ) (hV : 0<V.re)
    (t : σ→ℂ) (ht : ∀i,0<(t i).re) (y : ℂ) (hy : 0<y.re) :
    P0 p c (a0:ℂ) V t+y*P1 p c V t≠0 := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : c≠0)
  exact affine_ne_zero _ _ y (P1_ne_zero p k hstrong V hV t ht)
    (quotient_re_nonneg p k hstrong a0 ha0 V hV t ht) hy

end Schett.PhysicalSymbolStability
