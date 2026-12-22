import Schett.CoefficientProductTransfer

/-! The actual repeated seed and independently marked factors, with the
precise whole and omitted-factor degree counts. -/
namespace Schett.PhysicalProductRatios

open Polynomial Finset
open Schett.CoefficientProductTransfer Schett.FunctionalPolarization

noncomputable def H {σ : Type*} [Fintype σ] (p : ℕ) (V : ℂ) (t : σ→ℂ) : ℂ[X] :=
  (1+C V*X)^p*∏j,(1+C (t j)*X)

theorem H_eq_product {σ : Type*} [Fintype σ] (p : ℕ) (V : ℂ) (t : σ→ℂ) :
    H p V t=product (Sum.elim (fun _:Fin p=>V) t) := by
  simp [H,product,Fintype.prod_sum_type]

theorem H_factorization {σ : Type*} [Fintype σ] [DecidableEq σ]
    (p : ℕ) (V : ℂ) (t : σ→ℂ) (i : σ) :
    H p V t=H p V (fun j:{j:σ//j≠i}=>t j)*(1+C (t i)*X) := by
  unfold H
  have he := Finset.prod_subtype (univ.erase i)
    (p:=fun j:σ=>j≠i) (F:=inferInstance) (by simp) (fun j=>1+C (t j)*X)
  dsimp only at he ⊢
  rw [← he,mul_assoc,Finset.prod_erase_mul _ _ (mem_univ i)]

theorem omitted_card {σ : Type*} [Fintype σ] [DecidableEq σ] (i : σ) :
    Fintype.card {j:σ//j≠i}=Fintype.card σ-1 := by
  simpa using Fintype.card_subtype_compl (fun j:σ=>j=i)

theorem H_functional_ne_zero {σ : Type*} [Fintype σ]
    (p q n : ℕ) (hp : 0<p) (hbound : p+Fintype.card σ≤2*q)
    (V : ℂ) (hV : 0<V.re) (t : σ→ℂ) (ht : ∀i,0<(t i).re) :
    functional q n (H p V t)≠0 := by
  rw [H_eq_product]
  apply Schett.CoefficientProductTransfer.functional_product_ne_zero
  · simp only [Fintype.card_sum,Fintype.card_fin]
    omega
  · simpa only [Fintype.card_sum,Fintype.card_fin] using hbound
  · intro j
    cases j <;> simp_all

theorem H_cross_ratio_pos {σ : Type*} [Fintype σ]
    (p k : ℕ) (hstrong : 2*(Fintype.card σ+1)≤p)
    (V : ℂ) (hV : 0<V.re) (t : σ→ℂ) (ht : ∀i,0<(t i).re) :
    0<(functional p (k+1) (H p V t)/functional (p+1) k (H p V t)).re := by
  rw [H_eq_product]
  apply cross_product_ratio_re_pos
  · simp only [Fintype.card_sum,Fintype.card_fin]
    omega
  · simp only [Fintype.card_sum,Fintype.card_fin]
    omega
  · intro j
    cases j <;> simp_all

theorem H_previous_ratio_nonneg {σ : Type*} [Fintype σ]
    (p k : ℕ) (hstrong : 2*(Fintype.card σ+1)≤p)
    (V : ℂ) (hV : 0<V.re) (t : σ→ℂ) (ht : ∀i,0<(t i).re) :
    0≤(previous p k (H p V t)/functional (p+1) k (H p V t)).re := by
  cases k with
  | zero => simp
  | succ k =>
    rw [previous_succ,H_eq_product]
    have h : 0<(functional (p+1) (k+1)
        (product (Sum.elim (fun _:Fin p=>V) t))/functional (p+1) k
        (product (Sum.elim (fun _:Fin p=>V) t))).re := by
      apply same_product_ratio_re_pos
      · simp only [Fintype.card_sum,Fintype.card_fin]
        omega
      · simp only [Fintype.card_sum,Fintype.card_fin]
        omega
      · intro j
        cases j <;> simp_all
    simpa only [inv_div] using le_of_lt (re_inv_pos _ h)

theorem H_omitted_three_ratio_nonneg {σ : Type*} [Fintype σ] [DecidableEq σ]
    (p n : ℕ) (hstrong : 2*(Fintype.card σ+1)≤p)
    (V : ℂ) (hV : 0<V.re) (t : σ→ℂ) (ht : ∀i,0<(t i).re) (i : σ) :
    let Hi := H p V (fun j:{j:σ//j≠i}=>t j)
    0≤((t i*functional p n Hi+previous p n Hi)/
      (functional (p+1) n Hi+t i*previous p n Hi)).re := by
  dsimp
  rw [H_eq_product]
  have hm : 0<Fintype.card σ := Fintype.card_pos_iff.mpr ⟨i⟩
  apply threeState_product_ratio_nonneg
  · omega
  · simp only [Fintype.card_sum,Fintype.card_fin,omitted_card]
    omega
  · simp only [Fintype.card_sum,Fintype.card_fin,omitted_card]
    omega
  · simp only [Fintype.card_sum,Fintype.card_fin,omitted_card]
    omega
  · intro j
    cases j <;> simp_all
  · exact ht i

end Schett.PhysicalProductRatios
