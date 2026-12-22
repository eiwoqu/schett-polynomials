import Schett.ForestCoreReindex
import Schett.ForestSideTransform

/-! Exact finite activity-coefficient contraction of the two forest sides. -/
namespace Schett.ForestFiniteContraction

open Polynomial Finset Schett.ForestGood Schett.ForestJacobianCompression
open Schett.ForestSideTransform Schett.ThreeTypeGood

noncomputable section
attribute [local instance] Classical.propDecidable
set_option backward.isDefEq.respectTransparency false

/-- Fixing the first internal count leaves exactly one ordinary antidiagonal. -/
def fixedFirstEquiv (d m : ℕ) :
    {t : Counts (d+m) // t.val 0=d} ≃ ↥(Finset.HasAntidiagonal.antidiagonal m) where
  toFun t := ⟨(t.val.val 1,t.val.val 2), by
    apply Finset.HasAntidiagonal.mem_antidiagonal.mpr
    have ht := total_counts t.val
    change t.val.val 0+t.val.val 1+t.val.val 2=d+m at ht
    have hd := t.property
    omega⟩
  invFun q := ⟨⟨![d,q.val.1,q.val.2], (mem_counts_iff _ _).mpr (by
    have hq := Finset.HasAntidiagonal.mem_antidiagonal.mp q.property
    change d+q.val.1+q.val.2=d+m
    omega)⟩,rfl⟩
  left_inv t := by
    apply Subtype.ext
    apply Subtype.ext
    funext i
    fin_cases i
    · exact t.property.symm
    · rfl
    · rfl
  right_inv q := by apply Subtype.ext; rfl

theorem fixedFirst_sum {S : Type*} [AddCommMonoid S] (d m : ℕ) (W : Counts (d+m)→S) :
    (∑ t : Counts (d+m), if t.val 0=d then W t else 0)=
      ∑ q : ↥(Finset.HasAntidiagonal.antidiagonal m), W ((fixedFirstEquiv d m).symm q).val := by
  classical
  letI : Fintype {t : Counts (d+m) // t.val 0=d} := Fintype.ofFinite _
  rw [← Finset.sum_filter]
  have hs := Finset.sum_subtype (F:=this) (Finset.univ.filter (fun t : Counts (d+m)=>t.val 0=d))
    (by intro t; simp : ∀t : Counts (d+m), t∈Finset.univ.filter (fun t=>t.val 0=d) ↔ t.val 0=d) W
  rw [hs]
  exact ((fixedFirstEquiv d m).symm.sum_comp (fun t=>W t.val)).symm

variable {R : Type*} [CommRing R]

/-- The Jacobian kernel is bilinear in its two side columns. -/
theorem kernel_scale (s p b₁ b₂ q₁ q₂ z₁ z₂ : R) :
    kernel s p (b₁*z₁) (b₂*z₂) (q₁*z₁) (q₂*z₂)=
      kernel s p b₁ b₂ q₁ q₂*z₁*z₂ := by unfold kernel; ring

/-- Polynomial activity kernel, before any Binet substitution. -/
def activityKernel (v w s p : R) (N₁ N₂ : ℕ) : R[X] :=
  C (s+p)*(sideB v N₁*sideB w N₂)
  -C p*(sideD v N₁*sideB w N₂+sideB v N₁*sideD w N₂)
  -C (s+3*p)*(sideD v N₁*sideD w N₂)

theorem activityKernel_eq (v w s p : R) (N₁ N₂ : ℕ) :
    activityKernel v w s p N₁ N₂=
      kernel (C s) (C p) (sideB v N₁) (sideB w N₂) (sideD v N₁) (sideD w N₂) := by
  unfold activityKernel kernel
  simp only [map_add,map_mul,map_ofNat]
  ring

theorem activityKernel_coeff (v w s p : R) (N₁ N₂ m : ℕ) :
    (activityKernel v w s p N₁ N₂).coeff m=
      ∑ q∈Finset.HasAntidiagonal.antidiagonal m,
        kernel s p ((N₁-q.1).choose q.1 : R) ((N₂-q.2).choose q.2 : R)
          (markedChoose (N₁-q.1) q.1 : R) (markedChoose (N₂-q.2) q.2 : R)*
          v^(N₁-2*q.1)*w^(N₂-2*q.2) := by
  simp only [activityKernel,Polynomial.coeff_sub,Polynomial.coeff_C_mul,Polynomial.coeff_add]
  simp only [Polynomial.coeff_mul,mul_add,Finset.mul_sum,Finset.sum_add_distrib]
  rw [← Finset.sum_add_distrib,← Finset.sum_sub_distrib,← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro q hq
  rw [sideB_coeff,sideB_coeff,sideD_coeff,sideD_coeff]
  unfold kernel
  ring

/-- The fixed-first-count forest sum is the coefficient of the exact
finite B/D activity polynomial, whenever its distinguished row is nonempty. -/
theorem fixed_forest_contraction (v w : R) (d m B l₁ l₂ : ℕ) (h : 0<d+B) :
    (∑ t : Counts (d+m), if t.val 0=d then
      (completeKernel d B (l₁+t.val 0+t.val 2) (l₂+t.val 0+t.val 1) (t.val 1) (t.val 2) : R)*
        v^(l₁+(d+m)-2*t.val 1)*w^(l₂+(d+m)-2*t.val 2)
      else 0)=
    (activityKernel v w (markedChoose (d+B) B : R) ((d+B-1).choose B : R)
      (l₁+d+m) (l₂+d+m)).coeff m := by
  rw [fixedFirst_sum,activityKernel_coeff]
  calc
    _ = ∑ q : ↥(Finset.HasAntidiagonal.antidiagonal m),
        kernel (markedChoose (d+B) B : R) ((d+B-1).choose B : R)
          ((l₁+d+m-q.val.1).choose q.val.1 : R) ((l₂+d+m-q.val.2).choose q.val.2 : R)
          (markedChoose (l₁+d+m-q.val.1) q.val.1 : R)
          (markedChoose (l₂+d+m-q.val.2) q.val.2 : R)*
          v^(l₁+d+m-2*q.val.1)*w^(l₂+d+m-2*q.val.2) := by
      apply Finset.sum_congr rfl
      intro q _
      have hsum := Finset.HasAntidiagonal.mem_antidiagonal.mp q.property
      have h₁ : l₁+d+m-q.val.1=l₁+d+q.val.2 := by omega
      have h₂ : l₂+d+m-q.val.2=l₂+d+q.val.1 := by omega
      change (completeKernel d B (l₁+d+q.val.2) (l₂+d+q.val.1) q.val.1 q.val.2 : R)*
        v^(l₁+(d+m)-2*q.val.1)*w^(l₂+(d+m)-2*q.val.2)=_
      rw [h₁,h₂]
      simp only [completeKernel,h,ite_true,kernel,Int.cast_sub,Int.cast_mul,Int.cast_add,
        Int.cast_ofNat,Int.cast_natCast]
      rw [show l₁+(d+m)=l₁+d+m by omega,show l₂+(d+m)=l₂+d+m by omega]
    _ = _ := Finset.sum_coe_sort (Finset.HasAntidiagonal.antidiagonal m) (fun q : ℕ×ℕ =>
        kernel (markedChoose (d+B) B : R) ((d+B-1).choose B : R)
          ((l₁+d+m-q.1).choose q.1 : R) ((l₂+d+m-q.2).choose q.2 : R)
          (markedChoose (l₁+d+m-q.1) q.1 : R) (markedChoose (l₂+d+m-q.2) q.2 : R)*
          v^(l₁+d+m-2*q.1)*w^(l₂+d+m-2*q.2))

end
end Schett.ForestFiniteContraction
