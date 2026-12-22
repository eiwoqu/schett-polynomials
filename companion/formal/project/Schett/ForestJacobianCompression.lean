import Schett.TreeForestCoefficients
import Schett.PositiveMarkedSide

/-! Exact first-row compression of the actual forest Good determinant.
The raw kernel keeps the zero external-leaf branch and the zero-upper-index
exception; division by the external leaf count is used only afterwards. -/
namespace Schett.ForestJacobianCompression

open Polynomial Schett.ThreeTypeGood

/-- The three side kernels after the distinguished row is split by Pascal. -/
def kernel {R : Type*} [CommRing R] (s p b₁ b₂ q₁ q₂ : R) : R :=
  (s+p)*b₁*b₂-p*(q₁*b₂+b₁*q₂)-(s+3*p)*q₁*q₂

theorem determinant_kernel {R : Type*} [CommRing R] (s p b₁ b₂ q₁ q₂ : R) :
    determinant (s+p) b₁ b₂ p q₁ q₂ = kernel s p b₁ b₂ q₁ q₂ := by
  unfold determinant kernel
  ring

/-- Complementary binomial entry, valid also when the surviving leaf count is zero. -/
theorem first_choose (t B : ℕ) (h : 0 < t+B) :
    ((t+B).choose t : ℤ) = markedChoose (t+B) B + ((t+B-1).choose B : ℤ) := by
  rw [← Nat.choose_symm (by omega : t ≤ t+B)]
  have hc : t+B-t=B := by omega
  rw [hc]
  have hs : t+B=(t+B-1)+1 := by omega
  conv_lhs => rw [hs, cast_choose_pascal]
  unfold markedChoose
  by_cases hB : 0 < B
  · simp [h, hB, add_comm]
  · have hz : B=0 := by omega
    subst B
    simp

/-- The marked complementary entry is exactly the companion binomial. -/
theorem first_marked (t B : ℕ) (h : 0 < t+B) :
    markedChoose (t+B) t = ((t+B-1).choose B : ℤ) := by
  by_cases ht : 0 < t
  · rw [markedChoose, if_pos ⟨h, ht⟩]
    rw [← Nat.choose_symm (by omega : t-1 ≤ t+B-1)]
    congr 1
    congr 1
    omega
  · have hz : t=0 := by omega
    subst t
    rw [markedChoose_zero_lower, Nat.choose_eq_zero_of_lt (by omega : 0+B-1 < B)]
    rfl

/-- Exact raw Good coefficient with no positive-B premise and no division. -/
theorem raw_kernel (t B N₁ N₂ r₁ r₂ : ℕ) (h : 0 < t+B) :
    raw (t+B) N₁ N₂ t r₁ r₂ =
      kernel (markedChoose (t+B) B) ((t+B-1).choose B : ℤ)
        (N₁.choose r₁ : ℤ) (N₂.choose r₂ : ℤ)
        (markedChoose N₁ r₁) (markedChoose N₂ r₂) := by
  unfold raw
  rw [first_choose t B h, first_marked t B h, determinant_kernel]

/-- B=0 has the (1,1,3) Jacobian weights, rather than a singular positive-B formula. -/
theorem raw_kernel_zero_leaf (t N₁ N₂ r₁ r₂ : ℕ) (ht : 0 < t) :
    raw t N₁ N₂ t r₁ r₂ =
      (N₁.choose r₁ : ℤ)*(N₂.choose r₂ : ℤ)
        -(markedChoose N₁ r₁*(N₂.choose r₂ : ℤ)+
          (N₁.choose r₁ : ℤ)*markedChoose N₂ r₂)
        -3*markedChoose N₁ r₁*markedChoose N₂ r₂ := by
  have hr := raw_kernel t 0 N₁ N₂ r₁ r₂ (by simpa using ht)
  simpa [kernel] using hr

/-- The exceptional empty distinguished row has weights (1,0,1). -/
theorem raw_kernel_zero_upper (N₁ N₂ r₁ r₂ : ℕ) :
    raw 0 N₁ N₂ 0 r₁ r₂ =
      (N₁.choose r₁ : ℤ)*(N₂.choose r₂ : ℤ)-markedChoose N₁ r₁*markedChoose N₂ r₂ := by
  simp [raw, determinant]

/-- Euler relation of the two first-row binomials, with all B=0 cases intact. -/
theorem first_euler (t B : ℕ) (h : 0 < t+B) :
    (B : ℤ)*((t+B-1).choose B : ℤ) = (t : ℤ)*markedChoose (t+B) B := by
  have hm := markedChoose_mul (t+B) B
  have hc : ((t+B).choose B : ℤ) = ((t+B).choose t : ℤ) := by
    rw [← Nat.choose_symm (by omega : B ≤ t+B)]
    congr 1
    congr 1
    omega
  rw [hc, first_choose t B h] at hm
  push_cast at hm
  nlinarith

/-- Multiplying the raw kernel by B gives exactly the unnormalised marked-source weights. -/
theorem kernel_clear {R : Type*} [CommRing R] (B t s p b₁ b₂ q₁ q₂ : R)
    (hp : B*p=t*s) :
    B*kernel s p b₁ b₂ q₁ q₂ =
      (B+t)*s*b₁*b₂-t*s*(q₁*b₂+b₁*q₂)-(B+3*t)*s*q₁*q₂ := by
  calc
    _ = (B*s+B*p)*b₁*b₂-(B*p)*(q₁*b₂+b₁*q₂)-(B*s+3*(B*p))*q₁*q₂ := by
      unfold kernel
      ring
    _ = _ := by rw [hp]; ring

/-- Complete finite kernel: the empty first row is retained separately. -/
def completeKernel (t B N₁ N₂ r₁ r₂ : ℕ) : ℤ :=
  if 0<t+B then
    kernel (markedChoose (t+B) B) ((t+B-1).choose B : ℤ)
      (N₁.choose r₁ : ℤ) (N₂.choose r₂ : ℤ) (markedChoose N₁ r₁) (markedChoose N₂ r₂)
  else (N₁.choose r₁ : ℤ)*(N₂.choose r₂ : ℤ)-markedChoose N₁ r₁*markedChoose N₂ r₂

theorem raw_completeKernel (t B N₁ N₂ r₁ r₂ : ℕ) :
    raw (t+B) N₁ N₂ t r₁ r₂=completeKernel t B N₁ N₂ r₁ r₂ := by
  unfold completeKernel
  split_ifs with h
  · exact raw_kernel t B N₁ N₂ r₁ r₂ h
  · have ht : t=0 := by omega
    have hB : B=0 := by omega
    subst t B
    exact raw_kernel_zero_upper N₁ N₂ r₁ r₂

open Schett.ForestGood

/-- The first-row flow equation of an actual forest term is enough to
identify its signed Good coefficient with the complete Jacobian kernel. -/
theorem good_completeKernel_of_flow (l t : Triple) (B : ℕ)
    (h : l 0+total t=B+2*t 0) :
    good l t=completeKernel (t 0) B (l 1+t 0+t 2) (l 2+t 0+t 1) (t 1) (t 2) := by
  have he : l 0+t 1+t 2=t 0+B := by unfold total at h; omega
  change raw (l 0+t 1+t 2) (l 1+t 0+t 2) (l 2+t 0+t 1) (t 0) (t 1) (t 2)=_
  rw [he,raw_completeKernel]

noncomputable section
variable {R : Type*} [CommRing R]

/-- Scalar coefficient of one actual forest monomial. This tests the
untruncated flow equality, so B=0 cannot admit a negative-leaf artefact. -/
theorem forest_weight_coeff (v w : R) (l t : Triple) (B : ℕ) :
    (weight (leafWeights (Polynomial.X : R[X]) (Polynomial.C v) (Polynomial.C w)) l t).coeff B=
      if l 0+total t=B+2*t 0 then
        (completeKernel (t 0) B (l 1+t 0+t 2) (l 2+t 0+t 1) (t 1) (t 2) : R)*
          v^(leafExponent l t 1)*w^(leafExponent l t 2)
      else 0 := by
  have hm : ForestGood.monomial (leafWeights (Polynomial.X : R[X]) (Polynomial.C v) (Polynomial.C w)) l t =
      Polynomial.C (v^(leafExponent l t 1)*w^(leafExponent l t 2))*Polynomial.X^(leafExponent l t 0) := by
    simp [ForestGood.monomial,leafWeights,Fin.prod_univ_succ]
    ring
  unfold weight
  rw [hm]
  have hc : (good l t : R[X])=Polynomial.C (good l t : R) := by simp
  rw [hc,← mul_assoc,← Polynomial.C_mul,Polynomial.coeff_C_mul_X_pow]
  by_cases hg : good l t=0
  · by_cases hf : l 0+total t=B+2*t 0
    · have hz := good_completeKernel_of_flow l t B hf
      rw [hg] at hz
      simp [hg,hf,← hz]
    · simp [hg,hf]
  · have hs := good_support l t hg 0
    have he : leafExponent l t 0=B ↔ l 0+total t=B+2*t 0 := by unfold leafExponent; omega
    by_cases hf : l 0+total t=B+2*t 0
    · rw [if_pos (he.mpr hf).symm,if_pos hf,good_completeKernel_of_flow l t B hf]
      ring
    · rw [if_neg (fun h => hf (he.mp h.symm)),if_neg hf]

variable [Algebra ℚ R]

/-- Actual Ze slice as a finite complete Jacobian kernel sum. It retains
all a,b,B, the B=0 branch, and the empty distinguished row. -/
theorem actual_slice_completeKernel (v w : R) (a b B : ℕ) :
    (ZeCoeff (Polynomial.X : R[X]) (Polynomial.C v) (Polynomial.C w) a b).coeff B=
      ∑ r : Counts a, (good (singletonRoots 0) r.val : R)*
        ∑ t : Counts b,
          if leafExponent (singletonRoots 0) r.val 0+b=B+2*t.val 0 then
            (completeKernel (t.val 0) B
              (leafExponent (singletonRoots 0) r.val 1+t.val 0+t.val 2)
              (leafExponent (singletonRoots 0) r.val 2+t.val 0+t.val 1)
              (t.val 1) (t.val 2) : R)*
              v^(leafExponent (leafExponent (singletonRoots 0) r.val) t.val 1)*
              w^(leafExponent (leafExponent (singletonRoots 0) r.val) t.val 2)
          else 0 := by
  have hz := actual_tree_core_forest_C (Polynomial.X : R[X]) (Polynomial.C v) (Polynomial.C w) a b
  rw [coeff_Ze,xyGrade_zero,xyGrade_one] at hz
  rw [hz,Polynomial.finsetSum_coeff]
  apply Finset.sum_congr rfl
  intro r _
  have hc : (good (singletonRoots 0) r.val : R[X])=Polynomial.C (good (singletonRoots 0) r.val : R) := by simp
  rw [hc,Polynomial.coeff_C_mul,candidate,Polynomial.finsetSum_coeff]
  congr 1
  apply Finset.sum_congr rfl
  intro t _
  rw [forest_weight_coeff,total_counts]

end
end Schett.ForestJacobianCompression

