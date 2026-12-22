import Schett.SourceCoefficientExpansion
import Schett.TreeForestCoefficients

/-! The exact source expansion reindexed into the original forest Counts. -/
namespace Schett.CorrelatedSourceExpansion

open Polynomial Finset
open Schett.ForestGood Schett.ThreeTypeGood Schett.CorrelatedPhysicalSource

noncomputable section

def countsTripleEquiv (n : ℕ) : Counts n ≃
    (Σq : ↥(Finset.HasAntidiagonal.antidiagonal n),
      ↥(Finset.HasAntidiagonal.antidiagonal q.val.1)) where
  toFun t :=
    ⟨⟨(t.val 0+t.val 1,t.val 2),by
      apply Finset.HasAntidiagonal.mem_antidiagonal.mpr
      exact total_counts t⟩,
    ⟨(t.val 0,t.val 1),Finset.HasAntidiagonal.mem_antidiagonal.mpr rfl⟩⟩
  invFun q := ⟨![q.2.val.1,q.2.val.2,q.1.val.2],by
    apply (mem_counts_iff _ _).mpr
    have hq := Finset.HasAntidiagonal.mem_antidiagonal.mp q.1.property
    have hr := Finset.HasAntidiagonal.mem_antidiagonal.mp q.2.property
    change q.2.val.1+q.2.val.2+q.1.val.2=n
    omega⟩
  left_inv t := by
    apply Subtype.ext
    funext k
    fin_cases k <;> rfl
  right_inv q := by
    rcases q with ⟨⟨⟨m,k⟩,hq⟩,⟨⟨j,l⟩,hr⟩⟩
    have hm := Finset.HasAntidiagonal.mem_antidiagonal.mp hr
    dsimp at hm
    subst m
    rfl

/-- A thin reindexing of the frozen SourceCoefficientExpansion theorem. -/
theorem extraction_eq_sum (P φ : ℝ[X]) (K : ℕ) :
    extraction P φ K=
      ∑ t : Counts K,
        MvPolynomial.C (φ.coeff (t.val 0)*P.coeff (t.val 1)*P.coeff (t.val 2)*
          (2:ℝ)^(t.val 1+t.val 2))*
          u^(t.val 1)*v^(t.val 2)*w^(t.val 0) := by
  rw [Schett.SourceCoefficientExpansion.extraction_expansion]
  have he := (countsTripleEquiv K).symm.sum_comp
    (fun t : Counts K=>
      MvPolynomial.C (φ.coeff (t.val 0)*P.coeff (t.val 1)*P.coeff (t.val 2)*
        (2:ℝ)^(t.val 1+t.val 2))*u^(t.val 1)*v^(t.val 2)*w^(t.val 0))
  rw [← he,Fintype.sum_sigma]
  change _=∑q : ↥(Finset.HasAntidiagonal.antidiagonal K),
    ∑r : ↥(Finset.HasAntidiagonal.antidiagonal q.val.1),
      MvPolynomial.C (φ.coeff r.val.1*P.coeff r.val.2*P.coeff q.val.2*
        (2:ℝ)^(r.val.2+q.val.2))*u^r.val.2*v^q.val.2*w^r.val.1
  rw [← Finset.sum_coe_sort]
  apply Fintype.sum_congr
  intro q
  rw [← Finset.sum_coe_sort]
  apply Fintype.sum_congr
  intro r
  ring

theorem complex_eval_extraction_eq_sum (P φ : ℝ[X]) (K : ℕ) (x : Three→ℂ) :
    MvPolynomial.eval x (RealRooted.complexifyMv (extraction P φ K))=
      ∑ t : Counts K,
        (((φ.coeff (t.val 0)*P.coeff (t.val 1)*P.coeff (t.val 2)*
          (2:ℝ)^(t.val 1+t.val 2)):ℝ):ℂ)*
          (x 0)^(t.val 1)*(x 1)^(t.val 2)*(x 2)^(t.val 0) := by
  rw [extraction_eq_sum]
  simp [RealRooted.complexifyMv,w,u,v]


theorem eval₂_extraction_eq_sum {R : Type*} [CommRing R] (ψ : ℝ→+*R)
    (P φ : ℝ[X]) (K : ℕ) (x : Three→R) :
    MvPolynomial.eval₂ ψ x (extraction P φ K)=
      ∑ t : Counts K,
        ψ (φ.coeff (t.val 0)*P.coeff (t.val 1)*P.coeff (t.val 2)*
          (2:ℝ)^(t.val 1+t.val 2))*
          (x 0)^(t.val 1)*(x 1)^(t.val 2)*(x 2)^(t.val 0) := by
  rw [extraction_eq_sum]
  simp [w,u,v]

end
end Schett.CorrelatedSourceExpansion
