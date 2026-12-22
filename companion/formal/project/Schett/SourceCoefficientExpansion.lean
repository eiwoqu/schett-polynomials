import Schett.CorrelatedPhysicalSource

/-! Exact coefficient expansion of the actual source product, including
all powers of 2 and the original polynomial coefficients. -/
namespace Schett.SourceCoefficientExpansion

open Polynomial Finset
open Schett.CorrelatedPhysicalSource

 theorem coeff_scaleInZ (p : ℝ[X]) (V : MvPolynomial Three ℝ) (n : ℕ) :
    (scaleInZ p V).coeff n=MvPolynomial.C (p.coeff n)*V^n := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    simp only [scaleInZ,Polynomial.eval₂_add,Polynomial.coeff_add] at *
    rw [hp,hq,map_add,add_mul]
  | monomial m c =>
    have he : scaleInZ (Polynomial.monomial m c) V=
        Polynomial.monomial m (MvPolynomial.C c*V^m) := by
      simp only [scaleInZ,Polynomial.eval₂_monomial,RingHom.comp_apply,
        ← Polynomial.C_mul_X_pow_eq_monomial,Polynomial.eval₂_mul,
        Polynomial.eval₂_pow,Polynomial.eval₂_C,Polynomial.eval₂_X,
        mul_pow,Polynomial.C_mul,Polynomial.C_pow]
      ring
    rw [he]
    by_cases hmn : m=n
    · subst m; simp
    · simp [Polynomial.coeff_monomial,hmn]

 theorem extraction_expansion (P φ : ℝ[X]) (K : ℕ) :
    extraction P φ K=
      ∑s∈Finset.HasAntidiagonal.antidiagonal K, ∑t∈Finset.HasAntidiagonal.antidiagonal s.1,
        MvPolynomial.C (φ.coeff t.1*P.coeff t.2*P.coeff s.2*2^(t.2+s.2))*
          w^t.1*u^t.2*v^s.2 := by
  unfold extraction generating
  rw [Polynomial.coeff_mul]
  apply Finset.sum_congr rfl
  intro s hs
  rw [Polynomial.coeff_mul,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro t ht
  rw [coeff_scaleInZ,coeff_scaleInZ,coeff_scaleInZ]
  simp only [mul_pow,MvPolynomial.C_mul,MvPolynomial.C_pow,pow_add]
  ring

 theorem eval_extraction_expansion (P φ : ℝ[X]) (K : ℕ) (x : Three→ℝ) :
    MvPolynomial.eval x (extraction P φ K)=
      ∑s∈Finset.HasAntidiagonal.antidiagonal K, ∑t∈Finset.HasAntidiagonal.antidiagonal s.1,
        (φ.coeff t.1*P.coeff t.2*P.coeff s.2*2^(t.2+s.2))*
          (x 2)^t.1*(x 0)^t.2*(x 1)^s.2 := by
  rw [extraction_expansion]
  simp [w,u,v]

 theorem complex_eval_extraction_expansion (P φ : ℝ[X]) (K : ℕ) (x : Three→ℂ) :
    MvPolynomial.eval x (RealRooted.complexifyMv (extraction P φ K))=
      ∑s∈Finset.HasAntidiagonal.antidiagonal K, ∑t∈Finset.HasAntidiagonal.antidiagonal s.1,
        (((φ.coeff t.1*P.coeff t.2*P.coeff s.2*2^(t.2+s.2)):ℝ):ℂ)*
          (x 2)^t.1*(x 0)^t.2*(x 1)^s.2 := by
  rw [extraction_expansion]
  simp [RealRooted.complexifyMv,w,u,v]

end Schett.SourceCoefficientExpansion
