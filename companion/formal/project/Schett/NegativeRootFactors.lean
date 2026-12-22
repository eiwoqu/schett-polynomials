import Schett.MarkedSidePolynomial
import Mathlib.Algebra.BigOperators.Fin

/-! Positive linear factors indexed by the actual root multiset, including
multiplicity. Constant normalization is exactly p(0). -/
namespace Schett.NegativeRootFactors

open Polynomial

abbrev RootIndex (p : ℝ[X]) := Fin p.roots.toList.length

noncomputable def rootValue (p : ℝ[X]) (i : RootIndex p) : ℝ := p.roots.toList.get i
noncomputable def weight (p : ℝ[X]) (i : RootIndex p) : ℝ := (-rootValue p i)⁻¹

 theorem rootValue_mem (p : ℝ[X]) (i : RootIndex p) : rootValue p i∈p.roots := by
  apply Multiset.mem_toList.mp
  exact List.get_mem p.roots.toList i

 theorem weight_pos (p : ℝ[X]) (hneg : ∀x, p.IsRoot x → x < 0) (i : RootIndex p) :
    0 < weight p i :=
  inv_pos.mpr (neg_pos.mpr (hneg _ (Polynomial.isRoot_of_mem_roots (rootValue_mem p i))))

 theorem rootIndex_card (p : ℝ[X]) (hp : p.Splits) : Fintype.card (RootIndex p)=p.natDegree := by
  simp only [RootIndex, Fintype.card_fin, Multiset.length_toList]
  exact hp.natDegree_eq_card_roots.symm

 theorem indexed_factorization (p : ℝ[X]) (hp : p.Splits) :
    p=Polynomial.C p.leadingCoeff*∏i : RootIndex p, (X-Polynomial.C (rootValue p i)) := by
  calc
    p=Polynomial.C p.leadingCoeff*(p.roots.map (fun r=>X-Polynomial.C r)).prod := hp.eq_prod_roots
    _=Polynomial.C p.leadingCoeff*∏i : RootIndex p, (X-Polynomial.C (rootValue p i)) := by
      congr 1
      symm
      calc
        _ = (List.ofFn (fun i : RootIndex p => X-Polynomial.C (rootValue p i))).prod :=
          (List.prod_ofFn).symm
        _ = (p.roots.toList.map (fun r : ℝ => X-Polynomial.C r)).prod := by
          congr 1
          change List.ofFn ((fun r : ℝ => (X-Polynomial.C r : ℝ[X]))∘p.roots.toList.get)=_
          rw [← List.map_ofFn, List.ofFn_get]
        _ = _ := Multiset.prod_map_toList _ _

 theorem linear_factor (r : ℝ) (hr : r < 0) :
    (X-Polynomial.C r : ℝ[X])=
      Polynomial.C (-r)*(1+Polynomial.C ((-r)⁻¹)*X) := by
  have hn : -r≠0 := ne_of_gt (neg_pos.mpr hr)
  rw [mul_add, mul_one, ← mul_assoc, ← Polynomial.C_mul, mul_inv_cancel₀ hn, map_one, one_mul]
  rw [Polynomial.C_neg]
  ring

/-- Actual split negative-root polynomial, with all positive normalizations
retained. No chosen factorization is used as its definition. -/
theorem normalized_factorization (p : ℝ[X]) (hp : p.Splits)
    (hneg : ∀x, p.IsRoot x → x < 0) :
    p=Polynomial.C (p.coeff 0)*∏i : RootIndex p, (1+Polynomial.C (weight p i)*X) := by
  let A : ℝ := p.leadingCoeff*∏i : RootIndex p, -rootValue p i
  let Q : ℝ[X] := ∏i : RootIndex p, (1+Polynomial.C (weight p i)*X)
  have hlin : ∀i : RootIndex p, X-Polynomial.C (rootValue p i)=
      Polynomial.C (-rootValue p i)*(1+Polynomial.C (weight p i)*X) := by
    intro i
    exact linear_factor _ (hneg _ (Polynomial.isRoot_of_mem_roots (rootValue_mem p i)))
  have hA : p=Polynomial.C A*Q := by
    calc
      p=Polynomial.C p.leadingCoeff*∏i : RootIndex p, (X-Polynomial.C (rootValue p i)) :=
        indexed_factorization p hp
      _=Polynomial.C A*Q := by
        simp_rw [hlin]
        rw [Finset.prod_mul_distrib, ← map_prod]
        unfold A Q
        rw [Polynomial.C_mul]
        ring
  have hQ : Q.eval 0=1 := by
    simp only [Q, Polynomial.eval_prod, Polynomial.eval_add, Polynomial.eval_one,
      Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, mul_zero, add_zero,
      Finset.prod_const_one]
  have hc : p.coeff 0=A := by
    rw [Polynomial.coeff_zero_eq_eval_zero, hA, Polynomial.eval_mul, Polynomial.eval_C, hQ, mul_one]
  simpa only [hc] using hA

end Schett.NegativeRootFactors
