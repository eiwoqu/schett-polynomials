import Schett.ZeroOddCountIdentity
import Schett.ZeroOddCountSeedExpansion
import Schett.ForestBinetContraction
import Schett.ForestPowerNormalization
import Schett.CorrelatedSourceExpansion

namespace Schett.ActualZeroOddCountIdentity
noncomputable section
open PowerSeries Schett.ZeroOddCountIdentity

open Schett.PhysicalParameters Schett.ForestGood Schett.ThreeTypeGood
open Schett.MarkedSidePolynomial Schett.CorrelatedPhysicalSource
open Finset
open scoped Polynomial
attribute [local instance] Classical.propDecidable

theorem original_slice_eval (a b B : ℕ) (rho : ℝ) :
    (((ZeCoeff (Polynomial.X:ℝ[X][X]) (Polynomial.C Polynomial.X) 1 a b).coeff B).eval rho)=
      (ZeCoeff (Polynomial.X:ℝ[X]) (Polynomial.C rho) 1 a b).coeff B := by
  simp only [ZeCoeff,Polynomial.finsetSum_coeff,one_pow,mul_one,← Polynomial.C_pow,Polynomial.coeff_mul_C,
    Polynomial.coeff_X_pow,Polynomial.eval_finsetSum]
  apply Finset.sum_congr rfl
  intro t ht
  by_cases he : t.val.ee=B <;> simp [he,Ne.symm]

/-- Polynomial identity obtained from the frozen actual-tree source theorem,
before making any quadratic or differential change of coordinates. -/
theorem original_source_polynomial (a b B : ℕ) (ha : 0<a) :
    Polynomial.C (a:ℝ)*
      ((ZeCoeff (Polynomial.X:ℝ[X][X]) (Polynomial.C Polynomial.X) 1 a b).coeff B)=
      ∑ j : Counts (halfA a),
        Polynomial.C ((originalF a).coeff (j.val 0)*(originalSide a).coeff (j.val 1)*
          (originalSide a).coeff (j.val 2))*
        ∑ t : Counts b,
          if (2*j.val 0+1-alpha a)+b=B+2*t.val 0 then
            Polynomial.C (Schett.ForestJacobianCompression.completeKernel (t.val 0) B
              (2*j.val 1+alpha a+t.val 0+t.val 2)
              (2*j.val 2+alpha a+t.val 0+t.val 1) (t.val 1) (t.val 2):ℝ)*
                Polynomial.X^(2*j.val 1+alpha a+b-2*t.val 1)
          else 0 := by
  apply Polynomial.funext
  intro rho
  simpa only [Polynomial.eval_mul,Polynomial.eval_C,original_slice_eval,
    Polynomial.eval_finsetSum,apply_ite,Polynomial.eval_zero,Polynomial.C_1,
    Polynomial.eval_pow,Polynomial.eval_X,one_pow,mul_one] using
    Schett.ForestCoreReindex.actual_slice_original_source rho 1 a b B ha

/-- The original counting polynomial source at arbitrary complex rho,
with the literal B0 kernel weights (1,1,3) retained. -/
theorem original_source_eval_complex (a b B : ℕ) (ha : 0<a) (rho : ℂ) :
    (a:ℂ)*((ZeCoeff (Polynomial.X:ℝ[X][X]) (Polynomial.C Polynomial.X) 1 a b).coeff B).eval₂ (algebraMap ℝ ℂ) rho=
      ∑ j : Counts (halfA a),
        (((originalF a).coeff (j.val 0)*(originalSide a).coeff (j.val 1)*
          (originalSide a).coeff (j.val 2):ℝ):ℂ)*
        ∑ t : Counts b,
          if (2*j.val 0+1-alpha a)+b=B+2*t.val 0 then
            (Schett.ForestJacobianCompression.completeKernel (t.val 0) B
              (2*j.val 1+alpha a+t.val 0+t.val 2)
              (2*j.val 2+alpha a+t.val 0+t.val 1) (t.val 1) (t.val 2):ℂ)*
                rho^(2*j.val 1+alpha a+b-2*t.val 1)
          else 0 := by
  have h := congrArg (fun p:ℝ[X]=>p.eval₂ (algebraMap ℝ ℂ) rho)
    (original_source_polynomial a b B ha)
  have hc (z:ℤ) : (z:ℝ[X]).eval₂ (algebraMap ℝ ℂ) rho=(z:ℂ) :=
    map_intCast (Polynomial.eval₂RingHom (algebraMap ℝ ℂ) rho) z
  simpa [Polynomial.eval₂_finsetSum,apply_ite,hc] using h


/-- The exact B0 finite forest kernel contracted to one scalar coefficient.
Off-support terms vanish by the original flow guard and by PowerSeries.X-divisibility. -/
theorem zero_odd_forest_coefficient (A b α C ell k l : ℕ)
    (hb : 0<b) (hα : α≤1) (hC : α+b=2*C+1) (hA : ell+k+l=A)
    (rho : ℂ) (hrho : rho≠0) :
    (∑ t : Counts b,
      if (2*ell+1-α)+b=2*t.val 0 then
        (Schett.ForestJacobianCompression.completeKernel (t.val 0) 0
          (2*k+α+t.val 0+t.val 2) (2*l+α+t.val 0+t.val 1)
          (t.val 1) (t.val 2):ℂ)*rho^(2*k+α+b-2*t.val 1)
      else 0)=
    coeff C (PowerSeries.X^ell*(PowerSeries.C rho+PowerSeries.X)^(2*k)*(1+PowerSeries.C rho*PowerSeries.X)^(2*l)*
      N rho^(C+ell+1)*gInv^(2*(A+C+1))*j rho) := by
  by_cases he : ell≤C
  · let d := ell+C+1-α
    let m := C-ell
    have hd : 0<d := by dsimp [d]; omega
    have hdm : d+m=b := by dsimp [d,m]; omega
    have hf := Schett.ForestBinetContraction.fixed_forest_binet rho hrho d m 0
      (2*k+α) (2*l+α) (by omega) (by omega)
    rw [hdm] at hf
    calc
      _ = ∑ t : Counts b, if t.val 0=d then
        (Schett.ForestJacobianCompression.completeKernel d 0
          (2*k+α+t.val 0+t.val 2) (2*l+α+t.val 0+t.val 1)
          (t.val 1) (t.val 2):ℂ)*rho^(2*k+α+b-2*t.val 1) else 0 := by
        apply Finset.sum_congr rfl
        intro t ht
        have hg : (2*ell+1-α)+b=2*t.val 0 ↔ t.val 0=d := by dsimp [d]; omega
        simp only [hg]
        split_ifs with hd0
        · rw [hd0]
        · rfl
      _ = _ := hf
      _ = coeff m ((PowerSeries.C rho+PowerSeries.X)^(2*k)*(1+PowerSeries.C rho*PowerSeries.X)^(2*l)*
        N rho^(C+ell+1)*gInv^(2*(A+C+1))*j rho) := by
        have hs : markedChoose (d+0) 0=0 := by simp
        have hp : (d+0-1).choose 0=1 := by simp
        rw [hs,hp]
        simp only [Int.cast_zero,map_zero,Nat.cast_one,map_one,one_mul,zero_add]
        rw [show 2*k+α+d+m+1=b+α+2*k+1 by omega,
          show 2*l+α+d+m+1=b+α+2*l+1 by omega]
        rw [Schett.ForestPowerNormalization.lambda_phi_powers rho hrho b α k l m
          (by dsimp [m]; omega)]
        have hn : b+α-m=C+ell+1 := by dsimp [m]; omega
        have hg : 2*(b+α+k+l-m)=2*(A+C+1) := by dsimp [m]; omega
        rw [hn,hg]
        rfl
      _ = _ := by
        have hn : m+ell=C := by dsimp [m]; omega
        have hx := PowerSeries.coeff_X_pow_mul
            ((PowerSeries.C rho+PowerSeries.X)^(2*k)*(1+PowerSeries.C rho*PowerSeries.X)^(2*l)*
              N rho^(C+ell+1)*gInv^(2*(A+C+1))*j rho) ell m
        rw [hn] at hx
        simpa only [mul_assoc] using hx.symm
  · have hsum : (∑ t : Counts b,
      if (2*ell+1-α)+b=2*t.val 0 then
        (Schett.ForestJacobianCompression.completeKernel (t.val 0) 0
          (2*k+α+t.val 0+t.val 2) (2*l+α+t.val 0+t.val 1)
          (t.val 1) (t.val 2):ℂ)*rho^(2*k+α+b-2*t.val 1)
      else 0)=0 := by
      apply Finset.sum_eq_zero
      intro t ht
      have ht0 := counts_component_le t 0
      rw [ite_eq_right (by omega)]
    rw [hsum]
    symm
    have hx := PowerSeries.coeff_X_pow_mul'
      ((PowerSeries.C rho+PowerSeries.X)^(2*k)*(1+PowerSeries.C rho*PowerSeries.X)^(2*l)*
        N rho^(C+ell+1)*gInv^(2*(A+C+1))*j rho) ell C
    simpa only [ite_eq_right he,mul_assoc] using hx

/-- Exact original-tree to actual B0 Jacobian normalization. The common
factor is a*2^A, with A computed from the original a. -/
theorem original_zero_odd_jacobian (a b : ℕ) (ha : 0<a) (hb : 0<b)
    (hB : oddCount a b 0=0) (rho : ℂ) (hrho : rho≠0) :
    (2:ℂ)^(halfA a)*(a:ℂ)*
      (Schett.OriginalSliceSeries.extractedSlice a b 0).eval₂ (algebraMap ℝ ℂ) rho=
    PowerSeries.coeff (halfTail a b) (N rho^(halfTail a b)*
      (scalarPolynomial rho (Schett.HomogeneousMobiusSource.seed
        (RealRooted.complexifyMv (physicalF a b 0))):ℂ⟦X⟧)*j rho*
          gInv^(2*(halfA a+halfTail a b+1))) := by
  have hα : alpha a≤1 := by unfold alpha; omega
  have hC : alpha a+b=2*halfTail a b+1 := by
    simp only [alpha,halfTail,oddCount,epsilon] at *
    omega
  rw [Schett.ZeroOddCountSource.physicalF_eq_extraction a b hB,
    Schett.ZeroOddCountSeedExpansion.seed_jacobian_coefficient]
  have hs := original_source_eval_complex a b 0 ha rho
  have hx : (Schett.OriginalSliceSeries.extractedSlice a b 0)=
      (ZeCoeff (Polynomial.X:ℝ[X][X]) (Polynomial.C Polynomial.X) 1 a b).coeff 0 := by
    simp only [Schett.OriginalSliceSeries.extractedSlice,hB]
  rw [hx,mul_assoc,hs]
  congr 1
  apply Finset.sum_congr rfl
  intro t ht
  congr 1
  have hA := total_counts t
  change t.val 0+t.val 1+t.val 2=halfA a at hA
  simpa only [zero_add] using zero_odd_forest_coefficient (halfA a) b (alpha a)
    (halfTail a b) (t.val 0) (t.val 1) (t.val 2) hb hα hC hA rho hrho

/-- For every positive C, the literal stable B0 contraction has the exact
original polynomial normalization, before applying a root-transfer theorem. -/
theorem original_zero_odd_contraction (a b : ℕ) (ha : 0<a) (hb : 0<b)
    (hB : oddCount a b 0=0) (rho : ℂ) (hrho : rho≠0) :
    MvPolynomial.eval (fun _=>rho)
      (Schett.ZeroOddCountContraction.contraction (halfA a) (halfTail a b)
        (Schett.HomogeneousMobiusSource.seed (RealRooted.complexifyMv (physicalF a b 0))))=
      (halfTail a b:ℂ)*(2:ℂ)^(halfA a)*(a:ℂ)*
        (Schett.OriginalSliceSeries.extractedSlice a b 0).eval₂ (algebraMap ℝ ℂ) rho := by
  rw [eval_contraction_as_jacobian _ _ rho hrho,← original_zero_odd_jacobian a b ha hb hB rho hrho]
  ring

/-- The C=0 branch uses the direct W=0 source value, with no division by C. -/
theorem original_zero_odd_direct (a b : ℕ) (ha : 0<a) (hb : 0<b)
    (hB : oddCount a b 0=0) (hC : halfTail a b=0) (rho : ℂ) (hrho : rho≠0) :
    (2:ℂ)^(halfA a)*(a:ℂ)*
      (Schett.OriginalSliceSeries.extractedSlice a b 0).eval₂ (algebraMap ℝ ℂ) rho=
      rho*MvPolynomial.eval ![rho^2,1,0] (RealRooted.complexifyMv (physicalF a b 0)) := by
  rw [original_zero_odd_jacobian a b ha hb hB rho hrho,hC,zero_extraction_coefficient]


noncomputable def actualContractionPolynomial (a b : ℕ) : Polynomial ℂ :=
  MvPolynomial.uniqueAlgEquiv ℂ Unit
    (Schett.ZeroOddCountContraction.contraction (halfA a) (halfTail a b)
      (Schett.HomogeneousMobiusSource.seed (RealRooted.complexifyMv (physicalF a b 0))))

theorem actualContractionPolynomial_eval (a b : ℕ) (rho : ℂ) :
    (actualContractionPolynomial a b).eval rho=
      MvPolynomial.eval (fun _=>rho)
        (Schett.ZeroOddCountContraction.contraction (halfA a) (halfTail a b)
          (Schett.HomogeneousMobiusSource.seed (RealRooted.complexifyMv (physicalF a b 0)))) := by
  simpa only [actualContractionPolynomial,Polynomial.eval₂_id,MvPolynomial.eval₂_id] using
    (MvPolynomial.eval₂_const_uniqueAlgEquiv
      (f:=Schett.ZeroOddCountContraction.contraction (halfA a) (halfTail a b)
        (Schett.HomogeneousMobiusSource.seed (RealRooted.complexifyMv (physicalF a b 0))))
      (φ:=RingHom.id ℂ) (a:=rho))

/-- Exact connection to OriginalSliceSeries.original_Q_from_actual_series. -/
theorem extractedSlice_eval_eq_parityLift (a b : ℕ) (rho : ℂ) :
    (Schett.OriginalSliceSeries.extractedSlice a b 0).eval₂ (algebraMap ℝ ℂ) rho=
      (parityLiftPolynomial (Q a b 0) (epsilon a b)).eval rho := by
  have hs := Schett.OriginalSliceSeries.original_Q_from_actual_series a b 0
  change (Schett.OriginalSliceSeries.extractedSlice a b 0).map (algebraMap ℝ ℂ)=
    parityLiftPolynomial (Q a b 0) (epsilon a b) at hs
  simpa only [Polynomial.eval_map] using congrArg (fun p:Polynomial ℂ=>p.eval rho) hs

theorem actualContractionPolynomial_identity (a b : ℕ) (ha : 0<a) (hb : 0<b)
    (hB : oddCount a b 0=0) :
    actualContractionPolynomial a b=
      Polynomial.C ((halfTail a b:ℂ)*(2:ℂ)^(halfA a)*(a:ℂ))*
        parityLiftPolynomial (Q a b 0) (epsilon a b) := by
  apply Polynomial.eq_of_infinite_eval_eq
  apply (Set.infinite_univ.sdiff (Set.finite_singleton (0:ℂ))).mono
  intro rho hrho
  have hn : rho≠0 := by simpa using hrho
  change (actualContractionPolynomial a b).eval rho=_
  rw [actualContractionPolynomial_eval,original_zero_odd_contraction a b ha hb hB rho hn,
    Polynomial.eval_mul,Polynomial.eval_C,extractedSlice_eval_eq_parityLift]

/-- The positive-C B0 output is the literal frozen stable contraction. -/
theorem actualContractionPolynomial_stable_or_zero (a b : ℕ) (ha : 0<a)
    (hB : oddCount a b 0=0) :
    actualContractionPolynomial a b=0 ∨
      RealRooted.IsRightHalfPlaneStable (actualContractionPolynomial a b) := by
  rcases Schett.ZeroOddCountSource.actual_contraction_stable_or_zero a b ha hB with hz | hs
  · left
    simp only [actualContractionPolynomial,hz,map_zero]
  · right
    intro rho hrho
    rw [actualContractionPolynomial_eval]
    exact hs (fun _=>rho) (fun _=>hrho)

/-- B0 direct boundary transfers the actual W=0 nonvanishing theorem. -/
theorem zero_odd_direct_nonpositive_real_zeros (a b : ℕ) (ha : 0<a) (hb : 0<b)
    (hB : oddCount a b 0=0) (hC : halfTail a b=0) :
    HasNonpositiveRealZeros (Q a b 0) := by
  apply nonpositive_real_zeros_of_parity_lift_stable (ε:=epsilon a b)
  intro rho hrho hz
  have hn : rho≠0 := by intro h; simp [h] at hrho
  have hs := Schett.ZeroMarkerSource.actual_direct_boundary_ne_zero a b ha hB rho hrho
  have he := original_zero_odd_direct a b ha hb hB hC rho hn
  have hslice : (Schett.OriginalSliceSeries.extractedSlice a b 0).eval₂ (algebraMap ℝ ℂ) rho=0 := by
    rw [extractedSlice_eval_eq_parityLift,parityLiftPolynomial_eval,hz]
  rw [hslice,mul_zero] at he
  exact (mul_ne_zero hn hs) he.symm

/-- The B=0 branch of the original floor-indexed Schett polynomial theorem.
Only the original natural indices, support and nonzero-Q conditions remain. -/
theorem zero_odd_nonpositive_real_zeros (a b i : ℕ) (ha : 0<a) (hb : 0<b)
    (hB : oddCount a b i=0) (_hsupport : i+1≤(a+b)/2) (hq : Q a b i≠0) :
    HasNonpositiveRealZeros (Q a b i) := by
  have hi := (Schett.ZeroOddCountSource.zero_oddCount_iff a b i).mp hB
  obtain ⟨rfl,_⟩ := hi
  by_cases hC : halfTail a b=0
  · exact zero_odd_direct_nonpositive_real_zeros a b ha hb hB hC
  · apply nonpositive_real_zeros_of_stable_or_zero_output hq
      (mul_ne_zero (mul_ne_zero (by exact_mod_cast hC) (pow_ne_zero _ (by norm_num)))
        (by exact_mod_cast (Nat.ne_of_gt ha)))
      (actualContractionPolynomial_identity a b ha hb hB)
      (actualContractionPolynomial_stable_or_zero a b ha hB)

end
end Schett.ActualZeroOddCountIdentity
