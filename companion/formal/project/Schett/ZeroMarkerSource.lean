import Schett.ZeroOddCountSource

/-! Exact zero-marker specialization for the direct C=0 boundary. -/
namespace Schett.ZeroMarkerSource

open Polynomial RealRooted
open Schett.CorrelatedPhysicalSource Schett.NegativeRootFactors
open Schett.FiniteCoefficientFunctional

noncomputable def dropMarker : MvPolynomial Three ℝ→ₐ[ℝ]MvPolynomial Three ℝ :=
  MvPolynomial.aeval ![u,v,0]

theorem map_scaleInZ (ψ : MvPolynomial Three ℝ→ₐ[ℝ]MvPolynomial Three ℝ)
    (p : ℝ[X]) (V : MvPolynomial Three ℝ) :
    (scaleInZ p V).map ψ.toRingHom=scaleInZ p (ψ V) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    simp only [scaleInZ,Polynomial.eval₂_add,Polynomial.map_add] at *
    rw [hp,hq]
  | monomial n r => simp [scaleInZ,Polynomial.eval₂_monomial]

theorem scaleInZ_zero (p : ℝ[X]) :
    scaleInZ p 0=Polynomial.C (MvPolynomial.C (p.coeff 0)) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    simp only [scaleInZ,Polynomial.eval₂_add,coeff_add,map_add] at *
    rw [hp,hq]
  | monomial n r =>
    cases n <;> simp [scaleInZ,Polynomial.eval₂_monomial]

theorem generating_dropMarker (P φ : ℝ[X]) :
    (generating P φ).map dropMarker.toRingHom=generating P (Polynomial.C (φ.coeff 0)) := by
  simp only [generating,Polynomial.map_mul,map_scaleInZ]
  have hu : dropMarker (MvPolynomial.C 2*u)=MvPolynomial.C 2*u := by simp [dropMarker,u,v]
  have hv : dropMarker (MvPolynomial.C 2*v)=MvPolynomial.C 2*v := by simp [dropMarker,u,v]
  have hw : dropMarker w=0 := by simp [dropMarker,w]
  rw [hu,hv,hw,scaleInZ_zero]
  simp [scaleInZ]

theorem extraction_dropMarker (P φ : ℝ[X]) (K : ℕ) :
    dropMarker (extraction P φ K)=extraction P (Polynomial.C (φ.coeff 0)) K := by
  have h := congrArg (fun p:((MvPolynomial Three ℝ)[X])=>p.coeff K) (generating_dropMarker P φ)
  simp only [Polynomial.coeff_map] at h
  exact h

theorem eval_complexify_dropMarker (F : MvPolynomial Three ℝ) (x : Three→ℂ) :
    MvPolynomial.eval x (complexifyMv (dropMarker F))=
      MvPolynomial.eval ![x 0,x 1,0] (complexifyMv F) := by
  have he : (MvPolynomial.eval x).comp
      ((MvPolynomial.map (algebraMap ℝ ℂ)).comp dropMarker.toRingHom)=
      (MvPolynomial.eval ![x 0,x 1,0]).comp (MvPolynomial.map (algebraMap ℝ ℂ)) := by
    apply MvPolynomial.ringHom_ext
    · intro c
      simp [dropMarker]
    · intro i
      fin_cases i <;> simp [dropMarker,u,v]
  exact congrArg (fun ψ=>ψ F) he

theorem extraction_zero_marker_ne_zero (P φ : ℝ[X]) (K : ℕ)
    (hPs : P.Splits) (hP : ∀x,P.IsRoot x→x<0)
    (hP0 : 0<P.coeff 0) (hφ0 : 0<φ.coeff 0) (hK : K≤2*P.natDegree)
    (r s : ℂ) (hr : 0<r.re) (hs : 0<s.re) :
    MvPolynomial.eval ![r,s,0] (complexifyMv (extraction P φ K))≠0 := by
  have hcs : (Polynomial.C (φ.coeff 0)).Splits := Polynomial.Splits.C _
  have hcn : ∀x,(Polynomial.C (φ.coeff 0)).IsRoot x→x<0 := by
    intro x hx
    have hzero : φ.coeff 0=0 := by simpa only [Polynomial.IsRoot,Polynomial.eval_C] using hx
    linarith
  have hcard : K≤Fintype.card (SourceIndex P (Polynomial.C (φ.coeff 0))) := by
    simpa only [SourceIndex,Fintype.card_sum,rootIndex_card _ hPs,rootIndex_card _ hcs,
      Polynomial.natDegree_C,zero_add,← two_mul] using hK
  have hstable := extraction_right_stable P (Polynomial.C (φ.coeff 0)) hPs hcs hP hcn
    hP0 (by simpa using hφ0) K hcard
  have h := hstable ![r,s,1] (by intro i; fin_cases i <;> simp_all)
  rw [← extraction_dropMarker] at h
  simpa only [eval_complexify_dropMarker,Matrix.cons_val_zero,Matrix.cons_val_one] using h

theorem extraction_square_specialization_ne_zero (P φ : ℝ[X]) (K : ℕ)
    (hPs : P.Splits) (hφs : φ.Splits)
    (hP : ∀x,P.IsRoot x→x<0) (hφ : ∀x,φ.IsRoot x→x<0)
    (hP0 : 0<P.coeff 0) (hφ0 : 0<φ.coeff 0) (hK : K≤2*P.natDegree)
    (r : ℂ) (hr : 0<r.re) :
    MvPolynomial.eval ![r^2,1,0] (complexifyMv (extraction P φ K))≠0 := by
  have hrn : r≠0 := by intro h; simpa [h] using hr
  have hhom := (extraction_isHomogeneous P φ hPs hφs hP hφ K).map (algebraMap ℝ ℂ)
  have he : ![r^2,1,0]=(fun i:Fin 3=>r*(![r,r⁻¹,0] i)) := by
    funext i
    fin_cases i <;> simp [pow_two,hrn]
  change MvPolynomial.eval ![r^2,1,0]
    ((MvPolynomial.map (algebraMap ℝ ℂ)) (extraction P φ K))≠0
  rw [he,hhom.eval_smul]
  exact mul_ne_zero (pow_ne_zero _ hrn)
    (extraction_zero_marker_ne_zero P φ K hPs hP hP0 hφ0 hK r r⁻¹ hr
      (Schett.FunctionalPolarization.re_inv_pos r hr))

theorem actual_direct_boundary_ne_zero (a b : ℕ) (ha : 0<a)
    (hB : Schett.PhysicalParameters.oddCount a b 0=0) (r : ℂ) (hr : 0<r.re) :
    MvPolynomial.eval ![r^2,1,0] (complexifyMv (physicalF a b 0))≠0 := by
  rw [Schett.ZeroOddCountSource.physicalF_eq_extraction a b hB]
  apply extraction_square_specialization_ne_zero _ _ _ (originalSide_splits a)
    (Schett.MarkedSidePolynomial.originalF_splits a) (originalSide_roots_neg a)
    (Schett.MarkedSidePolynomial.originalF_roots_neg a ha) (originalSide_coeff_zero_pos a)
    (Schett.MarkedSidePolynomial.originalF_coeff_pos a 0 ha (Nat.zero_le _))
  · rw [originalSide_natDegree]
    omega
  · exact hr

end Schett.ZeroMarkerSource
