import Schett.ZeroOddCountContraction
import RealRooted.Mathlib.Algebra.MvPolynomial.Homogenize

/-! Polynomial Möbius transport of a homogeneous stable source. -/
namespace Schett.HomogeneousMobiusSource

open MvPolynomial Finset
open Schett.FiniteCoefficientFunctional Schett.ZeroOddCountContraction

noncomputable def a : MvPolynomial (Option Unit) ℂ := rho+z
noncomputable def b : MvPolynomial (Option Unit) ℂ := 1+rho*z
noncomputable def coordinates : Fin 3→MvPolynomial (Option Unit) ℂ :=
  ![a^2,b^2,C 2*z*N]
noncomputable def pullback (F : MvPolynomial (Fin 3) ℂ) : MvPolynomial (Option Unit) ℂ :=
  aeval coordinates F
noncomputable def seed (F : MvPolynomial (Fin 3) ℂ) : MvPolynomial (Option Unit) ℂ :=
  N*pullback F

theorem eval_pullback (F : MvPolynomial (Fin 3) ℂ) (r s : ℂ) :
    eval (fun i=>Option.elim i s (fun _=>r)) (pullback F)=
      eval ![(r+s)^2,(1+r*s)^2,2*s*((r+s)*(1+r*s))] F := by
  have he : (eval (fun i=>Option.elim i s (fun _=>r))).comp
      (aeval coordinates).toRingHom=
      eval ![(r+s)^2,(1+r*s)^2,2*s*((r+s)*(1+r*s))] := by
    apply MvPolynomial.ringHom_ext
    · intro c
      simp
    · intro i
      fin_cases i <;> simp [coordinates,a,b,N,rho,z]
  exact congrArg (fun φ=>φ F) he

theorem homogeneous_pullback_ne_zero (A : ℕ) (F : MvPolynomial (Fin 3) ℂ)
    (hhom : F.IsHomogeneous A) (hF : MvRightHalfPlaneStable F)
    (r s : ℂ) (hr : 0<r.re) (hs : 0<s.re) :
    eval ![(r+s)^2,(1+r*s)^2,2*s*((r+s)*(1+r*s))] F≠0 := by
  let aa := r+s
  let bb := 1+r*s
  have han : aa≠0 := by
    intro h
    have hp : 0<aa.re := by simpa [aa,Complex.add_re] using add_pos hr hs
    simpa [h] using hp
  have hbn : bb≠0 := one_add_mul_ne_zero r s hr hs
  have hratio : 0<(bb/aa).re := by
    simpa only [aa,bb,mul_comm] using
      Schett.FiniteDifferentialTransfer.positive_real_fraction r s hr (le_of_lt hs)
  have hratio' : 0<(aa/bb).re := by
    simpa only [inv_div] using Schett.FunctionalPolarization.re_inv_pos (bb/aa) hratio
  have hv : ∀i:Fin 3,0<(![aa/bb,bb/aa,2*s] i).re := by
    intro i
    fin_cases i
    · exact hratio'
    · exact hratio
    · simpa [Complex.mul_re] using mul_pos (by norm_num : (0:ℝ)<2) hs
  have he : ![aa^2,bb^2,2*s*(aa*bb)]=
      (fun i=>aa*bb*(![aa/bb,bb/aa,2*s] i)) := by
    funext i
    fin_cases i <;> dsimp <;> field_simp [han,hbn] <;> ring
  change eval ![aa^2,bb^2,2*s*(aa*bb)] F≠0
  rw [he,hhom.eval_smul]
  exact mul_ne_zero (pow_ne_zero _ (mul_ne_zero han hbn)) (hF _ hv)

theorem seed_stable (A : ℕ) (F : MvPolynomial (Fin 3) ℂ)
    (hhom : F.IsHomogeneous A) (hF : MvRightHalfPlaneStable F) :
    MvRightHalfPlaneStable (seed F) := by
  intro v hv
  rw [seed,map_mul]
  apply mul_ne_zero (N_stable v hv)
  have he : v=(fun i=>Option.elim i (v none) (fun _=>v (some ()))) := by
    funext i
    cases i with
    | none => rfl
    | some u => cases u; rfl
  rw [he,eval_pullback]
  exact homogeneous_pullback_ne_zero A F hhom hF _ _ (hv (some ())) (hv none)

theorem a_degree : a.degreeOf none≤1 :=
  (degreeOf_add_le _ _ _).trans (by simp [a,rho,z,degreeOf_X])

theorem b_degree : b.degreeOf none≤1 := by
  have hm : (rho*z).degreeOf none≤1 := (degreeOf_mul_le _ _ _).trans (by simp [rho,z,degreeOf_X])
  exact (degreeOf_add_le _ _ _).trans (max_le (by simp) hm)

theorem coordinates_degree (i : Fin 3) : (coordinates i).degreeOf none≤3 := by
  have ha := a_degree
  have hb := b_degree
  have hn := N_degree
  fin_cases i
  · exact (degreeOf_pow_le none a 2).trans (by omega : 2*a.degreeOf none≤3)
  · exact (degreeOf_pow_le none b 2).trans (by omega : 2*b.degreeOf none≤3)
  · have hz : (C (2:ℂ)*z).degreeOf none≤1 :=
      (degreeOf_mul_le _ _ _).trans (by simp [z])
    exact (degreeOf_mul_le none _ _).trans (by omega)

theorem aeval_homogeneous_degree_le {σ τ : Type*} [DecidableEq σ]
    (A d : ℕ) (F : MvPolynomial σ ℂ) (hhom : F.IsHomogeneous A)
    (g : σ→MvPolynomial τ ℂ) (j : τ) (hg : ∀i,(g i).degreeOf j≤d) :
    (aeval g F).degreeOf j≤d*A := by
  classical
  rw [F.as_sum]
  simp only [map_sum,MvPolynomial.aeval_monomial]
  apply (degreeOf_sum_le j _ _).trans
  apply Finset.sup_le
  intro m hm
  have hmd : ∑i∈m.support,m i=A := by
    simpa [Finsupp.degree] using (hhom.degree_eq_sum_deg_support hm).symm
  apply (degreeOf_mul_le j _ _).trans
  simp only [algebraMap_eq,degreeOf_C,zero_add]
  change (m.prod fun i k=>(g i)^k).degreeOf j≤d*A
  change (∏i∈m.support,(g i)^(m i)).degreeOf j≤d*A
  apply (degreeOf_prod_le j _ _).trans
  calc
    ∑i∈m.support,((g i)^(m i)).degreeOf j ≤ ∑i∈m.support,m i*d := by
      apply Finset.sum_le_sum
      intro i hi
      exact (degreeOf_pow_le j (g i) (m i)).trans (Nat.mul_le_mul_left _ (hg i))
    _ = d*A := by rw [← Finset.sum_mul,hmd]; exact Nat.mul_comm _ _

theorem seed_degree (A : ℕ) (F : MvPolynomial (Fin 3) ℂ)
    (hhom : F.IsHomogeneous A) : (seed F).degreeOf none≤3*A+2 := by
  have hp := aeval_homogeneous_degree_le A 3 F hhom coordinates none coordinates_degree
  have hn := N_degree
  change (N*aeval coordinates F).degreeOf none≤3*A+2
  exact (degreeOf_mul_le none _ _).trans (by omega)

theorem seed_contraction_stable_or_zero (A C : ℕ) (F : MvPolynomial (Fin 3) ℂ)
    (hhom : F.IsHomogeneous A) (hF : MvRightHalfPlaneStable F) :
    MvRightHalfPlaneStableOrZero (contraction A C (seed F)) := by
  apply contraction_stable_or_zero A C (seed F)
  · have hd := seed_degree A F hhom
    omega
  · exact seed_stable A F hhom hF

end Schett.HomogeneousMobiusSource
