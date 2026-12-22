import Schett.ScalarThreeStateBridge
import Schett.MeixnerPositiveRatios

/-! Actual joint stability of the Meixner mother three-state kernel. -/
namespace Schett.ActualMotherKernel

open Polynomial RealRooted Filter Bornology
open scoped Topology
open Schett.MeixnerRecurrence Schett.MeixnerSpectral
open Schett.ScalarThreeStateBridge

/-- The positive-sign recurrence has a proved ring-generic Favard certificate. -/
theorem R_favard (q : ℝ) : SatisfiesFavardRecurrence (R q) (fun _=>0)
    (fun k=>-((k : ℂ)*((k : ℂ)+(q : ℂ)-1))) := by
  refine ⟨R_zero q, ?_, ?_⟩
  · simp
  · intro k
    rw [R_add_two]
    simp only [Polynomial.C_0, sub_zero, map_neg, neg_mul, sub_neg_eq_add]
    push_cast
    ring_nf

theorem R_monic (q : ℝ) (n : ℕ) : (R q n).Monic := (R_favard q).monic n

theorem R_natDegree (q : ℝ) (n : ℕ) : (R q n).natDegree=n :=
  (R_favard q).natDegree_eq n

/-- Boundary rotation with argument -x avoids any unproved parity convention. -/
theorem R_boundary (q : ℝ) (n : ℕ) (x : ℝ) :
    (R q n).eval (x*Complex.I)=(-Complex.I)^n*(((P q n).eval (-x) : ℝ) : ℂ) := by
  rw [eval_rotation]
  have heq : Complex.I*((x : ℂ)*Complex.I)=((-x : ℝ) : ℂ) := by
    calc
      _ = (x : ℂ)*(Complex.I*Complex.I) := by ring_nf
      _ = _ := by simp
  rw [heq]
  congr 1
  simpa [complexify] using Polynomial.eval_map_apply (f:=Complex.ofRealHom) (p:=P q n) (-x)

/-- Exact finite limit t of the mother scalar quotient at complex infinity. -/
theorem mother_quotient_tendsto (q : ℝ) (n : ℕ) (hn : 1≤n)
    (t : ℂ) (ht : 0<t.re) :
    Tendsto (fun z=>(t*(R q n).eval z+(n : ℂ)*(R (q+2) (n-1)).eval z)/
      ((R (q+2) n).eval z+t*((n : ℂ)*(R (q+2) (n-1)).eval z)))
      (cobounded ℂ) (𝓝 t) := by
  let Cn : ℂ[X] := C (n : ℂ)*R (q+2) (n-1)
  let N : ℂ[X] := C t*R q n+Cn
  let D : ℂ[X] := R (q+2) n+C t*Cn
  have ht0 : t≠0 := by intro h; simp [h] at ht
  have hlow : Cn.natDegree<n := by
    calc
      Cn.natDegree ≤ (R (q+2) (n-1)).natDegree := natDegree_C_mul_le _ _
      _ = n-1 := R_natDegree _ _
      _ < n := by omega
  have hlowt : (C t*Cn).natDegree<n :=
    (natDegree_C_mul_le _ _).trans_lt hlow
  have hNhigh : (C t*R q n).natDegree=n := by
    rw [natDegree_C_mul ht0, R_natDegree]
  have hNdegree : N.natDegree=n := by
    exact (natDegree_add_eq_left_of_natDegree_lt (by simpa only [hNhigh] using hlow)).trans hNhigh
  have hDdegree : D.natDegree=n := by
    exact (natDegree_add_eq_left_of_natDegree_lt (by simpa only [R_natDegree] using hlowt)).trans (R_natDegree _ _)
  have hNlead : N.leadingCoeff=t := by
    rw [show N=C t*R q n+Cn from rfl,
      leadingCoeff_add_of_degree_lt' (degree_lt_degree (by simpa only [hNhigh] using hlow))]
    simp only [leadingCoeff_mul, leadingCoeff_C, (R_monic q n).leadingCoeff, mul_one]
  have hDlead : D.leadingCoeff=1 := by
    rw [show D=R (q+2) n+C t*Cn from rfl,
      leadingCoeff_add_of_degree_lt' (degree_lt_degree (by simpa only [R_natDegree] using hlowt))]
    exact (R_monic _ _).leadingCoeff
  have h := polynomial_ratio_tendsto N D (hNdegree.trans hDdegree.symm)
  rw [hNlead, hDlead, div_one] at h
  simpa only [N, D, Cn, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C] using h

/-- Actual mother stability, with all boundary, ratio and infinity hypotheses
proved for the independently defined recurrence. -/
theorem mother_threeState_stable (q : ℝ) (n : ℕ) (hn : 2≤n)
    (hq : (n : ℝ)-1≤q) :
    ∀ z t u : ℂ, 0<z.re→0<t.re→0<u.re→
      t*(R q n).eval z+(n : ℂ)*(R (q+2) (n-1)).eval z+
        u*((R (q+2) n).eval z+t*((n : ℂ)*(R (q+2) (n-1)).eval z))≠0 := by
  have hn1 : 1≤n := by omega
  have hnR : (2 : ℝ)≤(n : ℝ) := by exact_mod_cast hn
  have hq2 : 0≤q+2 := by linarith
  have hn0 : (n : ℂ)≠0 := by exact_mod_cast (show n≠0 by omega)
  have hphase : (-Complex.I)^n*Complex.I=(-Complex.I)^(n-1) := by
    rw [show n=(n-1)+1 by omega, pow_succ, mul_assoc]
    simp
  have hCrot : ∀ x : ℝ, (C (n : ℂ)*R (q+2) (n-1)).eval (x*Complex.I)=
      (-Complex.I)^n*Complex.I*((((n : ℝ)*(P (q+2) (n-1)).eval (-x)) : ℝ) : ℂ) := by
    intro x
    rw [Polynomial.eval_mul, Polynomial.eval_C, R_boundary]
    push_cast
    rw [hphase]
    ring_nf
  have hCstab : ∀ z : ℂ, 0<z.re→(C (n : ℂ)*R (q+2) (n-1)).eval z≠0 := by
    intro z hz
    simp only [Polynomial.eval_mul, Polynomial.eval_C]
    exact mul_ne_zero hn0 (spectral_stable (q+2) hq2 (n-1) z hz)
  have hBpos : ∀ z : ℂ, 0<z.re→
      0<((R (q+2) n).eval z/(C (n : ℂ)*R (q+2) (n-1)).eval z).re := by
    intro z hz
    have hr := Schett.MeixnerPositiveRatios.adjacent_scaled_ratio_re_pos
      (q+2) hq2 (n-1) z hz
    simpa only [Nat.sub_add_cancel hn1, Polynomial.eval_mul, Polynomial.eval_C] using hr
  have hinf : ∀ t : ℂ, 0<t.re→∃ l : ℂ,
      Tendsto (fun z=>(t*(R q n).eval z+(C (n : ℂ)*R (q+2) (n-1)).eval z)/
        ((R (q+2) n).eval z+t*(C (n : ℂ)*R (q+2) (n-1)).eval z))
        (cobounded ℂ) (𝓝 l) := by
    intro t ht
    exact ⟨t, by simpa only [Polynomial.eval_mul, Polynomial.eval_C] using
      mother_quotient_tendsto q n hn1 t ht⟩
  simpa only [Polynomial.eval_mul, Polynomial.eval_C] using
    threeState_stable_of_strict_delta (R q n) (R (q+2) n)
      (C (n : ℂ)*R (q+2) (n-1))
      (fun x=>(P q n).eval (-x)) (fun x=>(P (q+2) n).eval (-x))
      (fun x=>(n : ℝ)*(P (q+2) (n-1)).eval (-x)) ((-Complex.I)^n)
      (pow_ne_zero _ (neg_ne_zero.mpr Complex.I_ne_zero))
      (R_boundary q n) (R_boundary (q+2) n) hCrot
      (fun x=>Schett.MeixnerMotherTuran.actual_turan_pos q n hn hq (-x))
      hCstab hBpos hinf

end Schett.ActualMotherKernel
