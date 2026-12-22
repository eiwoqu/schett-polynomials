import Schett.ScalarThreeStateBridge
import Schett.KernelInitialPositive
import Schett.KernelPairs

/-! Remove the actual common monomial factor before applying the scalar bridge. -/
namespace Schett.FiniteKernelReduction

open Polynomial RealRooted
open Schett.KernelCoefficients Schett.KernelEuler Schett.KernelInitialPositive

/-- Iterated division by X. Coefficients are shifted without a choice of quotient. -/
noncomputable def strip {R : Type*} [CommRing R] : ℕ→R[X]→R[X]
  | 0, f=>f
  | r+1, f=>Polynomial.divX (strip r f)

@[simp] theorem coeff_strip {R : Type*} [CommRing R] (r : ℕ) (f : R[X]) (k : ℕ) :
    (strip r f).coeff k=f.coeff (k+r) := by
  induction r generalizing k with
  | zero => simp [strip]
  | succ r ih => simp [strip, coeff_divX, ih, Nat.add_comm, Nat.add_left_comm]

theorem X_pow_mul_strip {R : Type*} [CommRing R] (r : ℕ) (f : R[X])
    (hbelow : ∀ k<r, f.coeff k=0) : X^r*strip r f=f := by
  ext k
  rw [coeff_X_pow_mul', coeff_strip]
  by_cases hk : r≤k
  · simp [hk, Nat.sub_add_cancel hk]
  · simp [hk, hbelow k (by omega)]

theorem below_common_not_support (D n k : ℕ) (hk : k<D-n) :
    ¬coefficientSupport D n k := by
  unfold coefficientSupport
  omega

theorem common_factor_A (p D n : ℕ) {R : Type*} [CommRing R] :
    X^(D-n)*strip (D-n) (A (R:=R) p D n)=A p D n := by
  apply X_pow_mul_strip
  intro k hk
  simp [coeffA, kernelCoeff, below_common_not_support D n k hk]

theorem common_factor_B (p D n : ℕ) {R : Type*} [CommRing R] :
    X^(D-n)*strip (D-n) (B (R:=R) p D n)=B p D n :=
  common_factor_A (p+1) D n

theorem common_factor_C (p D n : ℕ) {R : Type*} [CommRing R] :
    X^(D-n)*strip (D-n) (Ckernel (R:=R) p D n)=Ckernel p D n := by
  apply X_pow_mul_strip
  intro k hk
  have hsupport : ¬coefficientSupport D (n-1) k := by
    unfold coefficientSupport
    omega
  simp [coeffC, kernelCoeff, hsupport]

theorem common_factor_a (p D n : ℕ) :
    X^(D-n)*strip (D-n) (a (R:=ℝ) p D n)=a p D n := by
  apply X_pow_mul_strip
  intro k hk
  simp [rotatedCoeffA, coeffA, kernelCoeff, below_common_not_support D n k hk]

theorem common_factor_b (p D n : ℕ) :
    X^(D-n)*strip (D-n) (b (R:=ℝ) p D n)=b p D n := by
  apply X_pow_mul_strip
  intro k hk
  simp [rotatedCoeffB, coeffB, kernelCoeff, below_common_not_support D n k hk]

theorem common_factor_c (p D n : ℕ) :
    X^(D-n)*strip (D-n) (c (R:=ℝ) p D n)=c p D n := by
  apply X_pow_mul_strip
  intro k hk
  have hsupport : ¬coefficientSupport D (n-1) k := by
    unfold coefficientSupport
    omega
  simp [rotatedCoeffC, coeffC, kernelCoeff, hsupport]

/-- The stripped delta has a strictly positive constant value for the actual
coefficients, including both possible parities when n>D. -/
theorem reduced_delta_zero_pos (p D n : ℕ) (hp : 1≤p) (hD : 1≤D) :
    0<(strip (D-n) (a (R:=ℝ) p D n)).eval 0*
      (strip (D-n) (b p D n)).eval 0+
      ((strip (D-n) (c p D n)).eval 0)^2 := by
  simp only [← coeff_zero_eq_eval_zero, coeff_strip, zero_add]
  by_cases hnd : n≤D
  · have h := lowest_rotated_coeff_product_pos p D n hp hD
    simp only [lowestDegree, ite_eq_left hnd] at h
    nlinarith [sq_nonneg ((c (R:=ℝ) p D n).coeff (D-n))]
  · have hr : D-n=0 := by omega
    rw [hr]
    by_cases he : (D+n)%2=0
    · have h := lowest_rotated_coeff_product_pos p D n hp hD
      simp only [lowestDegree, ite_eq_right hnd, he] at h
      nlinarith [sq_nonneg ((c (R:=ℝ) p D n).coeff 0)]
    · have he1 : (D+n)%2=1 := by omega
      have hlow : 0<lowestDegree D n := by simp [lowestDegree, hnd, he1]
      have hab := rotated_coeff_below_lowest_zero p D n 0 hlow
      rw [hab.1, hab.2, zero_mul, zero_add]
      have hn0 : n≠0 := by omega
      have hs : coefficientSupport D (n-1) 0 := by
        unfold coefficientSupport
        omega
      have hc := kernelCoeff_pos_on_support (p+1) D (n-1) 0 (by omega) hs
      have hsign : cRotationSign D n 0≠0 := by
        unfold cRotationSign
        exact pow_ne_zero _ (by decide)
      have hci : rotatedCoeffC p D n 0≠0 := by
        simp only [rotatedCoeffC, coeffC, ite_eq_right hn0]
        exact mul_ne_zero hsign (ne_of_gt hc)
      have hcr : (c (R:=ℝ) p D n).coeff 0≠0 := by
        rw [coeff_c]
        exact_mod_cast hci
      exact sq_pos_of_ne_zero hcr

/-- A common coefficient parity survives stripping any power of X. -/
theorem eval_neg_strip_of_phase (f : ℝ[X]) (e r : ℕ)
    (hphase : ∀ k, f.coeff k≠0→∃ j, e=k+2*j) (x : ℝ) :
    (strip r f).eval (-x)=(-1 : ℝ)^(e-r)*(strip r f).eval x := by
  simp only [Polynomial.eval_eq_sum_range, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k hk
  by_cases hcoeff : (strip r f).coeff k=0
  · simp [hcoeff]
  · obtain ⟨j, hj⟩ := hphase (k+r) (by simpa using hcoeff)
    have her : e-r=k+2*j := by omega
    have hsign : (-1 : ℝ)^(e-r)=(-1)^k := by
      rw [her, pow_add, pow_mul]
      simp
    rw [show (-x)^k=(-1 : ℝ)^k*x^k by simpa only [neg_one_mul] using (mul_pow (-1 : ℝ) x k), ← hsign]
    ring

theorem a_coefficient_phase (p D n k : ℕ) :
    (a (R:=ℝ) p D n).coeff k≠0→∃ j, rotationDegree D n=k+2*j := by
  intro hk
  have hs : coefficientSupport D n k := by
    by_contra hs
    apply hk
    simp [rotatedCoeffA, coeffA, kernelCoeff, hs]
  exact ⟨_, support_rotation_equation D n k hs⟩

theorem b_coefficient_phase (p D n k : ℕ) :
    (b (R:=ℝ) p D n).coeff k≠0→∃ j, rotationDegree D n=k+2*j := by
  exact a_coefficient_phase (p+1) D n k

theorem c_coefficient_phase (p D n k : ℕ) (hD : 1≤D) (hn : n≠0) :
    (c (R:=ℝ) p D n).coeff k≠0→∃ j, rotationDegree D n+1=k+2*j := by
  intro hk
  have hs : coefficientSupport D (n-1) k := by
    by_contra hs
    apply hk
    simp [rotatedCoeffC, coeffC, kernelCoeff, hn, hs]
  exact ⟨_, support_c_rotation_equation D n k hD hn hs⟩

theorem sign_square (k : ℕ) : ((-1 : ℝ)^k)^2=1 := by
  rw [← pow_mul, Nat.mul_comm, pow_mul]
  simp

theorem reduced_delta_even (p D n : ℕ) (hD : 1≤D) (hn : n≠0) (x : ℝ) :
    (strip (D-n) (a (R:=ℝ) p D n)).eval (-x)*
      (strip (D-n) (b p D n)).eval (-x)+
      ((strip (D-n) (c p D n)).eval (-x))^2 =
    (strip (D-n) (a p D n)).eval x*(strip (D-n) (b p D n)).eval x+
      ((strip (D-n) (c p D n)).eval x)^2 := by
  rw [eval_neg_strip_of_phase _ _ _ (a_coefficient_phase p D n),
    eval_neg_strip_of_phase _ _ _ (b_coefficient_phase p D n),
    eval_neg_strip_of_phase _ _ _ (fun k=>c_coefficient_phase p D n k hD hn)]
  calc
    _ = ((-1 : ℝ)^(rotationDegree D n-(D-n)))^2 *
        ((strip (D-n) (a p D n)).eval x*(strip (D-n) (b p D n)).eval x)+
        ((-1 : ℝ)^(rotationDegree D n+1-(D-n)))^2 *
          ((strip (D-n) (c p D n)).eval x)^2 := by ring
    _ = _ := by rw [sign_square, sign_square]; ring

theorem delta_factor (p D n : ℕ) (x : ℝ) :
    (a (R:=ℝ) p D n).eval x*(b p D n).eval x+((c p D n).eval x)^2 =
      x^(2*(D-n))*((strip (D-n) (a p D n)).eval x*(strip (D-n) (b p D n)).eval x+
        ((strip (D-n) (c p D n)).eval x)^2) := by
  conv_lhs => rw [← common_factor_a p D n, ← common_factor_b p D n, ← common_factor_c p D n]
  simp only [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X]
  rw [show x^(2*(D-n))=(x^(D-n))^2 by rw [Nat.mul_comm, pow_mul]]
  ring

/-- Only the actual positive-axis delta premise remains. The common boundary
factor and the value at zero are entirely discharged from the coefficients. -/
theorem reduced_delta_pos (p D n : ℕ) (hp : 1≤p) (hD : 1≤D) (hn : n≠0)
    (hpositive : ∀ x : ℝ, 0<x→0<(a (R:=ℝ) p D n).eval x*(b p D n).eval x+
      ((c p D n).eval x)^2) (x : ℝ) :
    0<(strip (D-n) (a (R:=ℝ) p D n)).eval x*(strip (D-n) (b p D n)).eval x+
      ((strip (D-n) (c p D n)).eval x)^2 := by
  have hpos (y : ℝ) (hy : 0<y) :
      0<(strip (D-n) (a (R:=ℝ) p D n)).eval y*(strip (D-n) (b p D n)).eval y+
        ((strip (D-n) (c p D n)).eval y)^2 := by
    have h := hpositive y hy
    rw [delta_factor] at h
    exact pos_of_mul_pos_right h (pow_nonneg hy.le _)
  rcases lt_trichotomy x 0 with hx | hx | hx
  · rw [← reduced_delta_even p D n hD hn x]
    exact hpos (-x) (by linarith)
  · subst x
    exact reduced_delta_zero_pos p D n hp hD
  · exact hpos x hx

@[simp] theorem strip_neg {R : Type*} [CommRing R] (r : ℕ) (f : R[X]) :
    strip r (-f)=-(strip r f) := by ext k; simp

/-- Strip the phase coefficientwise, so the reduced boundary identity remains
valid at zero itself; no cancellation at a zero point is used. -/
theorem strip_boundary_phase (f : ℂ[X]) (g : ℝ[X]) (e r : ℕ)
    (hphase : ∀ d, Complex.I^e*((g.coeff d : ℝ) : ℂ)=Complex.I^d*f.coeff d)
    (x : ℝ) :
    (strip r f).eval (x*Complex.I)=
      (Complex.I^e/Complex.I^r)*(((strip r g).eval x : ℝ) : ℂ) := by
  have hpoly : (strip r f).comp (C Complex.I*X)=
      C (Complex.I^e/Complex.I^r)*complexify (strip r g) := by
    ext k
    simp only [comp_C_mul_X_coeff, coeff_C_mul, complexify, coeff_map, coeff_strip]
    rw [div_mul_eq_mul_div]
    apply (eq_div_iff (pow_ne_zero _ Complex.I_ne_zero)).mpr
    calc
      (f.coeff (k+r)*Complex.I^k)*Complex.I^r=Complex.I^(k+r)*f.coeff (k+r) := by
        rw [pow_add]
        ring
      _=Complex.I^e*((g.coeff (k+r) : ℝ) : ℂ) := (hphase (k+r)).symm
  have heval := congrArg (fun P : ℂ[X]=>P.eval (x : ℂ)) hpoly
  simp only [Polynomial.eval_comp, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X] at heval
  have hg : (complexify (strip r g)).eval (x : ℂ)=(((strip r g).eval x : ℝ) : ℂ) := by
    simpa [complexify] using Polynomial.eval_map_apply (f:=Complex.ofRealHom) (p:=strip r g) x
  rw [hg, mul_comm Complex.I (x : ℂ)] at heval
  exact heval

theorem reduced_boundary_A (p D n : ℕ) (x : ℝ) :
    (strip (D-n) (A (R:=ℂ) p D n)).eval (x*Complex.I)=
      (Complex.I^(rotationDegree D n)/Complex.I^(D-n))*
        (((strip (D-n) (a (R:=ℝ) p D n)).eval x : ℝ) : ℂ) := by
  apply strip_boundary_phase
  intro d
  rw [coeff_a, coeff_A]
  push_cast
  simpa only [mul_comm] using rotatedCoeffA_phase Complex.I (by simp) p D n d

theorem reduced_boundary_B (p D n : ℕ) (x : ℝ) :
    (strip (D-n) (B (R:=ℂ) p D n)).eval (x*Complex.I)=
      (Complex.I^(rotationDegree D n)/Complex.I^(D-n))*
        (((strip (D-n) (b (R:=ℝ) p D n)).eval x : ℝ) : ℂ) := by
  exact reduced_boundary_A (p+1) D n x

theorem reduced_boundary_C (p D n : ℕ) (hD : 1≤D) (x : ℝ) :
    (strip (D-n) (Ckernel (R:=ℂ) p D n)).eval (x*Complex.I)=
      (Complex.I^(rotationDegree D n)/Complex.I^(D-n))*Complex.I*
        (((-(strip (D-n) (c (R:=ℝ) p D n)).eval x) : ℝ) : ℂ) := by
  have h := strip_boundary_phase (Ckernel (R:=ℂ) p D n) (-(c (R:=ℝ) p D n))
    (rotationDegree D n+1) (D-n) (by
      intro d
      rw [coeff_neg, coeff_c, coeff_Ckernel]
      push_cast
      have hp := rotatedCoeffC_phase Complex.I (by simp) p D n d hD
      linear_combination -hp) x
  simpa only [strip_neg, Polynomial.eval_neg, Complex.ofReal_neg, pow_succ,
    mul_div_assoc, div_mul_eq_mul_div] using h

/-- The actual top coefficient is present for every positive weight. -/
theorem A_natDegree (p D n : ℕ) (hp : 1≤p) (hD : 1≤D) :
    (A (R:=ℂ) p D n).natDegree=rotationDegree D n := by
  have hle : (A (R:=ℂ) p D n).natDegree≤rotationDegree D n := by
    apply natDegree_le_of_degree_le
    apply (degree_le_iff_coeff_zero _ _).mpr
    intro k hk
    have hlt : rotationDegree D n<k := by exact_mod_cast hk
    have hsupport : ¬coefficientSupport D n k := by
      intro hs
      have heq := support_rotation_equation D n k hs
      omega
    simp [coeffA, kernelCoeff, hsupport]
  have hs : coefficientSupport D n (rotationDegree D n) := by
    unfold coefficientSupport rotationDegree
    omega
  have hc := kernelCoeff_pos_on_support p D n (rotationDegree D n) hp hs
  have hcoeff : (A (R:=ℂ) p D n).coeff (rotationDegree D n)≠0 := by
    rw [coeff_A]
    exact_mod_cast (ne_of_gt hc)
  exact natDegree_eq_of_le_of_coeff_ne_zero hle hcoeff

theorem B_natDegree (p D n : ℕ) (hD : 1≤D) :
    (B (R:=ℂ) p D n).natDegree=rotationDegree D n :=
  A_natDegree (p+1) D n (by omega) hD

theorem C_natDegree (p D n : ℕ) (hD : 1≤D) (hn : n≠0) :
    (Ckernel (R:=ℂ) p D n).natDegree=rotationDegree D (n-1) := by
  rw [show n=(n-1)+1 by omega, Schett.KernelPairs.Ckernel_succ]
  simpa only [Nat.add_sub_cancel] using A_natDegree (p+1) D (n-1) (by omega) hD

/-- A same-degree pair with an opposite-degree lower term always has a finite
mixed-quotient limit; no sign restriction on that limit is introduced. -/
theorem mixed_quotient_tendsto_exists (A B C : ℂ[X])
    (hAB : A.natDegree=B.natDegree) (hAC : A.natDegree≠C.natDegree)
    (t : ℂ) (ht : t≠0) : ∃ l : ℂ,
    Filter.Tendsto (fun z=>(t*A.eval z+C.eval z)/(B.eval z+t*C.eval z))
      (Bornology.cobounded ℂ) (nhds l) := by
  let N := Polynomial.C t*A+C
  let Q := B+Polynomial.C t*C
  have hAt : (Polynomial.C t*A).natDegree=A.natDegree := natDegree_C_mul ht
  have hCt : (Polynomial.C t*C).natDegree=C.natDegree := natDegree_C_mul ht
  have hdegree : N.natDegree=Q.natDegree := by
    rcases lt_or_gt_of_ne hAC with hlt | hgt
    · have hN : N.natDegree=C.natDegree :=
        natDegree_add_eq_right_of_natDegree_lt (by simpa only [hAt] using hlt)
      have hQ : Q.natDegree=(Polynomial.C t*C).natDegree :=
        natDegree_add_eq_right_of_natDegree_lt (by simpa only [hCt, ← hAB] using hlt)
      exact hN.trans (hQ.trans hCt).symm
    · have hN : N.natDegree=(Polynomial.C t*A).natDegree :=
        natDegree_add_eq_left_of_natDegree_lt (by simpa only [hAt] using hgt)
      have hQ : Q.natDegree=B.natDegree :=
        natDegree_add_eq_left_of_natDegree_lt (by simpa only [hCt, ← hAB] using hgt)
      exact (hN.trans hAt).trans (hQ.trans hAB.symm).symm
  refine ⟨N.leadingCoeff/Q.leadingCoeff, ?_⟩
  simpa only [N, Q, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C] using
    Schett.ScalarThreeStateBridge.polynomial_ratio_tendsto N Q hdegree

theorem eval_A_factor (p D n : ℕ) (z : ℂ) :
    (A (R:=ℂ) p D n).eval z=z^(D-n)*(strip (D-n) (A p D n)).eval z := by
  simpa only [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X] using
    (congrArg (fun P : ℂ[X]=>P.eval z) (common_factor_A (R:=ℂ) p D n)).symm

theorem eval_B_factor (p D n : ℕ) (z : ℂ) :
    (B (R:=ℂ) p D n).eval z=z^(D-n)*(strip (D-n) (B p D n)).eval z :=
  eval_A_factor (p+1) D n z

theorem eval_C_factor (p D n : ℕ) (z : ℂ) :
    (Ckernel (R:=ℂ) p D n).eval z=z^(D-n)*(strip (D-n) (Ckernel p D n)).eval z := by
  simpa only [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X] using
    (congrArg (fun P : ℂ[X]=>P.eval z) (common_factor_C (R:=ℂ) p D n)).symm

theorem reduced_mixed_ratio_eq (p D n : ℕ) (t z : ℂ) (hz : z≠0) :
    (t*(strip (D-n) (A (R:=ℂ) p D n)).eval z+(strip (D-n) (Ckernel p D n)).eval z)/
      ((strip (D-n) (B p D n)).eval z+t*(strip (D-n) (Ckernel p D n)).eval z)=
    (t*(A p D n).eval z+(Ckernel p D n).eval z)/
      ((B p D n).eval z+t*(Ckernel p D n).eval z) := by
  rw [eval_A_factor, eval_B_factor, eval_C_factor]
  symm
  calc
    _ = (z^(D-n)*(t*(strip (D-n) (A p D n)).eval z+(strip (D-n) (Ckernel p D n)).eval z))/
        (z^(D-n)*((strip (D-n) (B p D n)).eval z+t*(strip (D-n) (Ckernel p D n)).eval z)) := by
      congr 1 <;> ring
    _ = _ := mul_div_mul_left _ _ (pow_ne_zero _ hz)

/-- Actual finite quotient existence, with common factor removed and no
additional infinity or pole hypothesis. -/
theorem reduced_quotient_tendsto_exists (p D n : ℕ) (hp : 1≤p) (hD : 1≤D)
    (hn : n≠0) (t : ℂ) (ht : 0<t.re) : ∃ l : ℂ,
    Filter.Tendsto (fun z=>(t*(strip (D-n) (A (R:=ℂ) p D n)).eval z+
      (strip (D-n) (Ckernel p D n)).eval z)/
      ((strip (D-n) (B p D n)).eval z+t*(strip (D-n) (Ckernel p D n)).eval z))
      (Bornology.cobounded ℂ) (nhds l) := by
  have ht0 : t≠0 := by intro h; simp [h] at ht
  have hAB : (A (R:=ℂ) p D n).natDegree=(B (R:=ℂ) p D n).natDegree := by
    rw [A_natDegree p D n hp hD, B_natDegree p D n hD]
  have hAC : (A (R:=ℂ) p D n).natDegree≠(Ckernel (R:=ℂ) p D n).natDegree := by
    rw [A_natDegree p D n hp hD, C_natDegree p D n hD hn]
    unfold rotationDegree
    omega
  obtain ⟨l, hl⟩ := mixed_quotient_tendsto_exists (A p D n) (B p D n) (Ckernel p D n) hAB hAC t ht0
  refine ⟨l, hl.congr' ?_⟩
  have hz : ∀ᶠ z : ℂ in Bornology.cobounded ℂ, z∉({0} : Set ℂ) := Bornology.isBounded_singleton
  filter_upwards [hz] with z hz
  exact (reduced_mixed_ratio_eq p D n t z (by simpa using hz)).symm

theorem reduced_C_stable (p D n : ℕ) (hD : 0<D) (hbound : D≤2*p) (hn : n≠0) :
    IsRightHalfPlaneStable (strip (D-n) (Ckernel (R:=ℂ) p D n)) := by
  have hfull : IsRightHalfPlaneStable (Ckernel (R:=ℂ) p D n) := by
    rw [show n=(n-1)+1 by omega, Schett.KernelPairs.Ckernel_succ]
    exact Schett.FiniteKernelTransfer.kernel_stable (p+1) D (n-1) hD (by omega)
  intro z hz hzero
  apply hfull z hz
  rw [eval_C_factor, hzero, mul_zero]

theorem reduced_BC_ratio_re_pos (p D n : ℕ) (hD : 0<D) (hbound : D≤2*p)
    (hn : n≠0) (z : ℂ) (hz : 0<z.re) :
    0<((strip (D-n) (B (R:=ℂ) p D n)).eval z/
      (strip (D-n) (Ckernel p D n)).eval z).re := by
  have hz0 : z≠0 := by intro h; simp [h] at hz
  have hr := (Schett.KernelPairs.actual_ratios_re_pos p D (n-1) hD hbound z hz).2
  have hr' : 0<((B (R:=ℂ) p D n).eval z/(Ckernel p D n).eval z).re := by
    simpa only [Nat.sub_add_cancel (show 1≤n by omega)] using hr
  rw [eval_B_factor, eval_C_factor, mul_div_mul_left _ _ (pow_ne_zero _ hz0)] at hr'
  exact hr'

/-- Conditional only on positivity of the actual rotated delta for x>0.
All monomial cancellation, boundary-zero, parity, ratio and infinity facts
are proved from the original finite-kernel coefficients. -/
theorem finite_threeState_stable_of_delta_pos (p D n : ℕ)
    (hp : 1≤p) (hD : 1≤D) (hbound : D≤2*p) (hn : n≠0)
    (hpositive : ∀ x : ℝ, 0<x→0<(a (R:=ℝ) p D n).eval x*(b p D n).eval x+
      ((c p D n).eval x)^2) :
    ∀ z t u : ℂ, 0<z.re→0<t.re→0<u.re→
      t*(A (R:=ℂ) p D n).eval z+(Ckernel p D n).eval z+
        u*((B p D n).eval z+t*(Ckernel p D n).eval z)≠0 := by
  let ω : ℂ := Complex.I^(rotationDegree D n)/Complex.I^(D-n)
  have hω : ω≠0 := div_ne_zero (pow_ne_zero _ Complex.I_ne_zero) (pow_ne_zero _ Complex.I_ne_zero)
  have hδ : ∀ x : ℝ, 0<(strip (D-n) (a (R:=ℝ) p D n)).eval x*
      (strip (D-n) (b p D n)).eval x+(-(strip (D-n) (c p D n)).eval x)^2 := by
    intro x
    simpa only [neg_sq] using reduced_delta_pos p D n hp hD hn hpositive x
  have hred := Schett.ScalarThreeStateBridge.threeState_stable_of_strict_delta
    (strip (D-n) (A (R:=ℂ) p D n)) (strip (D-n) (B p D n)) (strip (D-n) (Ckernel p D n))
    (fun x=>(strip (D-n) (a (R:=ℝ) p D n)).eval x)
    (fun x=>(strip (D-n) (b p D n)).eval x)
    (fun x=>-(strip (D-n) (c p D n)).eval x) ω hω
    (reduced_boundary_A p D n) (reduced_boundary_B p D n) (reduced_boundary_C p D n hD)
    hδ (reduced_C_stable p D n hD hbound hn) (reduced_BC_ratio_re_pos p D n hD hbound hn)
    (reduced_quotient_tendsto_exists p D n hp hD hn)
  intro z t u hz ht hu
  have hz0 : z≠0 := by intro h; simp [h] at hz
  have hs := hred z t u hz ht hu
  rw [eval_A_factor, eval_B_factor, eval_C_factor]
  have heq : t*(z^(D-n)*(strip (D-n) (A (R:=ℂ) p D n)).eval z)+
      z^(D-n)*(strip (D-n) (Ckernel p D n)).eval z+
      u*(z^(D-n)*(strip (D-n) (B p D n)).eval z+
        t*(z^(D-n)*(strip (D-n) (Ckernel p D n)).eval z))=
      z^(D-n)*(t*(strip (D-n) (A p D n)).eval z+(strip (D-n) (Ckernel p D n)).eval z+
        u*((strip (D-n) (B p D n)).eval z+t*(strip (D-n) (Ckernel p D n)).eval z)) := by ring
  rw [heq]
  exact mul_ne_zero (pow_ne_zero _ hz0) hs

/-- Extraction index zero is direct: the actual kernel is z^D*(t+u). -/
theorem finite_zero_threeState_stable (p D : ℕ) :
    ∀ z t u : ℂ, 0<z.re→0<t.re→0<u.re→
      t*(A (R:=ℂ) p D 0).eval z+(Ckernel p D 0).eval z+
        u*((B p D 0).eval z+t*(Ckernel p D 0).eval z)≠0 := by
  intro z t u hz ht hu
  have hB : B (R:=ℂ) p D 0=X^D := Schett.KernelIndexRecurrence.kernel_zero (p+1) D
  have hC : Ckernel (R:=ℂ) p D 0=0 := by ext k; simp [coeffC]
  rw [Schett.KernelIndexRecurrence.kernel_zero, hB, hC]
  simp only [Polynomial.eval_zero, Polynomial.eval_pow, Polynomial.eval_X,
    mul_zero, add_zero]
  rw [← add_mul]
  have hz0 : z≠0 := by intro h; simp [h] at hz
  have htu : t+u≠0 := by
    intro h
    have hr := congrArg Complex.re h
    simp only [Complex.add_re, Complex.zero_re] at hr
    linarith
  exact mul_ne_zero htu (pow_ne_zero _ hz0)

/-- Public finite-kernel bridge for every extraction index. Apart from the
actual positive-axis delta premise, only the numerical degree bound is required. -/
theorem finite_threeState_stable (p D n : ℕ) (hD : 0<D) (hbound : D≤2*p)
    (hpositive : ∀ x : ℝ, 0<x→0<(a (R:=ℝ) p D n).eval x*(b p D n).eval x+
      ((c p D n).eval x)^2) :
    ∀ z t u : ℂ, 0<z.re→0<t.re→0<u.re→
      t*(A (R:=ℂ) p D n).eval z+(Ckernel p D n).eval z+
        u*((B p D n).eval z+t*(Ckernel p D n).eval z)≠0 := by
  by_cases hn : n=0
  · subst n
    exact finite_zero_threeState_stable p D
  · exact finite_threeState_stable_of_delta_pos p D n (by omega) hD hbound hn hpositive

end Schett.FiniteKernelReduction
