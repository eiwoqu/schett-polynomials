import Schett.SidePolynomials
import Schett.PhysicalParameters
import Schett.KernelEuler
import RealRooted.SameDegreeDerivative
import RealRooted.Hadamard.SchurSzegoSigns
import RealRooted.Basic.Coefficients

/-! The actual derivative/Euler side source and its finite binomial marking.
Definitions retain the original degree-A side polynomial before marking. -/
namespace Schett.MarkedSidePolynomial

open Polynomial RealRooted Schett.SidePolynomials

noncomputable def evenF (A : Nat) : ℝ[X] :=
  Polynomial.C ((A : ℝ)⁻¹)*(evenSide A).derivative

noncomputable def oddF (A : Nat) : ℝ[X] :=
  Polynomial.C ((2*(A : ℝ)+1)⁻¹)*
    (oddSide A+Polynomial.C 2*(X*(oddSide A).derivative))

 theorem coeff_pos_of_monic_negative {f : ℝ[X]} (hm : f.Monic) (hs : f.Splits)
    (hneg : ∀x, f.IsRoot x → x < 0) {j : Nat} (hj : j ≤ f.natDegree) :
    0 < f.coeff j := by
  have h := leadingCoeff_mul_coeff_pos_of_roots_neg hs hm.ne_zero
    (fun x hx => hneg x ((Polynomial.mem_roots hm.ne_zero).mp hx)) hj
  simpa only [hm.leadingCoeff, one_mul] using h

 theorem evenF_splits (A : Nat) : (evenF A).Splits :=
  (Polynomial.Splits.C _).mul (evenSide_splits A).derivative

 theorem evenF_natDegree (A : Nat) (hA : 1 ≤ A) : (evenF A).natDegree=A-1 := by
  have hne : (A : ℝ)≠0 := by exact_mod_cast (show A≠0 by omega)
  rw [evenF, Polynomial.natDegree_C_mul (inv_ne_zero hne),
    Polynomial.natDegree_derivative, evenSide_natDegree]

 theorem evenF_monic (A : Nat) (hA : 1 ≤ A) : (evenF A).Monic := by
  have hne : (A : ℝ)≠0 := by exact_mod_cast (show A≠0 by omega)
  rw [Polynomial.Monic.def, evenF, Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C,
    Polynomial.leadingCoeff_derivative, (evenSide_monic A hA).leadingCoeff,
    evenSide_natDegree, one_mul, inv_mul_cancel₀ hne]

 theorem evenF_roots_neg (A : Nat) (hA : 1 ≤ A) (x : ℝ) (hx : (evenF A).IsRoot x) :
    x < 0 := by
  have hne : (A : ℝ)≠0 := by exact_mod_cast (show A≠0 by omega)
  have hdroot : ((evenSide A).derivative).IsRoot x := by
    simpa only [evenF, Polynomial.IsRoot.def, Polynomial.eval_mul, Polynomial.eval_C,
      mul_eq_zero, inv_eq_zero, hne, false_or] using hx
  rcases eq_or_lt_of_le hA with heq | hlt
  · subst A
    simp [evenSide_one, Polynomial.IsRoot.def] at hdroot
  · have hdne : (evenSide A).derivative≠0 := by
      rw [Polynomial.derivative_ne_zero, evenSide_natDegree]
      omega
    exact roots_derivative_lt_of_roots_lt (evenSide_splits A)
      (by rw [evenSide_natDegree]; omega)
      (fun r hr => evenSide_roots_neg A r ((Polynomial.mem_roots (evenSide_monic A hA).ne_zero).mp hr))
      x ((Polynomial.mem_roots hdne).mpr hdroot)

 theorem oddF_coeff (A j : Nat) :
    (oddF A).coeff j=(2*(A : ℝ)+1)⁻¹*(1+2*(j : ℝ))*(oddSide A).coeff j := by
  simp only [oddF, Polynomial.coeff_C_mul, Polynomial.coeff_add,
    Schett.KernelEuler.coeff_X_derivative]
  ring

 theorem oddSide_coeff_pos (A j : Nat) (hj : j ≤ A) : 0 < (oddSide A).coeff j := by
  apply coeff_pos_of_monic_negative (oddSide_monic A) (oddSide_splits A)
    (oddSide_roots_neg A)
  simpa only [oddSide_natDegree] using hj

 theorem oddF_coeff_pos (A j : Nat) (hj : j ≤ A) : 0 < (oddF A).coeff j := by
  rw [oddF_coeff]
  exact mul_pos (mul_pos (inv_pos.mpr (by positivity)) (by positivity))
    (oddSide_coeff_pos A j hj)

 theorem oddF_hasNonnegCoeffs (A : Nat) : HasNonnegCoeffs (oddF A) := by
  intro j
  by_cases hj : j ≤ A
  · exact (oddF_coeff_pos A j hj).le
  · rw [oddF_coeff, Polynomial.coeff_eq_zero_of_natDegree_lt
      (by rw [oddSide_natDegree]; omega), mul_zero]

 theorem oddF_natDegree (A : Nat) : (oddF A).natDegree=A := by
  apply Polynomial.natDegree_eq_of_le_of_coeff_ne_zero
  · apply Polynomial.natDegree_le_iff_coeff_eq_zero.mpr
    intro j hj
    rw [oddF_coeff, Polynomial.coeff_eq_zero_of_natDegree_lt
      (by rw [oddSide_natDegree]; exact hj), mul_zero]
  · exact (oddF_coeff_pos A A (le_refl _)).ne'

 theorem oddF_monic (A : Nat) : (oddF A).Monic := by
  rw [Polynomial.Monic.def, Polynomial.leadingCoeff, oddF_natDegree, oddF_coeff]
  have ht : (oddSide A).coeff A=1 := by
    simpa only [oddSide_natDegree] using (oddSide_monic A).coeff_natDegree
  rw [ht, mul_one]
  have hne : 2*(A : ℝ)+1≠0 := ne_of_gt (by positivity)
  field_simp
  ring

/-- The actual half-shift Euler source splits, by an exact polynomial
factorization of a derivative. No multiplier theorem is assumed. -/
theorem oddF_splits (A : Nat) : (oddF A).Splits := by
  have hs := ((Polynomial.Splits.X).mul ((oddSide_splits A).pow 2)).derivative
  have hid : ((X : ℝ[X])*(oddSide A)^2).derivative=
      oddSide A*(oddSide A+Polynomial.C 2*(X*(oddSide A).derivative)) := by
    simp only [Polynomial.derivative_mul, Polynomial.derivative_X,
      Polynomial.derivative_pow, one_mul]
    norm_num
    ring
  rw [hid] at hs
  have hraw := (Polynomial.splits_mul_iff_right (oddSide_monic A).ne_zero
    (oddSide_splits A)).mp hs
  exact (Polynomial.Splits.C _).mul hraw

 theorem oddF_roots_neg (A : Nat) (x : ℝ) (hx : (oddF A).IsRoot x) : x < 0 := by
  have hle := isRoot_nonpos_of_hasNonnegCoeffs (oddF_hasNonnegCoeffs A) (oddF_monic A).ne_zero hx
  have hxne : x≠0 := by
    intro hzero
    subst x
    have hh := (oddF_coeff_pos A 0 (Nat.zero_le A)).ne'
    exact hh (by simpa only [Polynomial.IsRoot.def, Polynomial.coeff_zero_eq_eval_zero] using hx)
  exact lt_of_le_of_ne hle hxne

/-- Literal binomial marking before its forced zero power is removed. -/
noncomputable def marked (f : ℝ[X]) (c0 N : Nat) : ℝ[X] :=
  Schett.KernelEuler.finitePolynomial f.natDegree
    (fun j => ((c0+j).choose N : ℝ)*f.coeff j)

/-- Literal coefficients (3.2), with the forced order r retained as a parameter. -/
noncomputable def phi (f : ℝ[X]) (c0 N r : Nat) : ℝ[X] :=
  Schett.KernelEuler.finitePolynomial (f.natDegree-r)
    (fun j => ((c0+r+j).choose N : ℝ)*f.coeff (r+j))

noncomputable def companion (f : ℝ[X]) (c0 N r : Nat) : ℝ[X] := phi f c0 (N+1) r

@[simp] theorem marked_coeff (f : ℝ[X]) (c0 N j : Nat) :
    (marked f c0 N).coeff j=((c0+j).choose N : ℝ)*f.coeff j := by
  by_cases hj : j ≤ f.natDegree
  · simp only [marked, Schett.KernelEuler.coeff_finitePolynomial, ite_eq_left hj]
  · have hz := Polynomial.coeff_eq_zero_of_natDegree_lt (show f.natDegree < j by omega)
    simp only [marked, Schett.KernelEuler.coeff_finitePolynomial, ite_eq_right hj, hz, mul_zero]

 theorem phi_coeff (f : ℝ[X]) (c0 N r j : Nat) (hr : r ≤ f.natDegree) :
    (phi f c0 N r).coeff j=((c0+r+j).choose N : ℝ)*f.coeff (r+j) := by
  by_cases hj : j ≤ f.natDegree-r
  · simp only [phi, Schett.KernelEuler.coeff_finitePolynomial, ite_eq_left hj]
  · have hz := Polynomial.coeff_eq_zero_of_natDegree_lt (show f.natDegree < r+j by omega)
    simp only [phi, Schett.KernelEuler.coeff_finitePolynomial, ite_eq_right hj, hz, mul_zero]

 theorem phi_coeff_pos (f : ℝ[X]) (hf : ∀j, j ≤ f.natDegree → 0 < f.coeff j)
    (c0 N r γ : Nat) (hr : r ≤ f.natDegree) (hbalance : c0+r=N+γ)
    (j : Nat) (hj : j ≤ f.natDegree-r) : 0 < (phi f c0 N r).coeff j := by
  rw [phi_coeff f c0 N r j hr]
  exact mul_pos (by exact_mod_cast (Nat.choose_pos (show N ≤ c0+r+j by omega)))
    (hf (r+j) (by omega))

 theorem phi_natDegree (f : ℝ[X]) (hf : ∀j, j ≤ f.natDegree → 0 < f.coeff j)
    (c0 N r γ : Nat) (hr : r ≤ f.natDegree) (hbalance : c0+r=N+γ) :
    (phi f c0 N r).natDegree=f.natDegree-r := by
  apply Polynomial.natDegree_eq_of_le_of_coeff_ne_zero
  · apply Polynomial.natDegree_le_iff_coeff_eq_zero.mpr
    intro j hj
    simp only [phi, Schett.KernelEuler.coeff_finitePolynomial, ite_eq_right (show ¬j ≤ f.natDegree-r by omega)]
  · exact (phi_coeff_pos f hf c0 N r γ hr hbalance _ (le_refl _)).ne'

 theorem phi_hasNonnegCoeffs (f : ℝ[X]) (hf : ∀j, j ≤ f.natDegree → 0 < f.coeff j)
    (c0 N r γ : Nat) (hr : r ≤ f.natDegree) (hbalance : c0+r=N+γ) :
    HasNonnegCoeffs (phi f c0 N r) := by
  intro j
  by_cases hj : j ≤ f.natDegree-r
  · exact (phi_coeff_pos f hf c0 N r γ hr hbalance j hj).le
  · simp only [phi, Schett.KernelEuler.coeff_finitePolynomial, ite_eq_right hj, le_refl]

/-- The coefficient marking has exactly the stated forced power; positivity
of phi(0), proved separately above, makes its order exact. -/
theorem marked_forced_factor (f : ℝ[X]) (c0 N r γ : Nat) (hr : r ≤ f.natDegree)
    (hbalance : c0+r=N+γ) (hzero : r*γ=0) :
    marked f c0 N=X^r*phi f c0 N r := by
  ext j
  rw [marked_coeff, Polynomial.coeff_X_pow_mul']
  split_ifs with hj
  · rw [phi_coeff f c0 N r (j-r) hr, show r+(j-r)=j by omega,
      show c0+r+(j-r)=c0+j by omega]
  · have hrpos : 0 < r := by omega
    have hγ : γ=0 := (Nat.mul_eq_zero.mp hzero).resolve_left (by omega)
    rw [Nat.choose_eq_zero_of_lt (show c0+j < N by omega), Nat.cast_zero, zero_mul]

theorem normalized_derivative_coeff (f : ℝ[X]) (c0 N j : Nat) :
    (Polynomial.C ((N.factorial : ℝ)⁻¹)*
      ((Polynomial.derivative^[N]) (X^c0*f))).coeff j=
      if c0 ≤ j+N then (((j+N).choose N : ℝ)*f.coeff (j+N-c0)) else 0 := by
  have hn : (N.factorial : ℝ)≠0 := by exact_mod_cast Nat.factorial_ne_zero N
  rw [Polynomial.coeff_C_mul, Polynomial.coeff_iterate_derivative,
    Polynomial.coeff_X_pow_mul', Nat.descFactorial_eq_factorial_mul_choose]
  simp only [nsmul_eq_mul, Nat.cast_mul]
  split_ifs <;> field_simp; ring

/-- Ordinary differentiation, with its exact factorial normalization, realizes
the literal finite binomial marking after removal of the forced power. -/
theorem phi_derivative_identity (f : ℝ[X]) (c0 N r γ : Nat) (hr : r ≤ f.natDegree)
    (hbalance : c0+r=N+γ) (hzero : r*γ=0) :
    X^γ*phi f c0 N r=Polynomial.C ((N.factorial : ℝ)⁻¹)*
      ((Polynomial.derivative^[N]) (X^c0*f)) := by
  ext j
  rw [Polynomial.coeff_X_pow_mul', normalized_derivative_coeff]
  by_cases hj : γ ≤ j
  · rw [ite_eq_left hj, ite_eq_left (show c0 ≤ j+N by omega), phi_coeff f c0 N r (j-γ) hr]
    rw [show c0+r+(j-γ)=j+N by omega, show r+(j-γ)=j+N-c0 by omega]
  · have hγ : γ≠0 := by omega
    have hr0 : r=0 := (Nat.mul_eq_zero.mp hzero).resolve_right hγ
    rw [ite_eq_right hj, ite_eq_right (show ¬c0 ≤ j+N by omega)]

 theorem phi_splits (f : ℝ[X]) (hf : f.Splits) (c0 N r γ : Nat)
    (hr : r ≤ f.natDegree) (hbalance : c0+r=N+γ) (hzero : r*γ=0) :
    (phi f c0 N r).Splits := by
  have hiter : ∀k : Nat, (((Polynomial.derivative^[k]) (X^c0*f))).Splits := by
    intro k
    induction k with
    | zero => simpa only [Function.iterate_zero, id_eq] using
        ((Polynomial.Splits.X).pow c0).mul hf
    | succ k ih => simpa only [Function.iterate_succ_apply'] using ih.derivative
  have hs := (Polynomial.Splits.C ((N.factorial : ℝ)⁻¹)).mul (hiter N)
  rw [← phi_derivative_identity f c0 N r γ hr hbalance hzero] at hs
  exact (Polynomial.splits_mul_iff_right (pow_ne_zero γ Polynomial.X_ne_zero)
    ((Polynomial.Splits.X).pow γ)).mp hs

 theorem phi_roots_neg (f : ℝ[X]) (hf : ∀j, j ≤ f.natDegree → 0 < f.coeff j)
    (c0 N r γ : Nat) (hr : r ≤ f.natDegree) (hbalance : c0+r=N+γ)
    (x : ℝ) (hx : (phi f c0 N r).IsRoot x) : x < 0 := by
  have hp0 := phi_coeff_pos f hf c0 N r γ hr hbalance 0 (Nat.zero_le _)
  have hpne : phi f c0 N r≠0 := by
    intro hz
    simp only [hz, Polynomial.coeff_zero, lt_self_iff_false] at hp0
  have hle := isRoot_nonpos_of_hasNonnegCoeffs
    (phi_hasNonnegCoeffs f hf c0 N r γ hr hbalance) hpne hx
  have hxne : x≠0 := by
    intro hz
    subst x
    exact hp0.ne' (by simpa only [Polynomial.IsRoot.def,
      Polynomial.coeff_zero_eq_eval_zero] using hx)
  exact lt_of_le_of_ne hle hxne

/-- The marked companion uses the next binomial order, so it is exactly
(theta+gamma)phi/(N+1), including gamma=0 and degree-zero degeneracies. -/
theorem companion_identity (f : ℝ[X]) (c0 N r γ : Nat) (hr : r ≤ f.natDegree)
    (hbalance : c0+r=N+γ) :
    Polynomial.C ((N+1 : Nat) : ℝ)*companion f c0 N r=
      X*(phi f c0 N r).derivative+Polynomial.C (γ : ℝ)*phi f c0 N r := by
  ext j
  simp only [Polynomial.coeff_C_mul, companion, phi_coeff f c0 (N+1) r j hr,
    Polynomial.coeff_add, Schett.KernelEuler.coeff_X_derivative, phi_coeff f c0 N r j hr]
  have hc := congrArg (fun k : Nat => (k : ℝ))
    (Nat.choose_succ_right_eq (c0+r+j) N)
  rw [show c0+r+j-N=γ+j by omega] at hc
  push_cast at hc ⊢
  linear_combination f.coeff (r+j)*hc

 theorem companion_normalized_identity (f : ℝ[X]) (c0 N r γ : Nat) (hr : r ≤ f.natDegree)
    (hbalance : c0+r=N+γ) :
    companion f c0 N r=Polynomial.C (((N+1 : Nat) : ℝ)⁻¹)*
      (X*(phi f c0 N r).derivative+Polynomial.C (γ : ℝ)*phi f c0 N r) := by
  rw [← companion_identity f c0 N r γ hr hbalance, ← mul_assoc, ← Polynomial.C_mul]
  have hn : ((N+1 : Nat) : ℝ)≠0 := by positivity
  rw [inv_mul_cancel₀ hn, map_one, one_mul]

/-- The original source f, retaining the original a and degree-half a/2. -/
noncomputable def originalF (a : Nat) : ℝ[X] :=
  if Schett.PhysicalParameters.alpha a=0 then evenF (Schett.PhysicalParameters.halfA a)
  else oddF (Schett.PhysicalParameters.halfA a)

 theorem even_half_pos (a : Nat) (ha : 0 < a) (hα : Schett.PhysicalParameters.alpha a=0) :
    1 ≤ Schett.PhysicalParameters.halfA a := by
  unfold Schett.PhysicalParameters.alpha at hα
  unfold Schett.PhysicalParameters.halfA
  omega

 theorem originalF_splits (a : Nat) : (originalF a).Splits := by
  unfold originalF
  split_ifs
  · exact evenF_splits _
  · exact oddF_splits _

 theorem originalF_monic (a : Nat) (ha : 0 < a) : (originalF a).Monic := by
  by_cases hα : Schett.PhysicalParameters.alpha a=0
  · simpa only [originalF, ite_eq_left hα] using evenF_monic _ (even_half_pos a ha hα)
  · simpa only [originalF, ite_eq_right hα] using oddF_monic (Schett.PhysicalParameters.halfA a)

 theorem originalF_natDegree (a : Nat) (ha : 0 < a) :
    (originalF a).natDegree=Schett.PhysicalParameters.halfA a+
      Schett.PhysicalParameters.alpha a-1 := by
  by_cases hα : Schett.PhysicalParameters.alpha a=0
  · rw [originalF, ite_eq_left hα, evenF_natDegree _ (even_half_pos a ha hα), hα, add_zero]
  · have hα1 : Schett.PhysicalParameters.alpha a=1 := by
      unfold Schett.PhysicalParameters.alpha at *
      omega
    rw [originalF, ite_eq_right hα, oddF_natDegree, hα1, Nat.add_sub_cancel]

 theorem originalF_roots_neg (a : Nat) (ha : 0 < a) (x : ℝ) (hx : (originalF a).IsRoot x) :
    x < 0 := by
  by_cases hα : Schett.PhysicalParameters.alpha a=0
  · apply evenF_roots_neg _ (even_half_pos a ha hα) x
    simpa only [originalF, ite_eq_left hα] using hx
  · apply oddF_roots_neg _ x
    simpa only [originalF, ite_eq_right hα] using hx

 theorem originalF_coeff_pos (a j : Nat) (ha : 0 < a) (hj : j ≤ (originalF a).natDegree) :
    0 < (originalF a).coeff j :=
  coeff_pos_of_monic_negative (originalF_monic a ha) (originalF_splits a)
    (originalF_roots_neg a ha) hj

open Schett.PhysicalParameters

noncomputable def physicalMarked (a b i : Nat) : ℝ[X] :=
  marked (originalF a) (derivativeShift a b i) (oddCount a b i-1)

noncomputable def physicalPhi (a b i : Nat) : ℝ[X] :=
  phi (originalF a) (derivativeShift a b i) (oddCount a b i-1) (removed a b i)

noncomputable def physicalCompanion (a b i : Nat) : ℝ[X] :=
  companion (originalF a) (derivativeShift a b i) (oddCount a b i-1) (removed a b i)

 theorem physical_marking_parameters (a b i : Nat) (ha : 0 < a) (hi : 1 ≤ i)
    (hsupport : i+1 ≤ (a+b)/2) :
    removed a b i ≤ (originalF a).natDegree ∧
    derivativeShift a b i+removed a b i=oddCount a b i-1+gamma a b i ∧
    removed a b i*gamma a b i=0 ∧
    (originalF a).natDegree-removed a b i=markerDegree a b i := by
  have hpar := original_parameter_identities a b i ha hsupport
  have hrA := hpar.2.2.2.2.2.1
  have hK := hpar.2.2.2.2.2.2.2.2.1
  simp only [remaining] at hK
  refine ⟨?_, (derivative_parameter_identity a b i hi).2, removed_mul_gamma a b i, ?_⟩
  · rw [originalF_natDegree a ha]
    omega
  · rw [originalF_natDegree a ha]
    unfold markerDegree remaining
    omega

 theorem physicalPhi_natDegree (a b i : Nat) (ha : 0 < a) (hi : 1 ≤ i)
    (hsupport : i+1 ≤ (a+b)/2) :
    (physicalPhi a b i).natDegree=markerDegree a b i := by
  have h := physical_marking_parameters a b i ha hi hsupport
  exact (phi_natDegree (originalF a) (fun j hj => originalF_coeff_pos a j ha hj)
    (derivativeShift a b i) (oddCount a b i-1) (removed a b i) (gamma a b i) h.1 h.2.1).trans h.2.2.2

 theorem physicalPhi_coeff_zero_pos (a b i : Nat) (ha : 0 < a) (hi : 1 ≤ i)
    (hsupport : i+1 ≤ (a+b)/2) : 0 < (physicalPhi a b i).coeff 0 := by
  have h := physical_marking_parameters a b i ha hi hsupport
  exact phi_coeff_pos (originalF a) (fun j hj => originalF_coeff_pos a j ha hj)
    (derivativeShift a b i) (oddCount a b i-1) (removed a b i) (gamma a b i)
      h.1 h.2.1 0 (Nat.zero_le _)

 theorem physicalPhi_splits (a b i : Nat) (ha : 0 < a) (hi : 1 ≤ i)
    (hsupport : i+1 ≤ (a+b)/2) : (physicalPhi a b i).Splits := by
  have h := physical_marking_parameters a b i ha hi hsupport
  exact phi_splits (originalF a) (originalF_splits a) (derivativeShift a b i)
    (oddCount a b i-1) (removed a b i) (gamma a b i) h.1 h.2.1 h.2.2.1

 theorem physicalPhi_roots_neg (a b i : Nat) (ha : 0 < a) (hi : 1 ≤ i)
    (hsupport : i+1 ≤ (a+b)/2) (x : ℝ) (hx : (physicalPhi a b i).IsRoot x) : x < 0 := by
  have h := physical_marking_parameters a b i ha hi hsupport
  exact phi_roots_neg (originalF a) (fun j hj => originalF_coeff_pos a j ha hj)
    (derivativeShift a b i) (oddCount a b i-1) (removed a b i) (gamma a b i) h.1 h.2.1 x hx

 theorem physical_forced_factor (a b i : Nat) (ha : 0 < a) (hi : 1 ≤ i)
    (hsupport : i+1 ≤ (a+b)/2) :
    physicalMarked a b i=X^(removed a b i)*physicalPhi a b i := by
  have h := physical_marking_parameters a b i ha hi hsupport
  exact marked_forced_factor (originalF a) (derivativeShift a b i) (oddCount a b i-1)
    (removed a b i) (gamma a b i) h.1 h.2.1 h.2.2.1

 theorem physical_phi_derivative_identity (a b i : Nat) (ha : 0 < a) (hi : 1 ≤ i)
    (hsupport : i+1 ≤ (a+b)/2) :
    X^(gamma a b i)*physicalPhi a b i=
      Polynomial.C (((oddCount a b i-1).factorial : ℝ)⁻¹)*
        ((Polynomial.derivative^[oddCount a b i-1]) (X^(derivativeShift a b i)*originalF a)) := by
  have h := physical_marking_parameters a b i ha hi hsupport
  exact phi_derivative_identity (originalF a) (derivativeShift a b i) (oddCount a b i-1)
    (removed a b i) (gamma a b i) h.1 h.2.1 h.2.2.1

 theorem physical_companion_identity (a b i : Nat) (ha : 0 < a) (hi : 1 ≤ i)
    (hsupport : i+1 ≤ (a+b)/2) :
    physicalCompanion a b i=Polynomial.C ((oddCount a b i : ℝ)⁻¹)*
      (X*(physicalPhi a b i).derivative+Polynomial.C (gamma a b i : ℝ)*physicalPhi a b i) := by
  have h := physical_marking_parameters a b i ha hi hsupport
  have hB := (derivative_parameter_identity a b i hi).1
  simpa only [physicalCompanion, physicalPhi, Nat.sub_add_cancel hB] using
    companion_normalized_identity (originalF a) (derivativeShift a b i) (oddCount a b i-1)
      (removed a b i) (gamma a b i) h.1 h.2.1

theorem physicalPhi_coeff (a b i j : Nat) (ha : 0 < a) (hi : 1 ≤ i)
    (hsupport : i+1 ≤ (a+b)/2) :
    (physicalPhi a b i).coeff j=
      ((derivativeShift a b i+removed a b i+j).choose (oddCount a b i-1) : ℝ)*
        (originalF a).coeff (removed a b i+j) := by
  have h := physical_marking_parameters a b i ha hi hsupport
  exact phi_coeff (originalF a) (derivativeShift a b i) (oddCount a b i-1) (removed a b i) j h.1

theorem physicalCompanion_coeff (a b i j : Nat) (ha : 0 < a) (hi : 1 ≤ i)
    (hsupport : i+1 ≤ (a+b)/2) :
    (physicalCompanion a b i).coeff j=
      ((derivativeShift a b i+removed a b i+j).choose (oddCount a b i) : ℝ)*
        (originalF a).coeff (removed a b i+j) := by
  have h := physical_marking_parameters a b i ha hi hsupport
  have hB := (derivative_parameter_identity a b i hi).1
  simpa only [physicalCompanion, companion, Nat.sub_add_cancel hB] using
    phi_coeff (originalF a) (derivativeShift a b i) (oddCount a b i-1+1) (removed a b i) j h.1

theorem physicalPhi_coeff_pos (a b i j : Nat) (ha : 0 < a) (hi : 1 ≤ i)
    (hsupport : i+1 ≤ (a+b)/2) (hj : j ≤ markerDegree a b i) :
    0 < (physicalPhi a b i).coeff j := by
  have h := physical_marking_parameters a b i ha hi hsupport
  apply phi_coeff_pos (originalF a) (fun k hk => originalF_coeff_pos a k ha hk)
    (derivativeShift a b i) (oddCount a b i-1) (removed a b i) (gamma a b i) h.1 h.2.1 j
  rwa [h.2.2.2]

theorem physicalPhi_eval_zero_pos (a b i : Nat) (ha : 0 < a) (hi : 1 ≤ i)
    (hsupport : i+1 ≤ (a+b)/2) : 0 < (physicalPhi a b i).eval 0 := by
  rw [← Polynomial.coeff_zero_eq_eval_zero]
  exact physicalPhi_coeff_zero_pos a b i ha hi hsupport

theorem physicalPhi_leadingCoeff_pos (a b i : Nat) (ha : 0 < a) (hi : 1 ≤ i)
    (hsupport : i+1 ≤ (a+b)/2) : 0 < (physicalPhi a b i).leadingCoeff := by
  rw [Polynomial.leadingCoeff, physicalPhi_natDegree a b i ha hi hsupport]
  exact physicalPhi_coeff_pos a b i _ ha hi hsupport (le_refl _)

end Schett.MarkedSidePolynomial
