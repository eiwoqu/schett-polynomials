import Schett.PhysicalMarkedOperator

/-! Signed normalized Meixner identities for the actual physical source. -/
namespace Schett.PhysicalMeixnerIdentities

open Polynomial Schett.MeixnerSpectral Schett.PhysicalFlow
open Schett.PhysicalMarkedOperator Schett.FiniteSymbolTransfer
open Schett.FiniteDifferentialTransfer Schett.FiniteKernelTransfer

/-- The factorial normalization is proved for the actual spectral recurrence. -/
theorem factorial_mul_M (q : ℝ) (n : ℕ) : C (n.factorial : ℂ)*M q n=R q n := by
  have hn : (n.factorial : ℂ)≠0 := by exact_mod_cast Nat.factorial_ne_zero n
  rw [M, ← mul_assoc, ← map_mul, mul_inv_cancel₀ hn, map_one, one_mul]

theorem M_recurrence (q : ℝ) (n : ℕ) :
    C ((n+2 : ℕ) : ℂ)*M q (n+2)=X*M q (n+1)+C ((n : ℂ)+(q : ℂ))*M q n := by
  have hfac : C ((n+2).factorial : ℂ)≠0 := by
    apply Polynomial.C_ne_zero.mpr
    exact_mod_cast Nat.factorial_ne_zero (n+2)
  apply mul_left_cancel₀ hfac
  have h0 := factorial_mul_M q n
  have h1 := factorial_mul_M q (n+1)
  have h2 := factorial_mul_M q (n+2)
  have hr := R_add_two q n
  simp only [map_mul] at hr
  have hf1 : C ((n+1).factorial : ℂ)=C ((n+1 : ℕ) : ℂ)*C (n.factorial : ℂ) := by
    simp only [Nat.factorial_succ, Nat.cast_mul, map_mul]
  have hf2 : C ((n+2).factorial : ℂ)=C ((n+2 : ℕ) : ℂ)*C ((n+1).factorial : ℂ) := by
    rw [show n+2=(n+1)+1 by omega, Nat.factorial_succ]
    simp only [Nat.cast_mul, map_mul]
  rw [hf1] at h1
  rw [hf2, hf1] at h2 ⊢
  linear_combination C ((n+2 : ℕ) : ℂ)*h2+C ((n+2 : ℕ) : ℂ)*hr-
    C ((n+2 : ℕ) : ℂ)*X*h1-
    C ((n+2 : ℕ) : ℂ)*C ((n+1 : ℕ) : ℂ)*C ((n : ℂ)+(q : ℂ))*h0

@[simp] theorem spectralM_nat (q : ℝ) (n : ℕ) : spectralM q (n : ℤ)=M q n := rfl

theorem spectralM_neg (q : ℝ) (n : ℤ) (hn : n<0) : spectralM q n=0 := by
  cases n with
  | ofNat k => simp only [Int.ofNat_eq_natCast] at hn; omega
  | negSucc k => rfl

@[simp] theorem spectralM_zero (q : ℝ) : spectralM q 0=1 := by
  change M q 0=1
  simp [M]

@[simp] theorem spectralM_one (q : ℝ) : spectralM q 1=X := by
  change M q 1=X
  simp [M]

/-- The recurrence at every signed index; negative terms are exactly zero. -/
theorem spectralM_recurrence (q : ℝ) (n : ℤ) :
    C (n : ℂ)*spectralM q n=X*spectralM q (n-1)+
      C ((n : ℂ)+(q : ℂ)-2)*spectralM q (n-2) := by
  cases n with
  | ofNat k =>
    simp only [Int.ofNat_eq_natCast]
    cases k with
    | zero =>
      norm_num only [Nat.cast_zero, zero_sub, spectralM_zero,
        spectralM_neg q (-1) (by decide), spectralM_neg q (-2) (by decide),
        map_zero, zero_mul, mul_zero, zero_add]
    | succ k =>
      cases k with
      | zero =>
        norm_num only [Nat.cast_one, sub_self, spectralM_zero, spectralM_one,
          spectralM_neg q (-1) (by decide), map_one, one_mul, mul_one, mul_zero, add_zero]
      | succ k =>
        rw [show (((k+1+1 : ℕ) : ℤ)-1)=((k+1 : ℕ) : ℤ) by omega,
          show (((k+1+1 : ℕ) : ℤ)-2)=(k : ℤ) by omega,
          spectralM_nat, spectralM_nat, spectralM_nat]
        simp only [Int.cast_natCast]
        have heq : (((k+1+1 : ℕ) : ℂ)+(q : ℂ)-2)=(k : ℂ)+(q : ℂ) := by push_cast; ring
        rw [heq]
        exact M_recurrence q k
  | negSucc k =>
    have h0 : Int.negSucc k<0 := by omega
    have h1 : Int.negSucc k-1<0 := by omega
    have h2 : Int.negSucc k-2<0 := by omega
    rw [spectralM_neg q _ h0, spectralM_neg q _ h1, spectralM_neg q _ h2]
    simp

noncomputable def shiftCandidate (q : ℝ) (s : ℂ) (n : ℤ) : ℂ[X] :=
  spectralM (q+2) n+C s*spectralM (q+2) (n-1)+spectralM (q+2) (n-2)

theorem shiftCandidate_recurrence (q : ℝ) (s : ℂ) (hs : s^2=4) (n : ℤ) :
    C ((n+2 : ℤ) : ℂ)*shiftCandidate q s (n+2)=
      (X+C s)*shiftCandidate q s (n+1)+C ((n : ℂ)+(q : ℂ))*shiftCandidate q s n := by
  have h2 := spectralM_recurrence (q+2) (n+2)
  have h1 := spectralM_recurrence (q+2) (n+1)
  have h0 := spectralM_recurrence (q+2) n
  have hi21 : n+2-1=n+1 := by omega
  have hi22 : n+2-2=n := by omega
  have hi11 : n+1-1=n := by omega
  have hi12 : n+1-2=n-1 := by omega
  rw [hi21, hi22] at h2
  rw [hi11, hi12] at h1
  unfold shiftCandidate
  rw [hi21, hi22, hi11, hi12]
  push_cast at h2 h1 h0 ⊢
  simp only [map_add, map_sub, map_ofNat, map_one] at h2 h1 h0 ⊢
  have hsp : (C s : ℂ[X])^2=4 := by rw [← map_pow, hs, Polynomial.C_ofNat]
  linear_combination h2+C s*h1+h0-spectralM (q+2) n*hsp

theorem normalized_sequence_unique (q : ℝ) (s : ℂ) (F G : ℕ→ℂ[X])
    (h0 : F 0=G 0) (h1 : F 1=G 1)
    (hF : ∀ n, C ((n+2 : ℕ) : ℂ)*F (n+2)=(X+C s)*F (n+1)+C ((n : ℂ)+(q : ℂ))*F n)
    (hG : ∀ n, C ((n+2 : ℕ) : ℂ)*G (n+2)=(X+C s)*G (n+1)+C ((n : ℂ)+(q : ℂ))*G n)
    (n : ℕ) : F n=G n := by
  induction n using Nat.twoStepInduction with
  | zero => exact h0
  | one => exact h1
  | more n ih ih_succ =>
    have hc : C ((n+2 : ℕ) : ℂ)≠0 := by
      apply Polynomial.C_ne_zero.mpr
      exact_mod_cast (show n+2≠0 by omega)
    apply mul_left_cancel₀ hc
    rw [hF, hG, ih, ih_succ]

theorem M_comp_recurrence (q : ℝ) (s : ℂ) (n : ℕ) :
    C ((n+2 : ℕ) : ℂ)*(M q (n+2)).comp (X+C s)=
      (X+C s)*(M q (n+1)).comp (X+C s)+C ((n : ℂ)+(q : ℂ))*(M q n).comp (X+C s) := by
  have h := congrArg (fun f : ℂ[X]=>f.comp (X+C s)) (M_recurrence q n)
  simpa only [Polynomial.mul_comp, Polynomial.add_comp, Polynomial.C_comp, Polynomial.X_comp] using h

theorem M_comp_shift (q : ℝ) (s : ℂ) (hs : s^2=4) (n : ℕ) :
    (M q n).comp (X+C s)=shiftCandidate q s (n : ℤ) := by
  apply normalized_sequence_unique q s (fun k=>(M q k).comp (X+C s))
    (fun k=>shiftCandidate q s (k : ℤ)) ?_ ?_ (M_comp_recurrence q s) ?_ n
  · simp [M, shiftCandidate, spectralM_neg (q+2) (-1) (by decide),
      spectralM_neg (q+2) (-2) (by decide)]
  · simp [M, shiftCandidate, spectralM_neg (q+2) (-1) (by decide)]
  · intro k
    have h := shiftCandidate_recurrence q s hs (k : ℤ)
    push_cast at h
    simpa only [Nat.cast_add, Nat.cast_ofNat, Nat.cast_one] using h

/-- Actual signed spectral shift, with the factorial normalization retained. -/
theorem spectralM_shift (q : ℝ) (s : ℂ) (hs : s^2=4) (n : ℤ) :
    (spectralM q n).comp (X+C s)=spectralM (q+2) n+
      C s*spectralM (q+2) (n-1)+spectralM (q+2) (n-2) := by
  cases n with
  | ofNat k =>
    simp only [Int.ofNat_eq_natCast, spectralM_nat]
    exact M_comp_shift q s hs k
  | negSucc k =>
    have h0 : Int.negSucc k<0 := by omega
    have h1 : Int.negSucc k-1<0 := by omega
    have h2 : Int.negSucc k-2<0 := by omega
    rw [spectralM_neg q _ h0, spectralM_neg (q+2) _ h0,
      spectralM_neg (q+2) _ h1, spectralM_neg (q+2) _ h2]
    simp

noncomputable def parameterCandidate (q : ℝ) (n : ℤ) : ℂ[X] :=
  spectralM (q+2) n-spectralM (q+2) (n-2)

theorem parameterCandidate_recurrence (q : ℝ) (n : ℤ) :
    C ((n+2 : ℤ) : ℂ)*parameterCandidate q (n+2)=
      X*parameterCandidate q (n+1)+C ((n : ℂ)+(q : ℂ))*parameterCandidate q n := by
  have h2 := spectralM_recurrence (q+2) (n+2)
  have h0 := spectralM_recurrence (q+2) n
  have hi21 : n+2-1=n+1 := by omega
  have hi22 : n+2-2=n := by omega
  have hi12 : n+1-2=n-1 := by omega
  rw [hi21, hi22] at h2
  unfold parameterCandidate
  rw [hi22, hi12]
  push_cast at h2 h0 ⊢
  simp only [map_add, map_sub, map_ofNat] at h2 h0 ⊢
  linear_combination h2-h0

theorem M_parameter_shift (q : ℝ) (n : ℕ) : M q n=parameterCandidate q (n : ℤ) := by
  apply normalized_sequence_unique q 0 (M q) (fun k=>parameterCandidate q (k : ℤ))
    ?_ ?_ ?_ ?_ n
  · simp [M, parameterCandidate, spectralM_neg (q+2) (-2) (by decide)]
  · simp [M, parameterCandidate, spectralM_neg (q+2) (-1) (by decide)]
  · intro k
    simpa only [map_zero, add_zero] using M_recurrence q k
  · intro k
    have h := parameterCandidate_recurrence q (k : ℤ)
    push_cast at h
    simpa only [Nat.cast_add, Nat.cast_ofNat, Nat.cast_one, map_zero, add_zero] using h

/-- Exact parameter contiguity at all signed indices. -/
theorem spectralM_parameter_shift (q : ℝ) (n : ℤ) :
    spectralM q n=spectralM (q+2) n-spectralM (q+2) (n-2) := by
  cases n with
  | ofNat k =>
    simp only [Int.ofNat_eq_natCast, spectralM_nat]
    exact M_parameter_shift q k
  | negSucc k =>
    have h0 : Int.negSucc k<0 := by omega
    have h2 : Int.negSucc k-2<0 := by omega
    rw [spectralM_neg q _ h0, spectralM_neg (q+2) _ h0, spectralM_neg (q+2) _ h2]
    simp

theorem applySymbol_intertwines (D E : ℕ) (s : ℂ) (k : ℂ[X])
    (hcomm : ∀ g : ℂ[X], vectorField D (k*g)=k*(vectorField E g+C s*g))
    (f g : ℂ[X]) :
    applySymbol D f (k*g)=k*applySymbol E (f.comp (X+C s)) g := by
  induction f using Polynomial.induction_on generalizing g with
  | C a =>
    rw [applySymbol_C, Polynomial.C_comp, applySymbol_C]
    ring
  | add f h hf hh =>
    rw [applySymbol_add, Polynomial.add_comp, applySymbol_add, hf, hh, mul_add]
  | monomial n a hf =>
    rw [pow_succ, ← mul_assoc, Polynomial.mul_comp, Polynomial.X_comp]
    rw [applySymbol_mul, applySymbol_X, hcomm, hf, applySymbol_mul,
      applySymbol_add, applySymbol_X, applySymbol_C]

theorem quadratic_vectorField_intertwines (p : ℕ) (hp : 2≤p) (s : ℂ) (hs : s^2=1)
    (g : ℂ[X]) :
    vectorField p ((X+C s)^2*g)=(X+C s)^2*(vectorField (p-2) g+C (2*s)*g) := by
  have heigen : vectorField 2 ((X+C s)^2)=C (2*s)*(X+C s)^2 := by
    unfold vectorField
    rw [Polynomial.derivative_pow]
    norm_num only [Polynomial.derivative_add, Polynomial.derivative_X,
      Polynomial.derivative_C, add_zero, mul_one, Nat.reduceSub, pow_one,
      map_mul, Polynomial.C_ofNat]
    have hsp : (C s : ℂ[X])^2=1 := by rw [← map_pow, hs, map_one]
    linear_combination -2*(X+C s)*hsp
  calc
    _ = vectorField (2+(p-2)) ((X+C s)^2*g) := by rw [show 2+(p-2)=p by omega]
    _ = vectorField 2 ((X+C s)^2)*g+(X+C s)^2*vectorField (p-2) g := weighted_leibniz _ _ _ _
    _ = _ := by rw [heigen]; ring

/-- Exact quadratic-factor conjugation, with actual normalized spectral M. -/
theorem quadratic_transport (p : ℕ) (hp : 2≤p) (s : ℂ) (hs : s^2=1)
    (n : ℤ) (g : ℂ[X]) :
    (X+C s)^2*applyM (p-2) (p : ℝ) n g=
      applyM p ((p : ℝ)+2) n ((X+C s)^2*g)-
      C (2*s)*applyM p ((p : ℝ)+2) (n-1) ((X+C s)^2*g)+
      applyM p ((p : ℝ)+2) (n-2) ((X+C s)^2*g) := by
  have hshift : (-2*s)^2=(4 : ℂ) := by rw [mul_pow, hs]; norm_num
  have hinner : (X+C (-2*s)).comp (X+C (2*s))=(X : ℂ[X]) := by
    rw [Polynomial.add_comp, Polynomial.X_comp, Polynomial.C_comp]
    rw [add_assoc, ← map_add]
    simp
  have hcomp : ((spectralM (p : ℝ) n).comp (X+C (-2*s))).comp (X+C (2*s))=
      spectralM (p : ℝ) n := by rw [Polynomial.comp_assoc, hinner, Polynomial.comp_X]
  have h := applySymbol_intertwines p (p-2) (2*s) ((X+C s)^2)
    (quadratic_vectorField_intertwines p hp s hs)
    ((spectralM (p : ℝ) n).comp (X+C (-2*s))) g
  rw [hcomp, spectralM_shift (p : ℝ) (-2*s) hshift n] at h
  simp only [applySymbol_add, applySymbol_mul, applySymbol_C] at h
  simpa only [applyM, show (-2*s : ℂ)=-(2*s) by ring, map_neg, neg_mul, sub_eq_add_neg] using h.symm

theorem applyM_sub (p : ℕ) (q : ℝ) (n : ℤ) (f g : ℂ[X]) :
    applyM p q n (f-g)=applyM p q n f-applyM p q n g := by
  simp [applyM, applySymbol, map_sub]

/-- Multiplication by rho is transported across the change from p-2 to p.
It is not commuted past D_p. -/
theorem rho_transport (p : ℕ) (hp : 2≤p) (n : ℤ) (g : ℂ[X]) :
    X*applyM (p-2) (p : ℝ) n g=
      applyM p ((p : ℝ)+2) n (X*g)-
      applyM p ((p : ℝ)+2) (n-1) ((X^2+1)*g)+
      applyM p ((p : ℝ)+2) (n-2) (X*g) := by
  have hplus := quadratic_transport p hp 1 (by norm_num) n g
  have hminus := quadratic_transport p hp (-1) (by norm_num) n g
  simp only [map_one, map_neg] at hplus hminus
  have hinplus : (X+1)^2*g=(X^2+1)*g+C (2 : ℂ)*(X*g) := by
    rw [Polynomial.C_ofNat]
    ring
  have hinminus : (X+ -1)^2*g=(X^2+1)*g-C (2 : ℂ)*(X*g) := by
    rw [Polynomial.C_ofNat]
    ring
  rw [hinplus] at hplus
  rw [hinminus] at hminus
  simp only [applyM_add, applyM_sub, applyM_C_mul] at hplus hminus
  simp only [map_neg, Polynomial.C_ofNat, mul_one, mul_neg, neg_mul] at hplus hminus
  apply mul_left_cancel₀ (show (4 : ℂ[X])≠0 by norm_num)
  linear_combination hplus-hminus

theorem applyM_parameter_shift (p : ℕ) (q : ℝ) (n : ℤ) (g : ℂ[X]) :
    applyM p q n g=applyM p (q+2) n g-applyM p (q+2) (n-2) g := by
  have h := congrArg (fun f : ℂ[X]=>applySymbol p f g) (spectralM_parameter_shift q n)
  simpa only [applyM, applySymbol, map_sub, LinearMap.sub_apply] using h

theorem applyM_recurrence (p : ℕ) (q : ℝ) (n : ℤ) (g : ℂ[X]) :
    C (n : ℂ)*applyM p q n g=vectorField p (applyM p q (n-1) g)+
      C ((n : ℂ)+(q : ℂ)-2)*applyM p q (n-2) g := by
  have h := congrArg (fun f : ℂ[X]=>applySymbol p f g) (spectralM_recurrence q n)
  simpa only [applyM, applySymbol_add, applySymbol_mul, applySymbol_C, applySymbol_X] using h

theorem applyM_commute_vectorField (p : ℕ) (q : ℝ) (n : ℤ) (g : ℂ[X]) :
    applyM p q n (vectorField p g)=vectorField p (applyM p q n g) := by
  unfold applyM
  have h := congrArg (fun f : ℂ[X]=>applySymbol p f g) (mul_comm (spectralM q n) (X : ℂ[X]))
  simpa only [applySymbol_mul, applySymbol_X] using h

/-- The exact contiguous physical layer identity, before specializing the
source relation X*j=(gamma+ell)*h. No commutation of X with D_p occurs. -/
theorem contiguous_layer (p : ℕ) (hp : 2≤p) (n : ℤ) (B s : ℂ) (h j : ℂ[X])
    (hsource : X*j=C s*h) :
    C B*applyM p (p : ℝ) n h+X*applyM (p-2) (p : ℝ) n j-
      C 4*applyM p ((p : ℝ)+2) (n-2) (X*j)=
    C (B+s-(n : ℂ))*applyM p (p : ℝ) n h+
      C ((p : ℂ)-2*s)*applyM p ((p : ℝ)+2) (n-2) h+
      applyM p ((p : ℝ)+2) (n-1) (vectorField p h-(X^2+1)*j) := by
  have hpar := applyM_parameter_shift p (p : ℝ) n h
  have hrec := applyM_recurrence p ((p : ℝ)+2) n h
  push_cast at hrec
  simp only [rho_transport p hp n j, hsource, applyM_C_mul,
    applyM_sub, applyM_commute_vectorField]
  simp only [map_add, map_sub, map_mul, Polynomial.C_ofNat] at hrec ⊢
  linear_combination (C (n : ℂ)-C s)*hpar+hrec

end Schett.PhysicalMeixnerIdentities
