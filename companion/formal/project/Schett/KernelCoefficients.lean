import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Lean.Elab.Tactic.Omega

/-!
Explicit integer coefficients of the actual finite kernel.

In (z+w)^D, the coefficient of w^d is choose(D,d) z^(D-d).
In (1-z²)^(-p), the coefficient of z^(2j) is multichoose(p,j),
with every odd coefficient zero. Thus the convolution coefficient [z^n]
has exactly the finite formula below. This is our explicit finite-coefficient
convention for [z^n]; no differential identity occurs in the definition.
Nat.multichoose includes p=0, including multichoose(0,0)=1.
-/
namespace Schett.KernelCoefficients

/-- Exactly the support condition n=(D-d)+2j, with d≤D. -/
def coefficientSupport (D n d : Nat) : Prop :=
  d≤D ∧ D≤n+d ∧ (n+d-D)%2=0

instance (D n d : Nat) : Decidable (coefficientSupport D n d) :=
  inferInstanceAs (Decidable (d≤D ∧ D≤n+d ∧ (n+d-D)%2=0))

/-- The even-series index forced by the coefficient equation. -/
def seriesIndex (D n d : Nat) : Nat := (n+d-D)/2

/-- Coefficient of w^d in [z^n](z+w)^D/(1-z²)^p. -/
def kernelCoeff (p D n d : Nat) : Int :=
  if coefficientSupport D n d then
    (D.choose d : Int) * (Nat.multichoose p (seriesIndex D n d) : Int)
  else 0

/-- The three finite kernels retain the exact source weights and indices.
For n=0 the shifted coefficient [z^(-1)] is zero, not [z^0]. -/
def coeffA (p D n d : Nat) : Int := kernelCoeff p D n d
def coeffB (p D n d : Nat) : Int := kernelCoeff (p+1) D n d
def coeffC (p D n d : Nat) : Int :=
  if n=0 then 0 else kernelCoeff (p+1) D (n-1) d

@[simp] theorem kernelCoeff_of_not_support (p D n d : Nat)
    (hs : ¬coefficientSupport D n d) : kernelCoeff p D n d=0 := by
  simp [kernelCoeff, hs]

/-- All of the explicit coefficient functions have finite degree ≤D. -/
theorem kernelCoeff_above_degree (p D n d : Nat) (hd : D<d) :
    kernelCoeff p D n d=0 := by
  apply kernelCoeff_of_not_support
  unfold coefficientSupport
  omega

/-- The source support equation, with every natural subtraction justified. -/
theorem support_equation (D n d : Nat) (hs : coefficientSupport D n d) :
    d≤D ∧ n=(D-d)+2*seriesIndex D n d := by
  unfold coefficientSupport seriesIndex at *
  omega

/-- Exact scalar form of the coefficient-convolution convention. -/
theorem kernelCoeff_finite_formula (p D n d : Nat) :
    kernelCoeff p D n d =
      if d≤D ∧ D-d≤n ∧ (n-(D-d))%2=0 then
        (D.choose d : Int) * (Nat.multichoose p ((n-(D-d))/2) : Int)
      else 0 := by
  have hcond : coefficientSupport D n d ↔
      d≤D ∧ D-d≤n ∧ (n-(D-d))%2=0 := by
    unfold coefficientSupport
    omega
  by_cases hs : coefficientSupport D n d
  · have hd := hs.1
    have heq : n+d-D=n-(D-d) := by omega
    rw [kernelCoeff, if_pos hs, if_pos (hcond.mp hs)]
    simp only [seriesIndex, heq]
  · have hs' : ¬(d≤D ∧ D-d≤n ∧ (n-(D-d))%2=0) := fun h => hs (hcond.mpr h)
    rw [kernelCoeff, if_neg hs, if_neg hs']

/-- Weight-raising relation, valid even at p=0 and j=0. -/
theorem multichoose_weight (p j : Nat) :
    p*Nat.multichoose (p+1) j=(p+j)*Nat.multichoose p j := by
  cases p with
  | zero =>
    cases j with
    | zero => simp
    | succ j => simp
  | succ p =>
    have h := Nat.choose_mul_succ_eq (p+j) j
    have hsub : p+j+1-j=p+1 := by omega
    have hsub1 : p+1+j-1=p+j := by omega
    have hsub2 : p+1+1+j-1=p+j+1 := by omega
    simp only [Nat.multichoose_eq, hsub1, hsub2]
    rw [hsub] at h
    nlinarith only [h]

/-- All-parameter Euler coefficient identity. The beta coefficient uses
integer subtraction, so there is no artificial restriction D≤2p+n. -/
theorem kernelCoeff_euler (p D n d : Nat) :
    ((2*p : Nat) : Int)*kernelCoeff (p+1) D n d =
      (((2*p : Nat) : Int)+(n : Int)-(D : Int)+(d : Int))*kernelCoeff p D n d := by
  by_cases hs : coefficientSupport D n d
  · have heq := (support_equation D n d hs).2
    have hcast : (n : Int)=(D : Int)-(d : Int)+2*(seriesIndex D n d : Int) := by
      have hd := hs.1
      omega
    have hw : (p : Int)*(Nat.multichoose (p+1) (seriesIndex D n d) : Int) =
        ((p : Int)+(seriesIndex D n d : Int))*(Nat.multichoose p (seriesIndex D n d) : Int) := by
      exact_mod_cast multichoose_weight p (seriesIndex D n d)
    simp only [kernelCoeff, if_pos hs, Nat.cast_mul, Nat.cast_ofNat]
    rw [hcast]
    have hprod := congrArg (fun z : Int => 2*(D.choose d : Int)*z) hw
    nlinarith only [hprod]
  · simp [kernelCoeff, hs]

/-- The common A/B phase index of the manuscript, with natural subtraction.
Even for D=0 the corresponding identity holds because the wrong parity
coefficient support is empty. -/
def rotationDegree (D n : Nat) : Nat := D-n%2

def rotationSign (D n d : Nat) : Int := (-1)^((rotationDegree D n-d)/2)
def cRotationSign (D n d : Nat) : Int := (-1)^(((rotationDegree D n+1-d)/2)+1)
def rotatedCoeffA (p D n d : Nat) : Int := rotationSign D n d*coeffA p D n d
def rotatedCoeffB (p D n d : Nat) : Int := rotationSign D n d*coeffB p D n d
def rotatedCoeffC (p D n d : Nat) : Int := cRotationSign D n d*coeffC p D n d

/-- On the exact support, the common phase exponent exceeds d by an even
integer. This checks the parity and the truncation boundary together. -/
theorem support_rotation_equation (D n d : Nat) (hs : coefficientSupport D n d) :
    rotationDegree D n=d+2*((rotationDegree D n-d)/2) := by
  unfold rotationDegree coefficientSupport at *
  omega

theorem support_c_rotation_equation (D n d : Nat) (hD : 1≤D) (hn : n≠0)
    (hs : coefficientSupport D (n-1) d) :
    rotationDegree D n+1=d+2*((rotationDegree D n+1-d)/2) := by
  unfold rotationDegree coefficientSupport at *
  omega

/-- Pure algebra behind the exact quarter-turn phase, avoiding complex
analysis and inverse exponents. -/
theorem quarterTurn_phase {R : Type*} [CommRing R] (i : R) (hi : i^2=-1)
    (N d k : Nat) (heq : N=d+2*k) :
    i^N*((-1 : R)^k)=i^d := by
  have hs : ((-1 : R)^k)*((-1 : R)^k)=1 := by
    rw [← pow_add, ← two_mul, pow_mul]
    simp
  rw [heq, pow_add, pow_mul, hi]
  calc
    i^d*((-1 : R)^k)*((-1 : R)^k)=i^d*((-1 : R)^k*((-1 : R)^k)) := by ring
    _=i^d := by rw [hs]; simp

/-- Exact coefficient-wise meaning of a=i^(-N)A(ix), over any ring with
i²=-1. Therefore the displayed rotated coefficients are real integers. -/
theorem rotatedCoeffA_phase {R : Type*} [CommRing R] (i : R) (hi : i^2=-1)
    (p D n d : Nat) :
    i^(rotationDegree D n)*(rotatedCoeffA p D n d : R)=
      (coeffA p D n d : R)*i^d := by
  by_cases hs : coefficientSupport D n d
  · have hp := quarterTurn_phase i hi (rotationDegree D n) d
      ((rotationDegree D n-d)/2) (support_rotation_equation D n d hs)
    simp only [rotatedCoeffA, rotationSign, Int.cast_mul, Int.cast_pow,
      Int.cast_neg, Int.cast_one]
    calc
      i^(rotationDegree D n)*((-1 : R)^((rotationDegree D n-d)/2)*(coeffA p D n d : R)) =
          (i^(rotationDegree D n)*(-1 : R)^((rotationDegree D n-d)/2))*(coeffA p D n d : R) := by ring
      _=(coeffA p D n d : R)*i^d := by rw [hp]; ring
  · simp [rotatedCoeffA, coeffA, kernelCoeff, hs]

theorem rotatedCoeffB_phase {R : Type*} [CommRing R] (i : R) (hi : i^2=-1)
    (p D n d : Nat) :
    i^(rotationDegree D n)*(rotatedCoeffB p D n d : R)=
      (coeffB p D n d : R)*i^d := by
  exact rotatedCoeffA_phase i hi (p+1) D n d

/-- This division-free identity gives c=i^(-(N-1))C(ix), including N=0:
i^(N+1)c=-C(ix). The extra sign is essential at that boundary. -/
theorem rotatedCoeffC_phase {R : Type*} [CommRing R] (i : R) (hi : i^2=-1)
    (p D n d : Nat) (hD : 1≤D) :
    i^(rotationDegree D n+1)*(rotatedCoeffC p D n d : R)=
      -(coeffC p D n d : R)*i^d := by
  by_cases hn : n=0
  · simp [rotatedCoeffC, coeffC, hn]
  by_cases hs : coefficientSupport D (n-1) d
  · have hp := quarterTurn_phase i hi (rotationDegree D n+1) d
      ((rotationDegree D n+1-d)/2) (support_c_rotation_equation D n d hD hn hs)
    simp only [rotatedCoeffC, cRotationSign, Int.cast_mul, Int.cast_pow,
      Int.cast_neg, Int.cast_one]
    rw [pow_succ (-1 : R) ((rotationDegree D n+1-d)/2)]
    calc
      i^(rotationDegree D n+1)*((-1 : R)^((rotationDegree D n+1-d)/2)*(-1)*(coeffC p D n d : R)) =
        -(i^(rotationDegree D n+1)*(-1 : R)^((rotationDegree D n+1-d)/2))*(coeffC p D n d : R) := by ring
      _=-(coeffC p D n d : R)*i^d := by rw [hp]; ring
  · simp [rotatedCoeffC, coeffC, hn, kernelCoeff, hs]

/-- The exact common real phase preserves the Euler coefficient identity. -/
theorem rotatedCoeff_euler (p D n d : Nat) :
    ((2*p : Nat) : Int)*rotatedCoeffB p D n d =
      (((2*p : Nat) : Int)+(n : Int)-(D : Int)+(d : Int))*rotatedCoeffA p D n d := by
  have h := congrArg (fun z : Int => rotationSign D n d*z) (kernelCoeff_euler p D n d)
  dsimp [rotatedCoeffA, rotatedCoeffB, coeffA, coeffB]
  simp only [Nat.cast_mul, Nat.cast_ofNat] at h
  nlinarith only [h]

end Schett.KernelCoefficients
