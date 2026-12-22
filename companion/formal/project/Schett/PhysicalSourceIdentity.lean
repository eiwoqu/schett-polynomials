import Schett.PhysicalMarkedOperator
import Schett.ActualCorrelatedSource
import Schett.ActualPhysicalOutput
import Schett.PhysicalMeixnerIdentities

/-! Exact source-to-output algebra, retaining the pre-contiguous physical Y. -/
namespace Schett.PhysicalSourceIdentity

open Polynomial Finset
open Schett.PhysicalMarkedOperator

abbrev Bivar := Option Unit
abbrev MarkerPoly := (ℂ[X])[X]

/-- Canonical polynomial rho/lambda coordinates for the actual bivariate source. -/
noncomputable def bivarToMarker : MvPolynomial Bivar ℂ→ₐ[ℂ]MarkerPoly :=
  MvPolynomial.aeval (fun i=>Option.elim i (C (X : ℂ[X])) (fun _=>(X : MarkerPoly)))

/-- The pre-contiguous physical Y from the manuscript, before the marked
three-term rewrite. M is the actual R/n! functional calculus; negative
indices are zero. Exterior tree/forest normalization is not included. -/
noncomputable def Y_layers (p m c : ℕ) (B : ℂ) (h j : MarkerPoly) : ℂ[X] :=
  ∑ ell∈range (m+1), (
    C B*applyM p (p : ℝ) ((c : ℤ)-(ell : ℤ)) (h.coeff ell)+
    X*applyM (p-2) (p : ℝ) ((c : ℤ)-(ell : ℤ)) (j.coeff ell)-
    C 4*applyM p ((p : ℝ)+2) ((c : ℤ)-(ell : ℤ)-2) (X*j.coeff ell))

@[simp] theorem bivarToMarker_rho : bivarToMarker (MvPolynomial.X (none : Bivar))=C (X : ℂ[X]) := by
  simp [bivarToMarker]

@[simp] theorem bivarToMarker_marker : bivarToMarker (MvPolynomial.X (some () : Bivar))=(X : MarkerPoly) := by
  simp [bivarToMarker]

/-- Ordinary lambda differentiation is the actual marker partial derivative. -/
theorem marker_derivative (G : MvPolynomial Bivar ℂ) :
    bivarToMarker (MvPolynomial.pderiv (some ()) G)=(bivarToMarker G).derivative := by
  induction G using MvPolynomial.induction_on with
  | C a => simp [bivarToMarker, Polynomial.algebraMap_apply]
  | add G H hG hH => simp only [map_add, hG, hH]
  | mul_X G i hG =>
    simp only [MvPolynomial.pderiv_mul, map_add, map_mul, hG, Polynomial.derivative_mul]
    cases i with
    | none => simp
    | some u => cases u; simp

@[simp] theorem bivarToMarker_C (a : ℂ) :
    bivarToMarker (MvPolynomial.C a)=C (C a) := by
  simp [bivarToMarker, Polynomial.algebraMap_apply]

/-- Rho differentiation commutes with extracting each actual marker layer. -/
theorem rho_derivative_coeff (G : MvPolynomial Bivar ℂ) (k : ℕ) :
    (bivarToMarker (MvPolynomial.pderiv none G)).coeff k=
      ((bivarToMarker G).coeff k).derivative := by
  induction G using MvPolynomial.induction_on generalizing k with
  | C a =>
    by_cases hk : k=0
    · subst k
      simp
    · simp only [MvPolynomial.pderiv_C, map_zero, coeff_zero, bivarToMarker_C, coeff_C, ite_eq_right hk]
  | add G H hG hH => simp only [map_add, coeff_add, hG, hH]
  | mul_X G i hG =>
    simp only [MvPolynomial.pderiv_mul, map_add, map_mul]
    cases i with
    | none =>
      simp only [MvPolynomial.pderiv_X_self, map_one, bivarToMarker_rho,
        mul_one, coeff_add, coeff_mul_C, hG, Polynomial.derivative_mul,
        Polynomial.derivative_X, mul_one]
    | some u =>
      cases u
      cases k with
      | zero => simp
      | succ k => simp [hG]

def bivarIndex (i : Bivar) : Fin 3 := Option.elim i 0 (fun _=>1)

/-- Canonical actual h+y*ell source in the operator's rho/lambda/y order. -/
noncomputable def pencilFin3 (h ell : MvPolynomial Bivar ℂ) : MvPolynomial (Fin 3) ℂ :=
  MvPolynomial.rename bivarIndex h+MvPolynomial.X 2*MvPolynomial.rename bivarIndex ell

theorem sourceToNested_rename (G : MvPolynomial Bivar ℂ) :
    sourceToNested (MvPolynomial.rename bivarIndex G)=C (bivarToMarker G) := by
  induction G using MvPolynomial.induction_on with
  | C a => simp [sourceToNested, bivarToMarker, Polynomial.algebraMap_apply]
  | add G H hG hH => simp only [map_add, hG, hH]
  | mul_X G i hG =>
    simp only [map_mul, MvPolynomial.rename_X, hG]
    cases i with
    | none => simp [sourceToNested, bivarIndex]
    | some u => cases u; simp [sourceToNested, bivarIndex]

theorem sourceToNested_pencil (h ell : MvPolynomial Bivar ℂ) :
    sourceToNested (pencilFin3 h ell)=C (bivarToMarker h)+X*C (bivarToMarker ell) := by
  simp only [pencilFin3, map_add, map_mul, sourceToNested_rename]
  simp [sourceToNested]

theorem markedFull_pencil (p m c : ℕ) (a0 : ℂ) (h ell : MvPolynomial Bivar ℂ) :
    markedFull p m c a0 (sourceToNested (pencilFin3 h ell))=
      markedOperator p m c a0 (bivarToMarker h) (bivarToMarker ell) := by
  rw [sourceToNested_pencil]
  simp [markedFull]

theorem operatorMap_pencil_output (p m c : ℕ) (a0 : ℂ) (h ell : MvPolynomial Bivar ℂ) :
    MvPolynomial.uniqueAlgEquiv ℂ (Fin 1) (operatorMap p m c a0 (pencilFin3 h ell))=
      markedOperator p m c a0 (bivarToMarker h) (bivarToMarker ell) := by
  rw [operatorMap_toPolynomial, markedFull_pencil]

theorem physical_j_layer (a b i k : ℕ) :
    X*(bivarToMarker (Schett.ActualCorrelatedSource.physicalJ a b i)).coeff k=
      C ((Schett.PhysicalParameters.gamma a b i : ℂ)+(k : ℂ))*
        (bivarToMarker (Schett.ActualCorrelatedSource.physicalH a b i)).coeff k := by
  have h := congrArg (fun G=> (bivarToMarker G).coeff k)
    (Schett.ActualCorrelatedSource.physicalJ_numerator a b i)
  simp only [map_add, map_mul, bivarToMarker_C, Schett.CorrelatedHomogeneousLift.rho,
    Schett.CorrelatedHomogeneousLift.marker, bivarToMarker_rho, bivarToMarker_marker,
    marker_derivative, coeff_C_mul, coeff_add, Schett.KernelEuler.coeff_X_derivative] at h
  rw [h]
  simp only [map_add, Polynomial.C_eq_natCast]
  ring

theorem physical_L_layer (a b i k : ℕ) :
    (bivarToMarker (Schett.ActualCorrelatedSource.physicalL a b i)).coeff k=
      Schett.FiniteDifferentialTransfer.vectorField (Schett.PhysicalParameters.weight a b i)
        ((bivarToMarker (Schett.ActualCorrelatedSource.physicalH a b i)).coeff k)-
      (X^2+1)*(bivarToMarker (Schett.ActualCorrelatedSource.physicalJ a b i)).coeff k := by
  rw [Schett.ActualCorrelatedSource.physicalL_identity]
  simp only [map_add, map_sub, map_mul, map_pow, map_one, bivarToMarker_C,
    Schett.CorrelatedHomogeneousLift.rho, bivarToMarker_rho]
  simp only [← Polynomial.C_pow, ← Polynomial.C_1, ← Polynomial.C_sub,
    ← Polynomial.C_add, ← Polynomial.C_mul]
  simp only [coeff_sub, coeff_add, coeff_C_mul, rho_derivative_coeff]
  rfl

theorem physical_pencil_eq (a b i : ℕ) :
    Schett.ActualCorrelatedSource.physicalPencil a b i=
      pencilFin3 (Schett.ActualCorrelatedSource.physicalH a b i)
        (Schett.ActualCorrelatedSource.physicalL a b i) := by
  have hi : Schett.ActualCorrelatedSource.pencilIndex ∘ some=bivarIndex := by
    funext q
    cases q with
    | none => rfl
    | some u => cases u; rfl
  simp only [Schett.ActualCorrelatedSource.physicalPencil,
    Schett.ActualCorrelatedSource.physicalPencilOption, map_add, map_mul,
    MvPolynomial.rename_X, MvPolynomial.rename_rename, hi,
    Schett.ActualCorrelatedSource.pencilIndex, pencilFin3]

/-- The pre-contiguous physical layer sum is the literal marked operator.
All coefficient changes follow from the actual source identities and the
normalized spectral recurrence, rather than being assumptions. -/
theorem physical_Y_layers_eq_marked (a b i : ℕ) (ha : 0<a)
    (hsupport : i+1≤(a+b)/2) :
    Y_layers (Schett.PhysicalParameters.weight a b i)
      (Schett.PhysicalParameters.markerDegree a b i)
      (Schett.PhysicalParameters.extractIndex a b i)
      (Schett.PhysicalParameters.oddCount a b i : ℂ)
      (bivarToMarker (Schett.ActualCorrelatedSource.physicalH a b i))
      (bivarToMarker (Schett.ActualCorrelatedSource.physicalJ a b i))=
    markedOperator (Schett.PhysicalParameters.weight a b i)
      (Schett.PhysicalParameters.markerDegree a b i)
      (Schett.PhysicalParameters.extractIndex a b i)
      (2*(Schett.PhysicalParameters.removed a b i : ℂ)+1-
        (Schett.PhysicalParameters.alpha a : ℂ))
      (bivarToMarker (Schett.ActualCorrelatedSource.physicalH a b i))
      (bivarToMarker (Schett.ActualCorrelatedSource.physicalL a b i)) := by
  have hids := Schett.PhysicalParameters.original_parameter_identities a b i ha hsupport
  rcases hids with ⟨_,_,_,_,_,_,_,_,hpositive,_,_,hodd,_,_,hm,_⟩
  have hp : 2≤Schett.PhysicalParameters.weight a b i := by
    unfold Schett.PhysicalParameters.weight Schett.PhysicalParameters.kappa
    omega
  have hbase : (Schett.PhysicalParameters.oddCount a b i : ℂ)+
      (Schett.PhysicalParameters.gamma a b i : ℂ)-
      (Schett.PhysicalParameters.extractIndex a b i : ℂ)=
      2*(Schett.PhysicalParameters.removed a b i : ℂ)+1-
        (Schett.PhysicalParameters.alpha a : ℂ) := by
    have hc := congrArg (fun n : ℕ=>(n : ℂ)) hodd
    simp only [Schett.PhysicalParameters.kappa, Nat.cast_add, Nat.cast_mul,
      Nat.cast_ofNat, Nat.cast_one] at hc
    linear_combination hc
  have hweight : (Schett.PhysicalParameters.weight a b i : ℂ)-
      2*(Schett.PhysicalParameters.gamma a b i : ℂ)=
      2*((Schett.PhysicalParameters.markerDegree a b i+1 : ℕ) : ℂ) := by
    rw [hm]
    simp only [Schett.PhysicalParameters.weight, Schett.PhysicalParameters.kappa,
      Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
    ring
  unfold Y_layers markedOperator
  apply Finset.sum_congr rfl
  intro k hk
  rw [physical_L_layer]
  have h := Schett.PhysicalMeixnerIdentities.contiguous_layer _ hp
    ((Schett.PhysicalParameters.extractIndex a b i : ℤ)-(k : ℤ))
    (Schett.PhysicalParameters.oddCount a b i : ℂ)
    ((Schett.PhysicalParameters.gamma a b i : ℂ)+(k : ℂ))
    _ _ (physical_j_layer a b i k)
  have ha0 : (Schett.PhysicalParameters.oddCount a b i : ℂ)+
      ((Schett.PhysicalParameters.gamma a b i : ℂ)+(k : ℂ))-
      (((Schett.PhysicalParameters.extractIndex a b i : ℤ)-(k : ℤ) : ℤ) : ℂ)=
      (2*(Schett.PhysicalParameters.removed a b i : ℂ)+1-
        (Schett.PhysicalParameters.alpha a : ℂ))+2*(k : ℂ) := by
    push_cast
    linear_combination hbase
  have hb0 : (Schett.PhysicalParameters.weight a b i : ℂ)-
      2*((Schett.PhysicalParameters.gamma a b i : ℂ)+(k : ℂ))=
      2*((((Schett.PhysicalParameters.markerDegree a b i+1 : ℕ) : ℂ))-(k : ℂ)) := by
    linear_combination hweight
  rw [ha0, hb0] at h
  exact h

/-- Exact literal operator output, identified with the independently defined
pre-contiguous Y; no source/output equality is assumed. -/
theorem physical_operator_output_eq_Y_layers (a b i : ℕ) (ha : 0<a)
    (hsupport : i+1≤(a+b)/2) :
    MvPolynomial.uniqueAlgEquiv ℂ (Fin 1)
      (operatorMap (Schett.PhysicalParameters.weight a b i)
        (Schett.PhysicalParameters.markerDegree a b i)
        (Schett.PhysicalParameters.extractIndex a b i)
        (2*(Schett.PhysicalParameters.removed a b i : ℂ)+1-
          (Schett.PhysicalParameters.alpha a : ℂ))
        (Schett.ActualCorrelatedSource.physicalPencil a b i))=
    Y_layers (Schett.PhysicalParameters.weight a b i)
      (Schett.PhysicalParameters.markerDegree a b i)
      (Schett.PhysicalParameters.extractIndex a b i)
      (Schett.PhysicalParameters.oddCount a b i : ℂ)
      (bivarToMarker (Schett.ActualCorrelatedSource.physicalH a b i))
      (bivarToMarker (Schett.ActualCorrelatedSource.physicalJ a b i)) := by
  rw [physical_pencil_eq, operatorMap_pencil_output,
    physical_Y_layers_eq_marked a b i ha hsupport]

/-- The independently defined pre-contiguous layer sum equals the actual
stable-or-zero output exported by ActualPhysicalOutput. -/
theorem actualY_eq_Y_layers (a b i : ℕ) (ha : 0<a) (hsupport : i+1≤(a+b)/2) :
    Schett.ActualPhysicalOutput.actualY a b i=
    Y_layers (Schett.PhysicalParameters.weight a b i)
      (Schett.PhysicalParameters.markerDegree a b i)
      (Schett.PhysicalParameters.extractIndex a b i)
      (Schett.PhysicalParameters.oddCount a b i : ℂ)
      (bivarToMarker (Schett.ActualCorrelatedSource.physicalH a b i))
      (bivarToMarker (Schett.ActualCorrelatedSource.physicalJ a b i)) := by
  have hA : (Schett.ActualPhysicalOutput.actualA0 a b i : ℂ)=
      2*(Schett.PhysicalParameters.removed a b i : ℂ)+1-
        (Schett.PhysicalParameters.alpha a : ℂ) := by
    unfold Schett.ActualPhysicalOutput.actualA0
    push_cast
    rfl
  rw [← Schett.ActualPhysicalOutput.actualY_eq_operator_output,
    Schett.ActualPhysicalOutput.actualOutput, hA]
  exact physical_operator_output_eq_Y_layers a b i ha hsupport

end Schett.PhysicalSourceIdentity
