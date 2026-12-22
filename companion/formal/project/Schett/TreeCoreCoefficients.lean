import Schett.TreeThreeType
import Mathlib.RingTheory.MvPowerSeries.Equiv
import Mathlib.Algebra.BigOperators.NatAntidiagonal

/-!
Explicit finite core coefficients. The recurrence is independently defined
and then identified with coefficients of the actual formal core system.
-/
namespace Schett

noncomputable section
attribute [local instance] Classical.propDecidable
set_option backward.isDefEq.respectTransparency false

/-- Positive ordered-binary core recurrence, indexed by its actual internal count. -/
def coreCoefficient {S : Type*} [CommSemiring S] (H : Fin 3 → S) (n : ℕ) (i : Fin 3) : S :=
  match n with
  | 0 => H i
  | n + 1 => ∑ k : Fin (n + 1),
      coreCoefficient H k.val (leftType i) * coreCoefficient H (n - k.val) (rightType i)
termination_by n
decreasing_by all_goals omega

@[simp] theorem coreCoefficient_zero {S : Type*} [CommSemiring S] (H : Fin 3 → S) (i : Fin 3) :
    coreCoefficient H 0 i = H i := by rw [coreCoefficient]

theorem coreCoefficient_succ {S : Type*} [CommSemiring S] (H : Fin 3 → S) (n : ℕ) (i : Fin 3) :
    coreCoefficient H (n + 1) i = ∑ k : Fin (n + 1),
      coreCoefficient H k.val (leftType i) * coreCoefficient H (n - k.val) (rightType i) := by
  rw [coreCoefficient]

/-- Any formal quadratic core solution has precisely the independently defined finite coefficients. -/
theorem coreCoefficient_of_system {S : Type*} [CommSemiring S]
    (H : Fin 3 → S) (F : Fin 3 → PowerSeries S)
    (hF : ∀ i, F i = PowerSeries.C (H i) + PowerSeries.X * F (leftType i) * F (rightType i)) :
    ∀ n i, PowerSeries.coeff n (F i) = coreCoefficient H n i := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro i
    cases n with
    | zero =>
      rw [hF i, map_add, PowerSeries.coeff_zero_C, mul_assoc, PowerSeries.coeff_zero_X_mul, add_zero,
        coreCoefficient_zero]
    | succ n =>
      rw [hF i, map_add, PowerSeries.coeff_C_of_ne_zero (Nat.succ_ne_zero n), zero_add,
        mul_assoc, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_mul,
        Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.sum_range, coreCoefficient_succ]
      apply Finset.sum_congr rfl
      intro k _
      rw [ih k.val k.isLt (leftType i), ih (n - k.val) (by omega) (rightType i)]

abbrev splitX (S : Type*) [CommSemiring S] := MvPowerSeries.finSuccEquiv S 1

section ActualCore

variable {R : Type*} [CommRing R] [Algebra ℚ R]

theorem pureU_outer_constant (u v w : R) :
    splitX R (pureU u v w) = PowerSeries.C (PowerSeries.constantCoeff (splitX R (pureU u v w))) := by
  apply PowerSeries.ext
  intro k
  by_cases hk : k = 0
  · subst k
    simp
  · rw [PowerSeries.coeff_C_of_ne_zero hk]
    apply MvPowerSeries.ext
    intro d
    rw [MvPowerSeries.coeff_coeff_finSuccEquiv]
    change (if (d.cons k) 0 = 0 then ZeCoeff u v w 0 ((d.cons k) 1) else 0) = 0
    simp [hk]

theorem pureV_outer_constant (u v w : R) :
    splitX R (pureV u v w) = PowerSeries.C (PowerSeries.constantCoeff (splitX R (pureV u v w))) :=
  pureU_outer_constant v u w

theorem pureW_outer_constant (u v w : R) :
    splitX R (pureW u v w) = PowerSeries.C (PowerSeries.constantCoeff (splitX R (pureW u v w))) := by
  have hY : splitX R (MvPowerSeries.X (1 : Fin 2)) = PowerSeries.C (MvPowerSeries.X (0 : Fin 1)) :=
    MvPowerSeries.finSuccEquiv_X_succ (R := R) (0 : Fin 1)
  let U := PowerSeries.constantCoeff (splitX R (pureU u v w))
  let V := PowerSeries.constantCoeff (splitX R (pureV u v w))
  have hW : splitX R (pureW u v w) = PowerSeries.C (MvPowerSeries.C w + MvPowerSeries.X (0 : Fin 1) * U * V) := by
    conv_lhs =>
      unfold pureW
      rw [map_add, map_mul, map_mul, MvPowerSeries.finSuccEquiv_C, hY,
        pureU_outer_constant, pureV_outer_constant]
    change PowerSeries.C (MvPowerSeries.C w) + PowerSeries.C (MvPowerSeries.X (0 : Fin 1)) *
      PowerSeries.C U * PowerSeries.C V = PowerSeries.C (MvPowerSeries.C w + MvPowerSeries.X (0 : Fin 1) * U * V)
    rw [map_add, map_mul, map_mul]
  rw [hW, PowerSeries.constantCoeff_C]

theorem pureStates_outer_constant (u v w : R) (i : Fin 3) :
    splitX R (pureStates u v w i) =
      PowerSeries.C (PowerSeries.constantCoeff (splitX R (pureStates u v w i))) := by
  fin_cases i
  · exact pureU_outer_constant u v w
  · exact pureV_outer_constant u v w
  · exact pureW_outer_constant u v w

/-- The actual pure y-series serving as leaves of the label-1 core. -/
def innerPureLeaves (u v w : R) (i : Fin 3) : MvPowerSeries (Fin 1) R :=
  PowerSeries.constantCoeff (splitX R (pureStates u v w i))

def outerFullStates (u v w : R) (i : Fin 3) : PowerSeries (MvPowerSeries (Fin 1) R) :=
  splitX R (fullStates u v w i)

theorem outerFullStates_system (u v w : R) : ∀ i : Fin 3,
    outerFullStates u v w i = PowerSeries.C (innerPureLeaves u v w i) + PowerSeries.X *
      outerFullStates u v w (leftType i) * outerFullStates u v w (rightType i) := by
  intro i
  have h := congrArg (splitX R) (fullStates_system u v w i)
  have hX : splitX R (MvPowerSeries.X (0 : Fin 2)) = PowerSeries.X := MvPowerSeries.finSuccEquiv_X_zero
  simp only [map_add, map_mul, hX] at h
  rw [pureStates_outer_constant] at h
  exact h

/-- Every x-core coefficient is the finite independently defined binary-core polynomial in actual pure leaves. -/
theorem outerFullStates_coeff (u v w : R) (a : ℕ) (i : Fin 3) :
    PowerSeries.coeff a (outerFullStates u v w i) = coreCoefficient (innerPureLeaves u v w) a i :=
  coreCoefficient_of_system _ _ (outerFullStates_system u v w) a i

theorem cons_single_xyGrade (a b : ℕ) :
    (Finsupp.single (0 : Fin 1) b).cons a = xyGrade a b := by
  ext j
  fin_cases j
  · simp [xyGrade]
  · change (Finsupp.cons a (Finsupp.single (0 : Fin 1) b)) (Fin.succ (0 : Fin 1)) = xyGrade a b (1 : Fin 2)
    rw [Finsupp.cons_succ, Finsupp.single_eq_same, xyGrade_one]

/-- Exact actual-tree core formula, before any Good/binomial closed coefficient evaluation. -/
theorem Ze_coeff_eq_coreCoefficient (u v w : R) (a b : ℕ) :
    MvPowerSeries.coeff (xyGrade a b) (Ze u v w) =
      MvPowerSeries.coeff (Finsupp.single (0 : Fin 1) b)
        (coreCoefficient (innerPureLeaves u v w) a 0) := by
  have h := congrArg (MvPowerSeries.coeff (Finsupp.single (0 : Fin 1) b)) (outerFullStates_coeff u v w a 0)
  change MvPowerSeries.coeff (Finsupp.single (0 : Fin 1) b)
    (PowerSeries.coeff a (splitX R (fullStates u v w 0))) = _ at h
  rw [MvPowerSeries.coeff_coeff_finSuccEquiv, cons_single_xyGrade] at h
  exact h

end ActualCore

end
end Schett
