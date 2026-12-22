import Schett.TreeGeometric
import Mathlib.Tactic.FinCases

/-!
Algebraic three-type pure/core substitution derived from the actual original
plane-tree generating functions. The auxiliary third states are explicit
series, rather than assumed counting correspondences.
-/
namespace Schett

noncomputable section
attribute [local instance] Classical.propDecidable
set_option backward.isDefEq.respectTransparency false

variable {R : Type*} [CommRing R] [Algebra ℚ R]

def rationalHalf : R := algebraMap ℚ R (1 / 2)

theorem rationalHalf_add : (rationalHalf : R) + rationalHalf = 1 := by
  unfold rationalHalf
  rw [← map_add, show (1 / 2 : ℚ) + 1 / 2 = 1 by norm_num, map_one]

def pureU (u v w : R) : MvPowerSeries (Fin 2) R := pureRootSeries u v w
def pureV (u v w : R) : MvPowerSeries (Fin 2) R := pureRootSeries v u w
def pureW (u v w : R) : MvPowerSeries (Fin 2) R :=
  MvPowerSeries.C w + MvPowerSeries.X (1 : Fin 2) * pureU u v w * pureV u v w

def fullW (u v w : R) : MvPowerSeries (Fin 2) R :=
  pureW u v w + MvPowerSeries.X (0 : Fin 2) * Ze u v w * Zo u v w

theorem pureU_swap (u v w : R) : pureU v u w = pureV u v w := rfl
theorem pureV_swap (u v w : R) : pureV v u w = pureU u v w := rfl

theorem pureW_swap (u v w : R) : pureW v u w = pureW u v w := by
  unfold pureW pureU pureV
  ring

theorem fullW_swap (u v w : R) : fullW v u w = fullW u v w := by
  rw [fullW, pureW_swap]
  change pureW u v w + MvPowerSeries.X (0 : Fin 2) * Zo u v w * Ze u v w = _
  unfold fullW
  ring

/-- The two actual pure root states, with their original restored label-2 roots. -/
theorem Bo_eq_y_pureV (u v w : R) :
    Bo u v w = MvPowerSeries.X (1 : Fin 2) * pureV u v w := Be_eq_y_pureRoot v u w

theorem Be_eq_y_pureU (u v w : R) :
    Be u v w = MvPowerSeries.X (1 : Fin 2) * pureU u v w := Be_eq_y_pureRoot u v w

theorem pureU_denominator (u v w : R) :
    pureU u v w * (1 - Bo u v w ^ 2) = MvPowerSeries.C u + MvPowerSeries.C w * Bo u v w := by
  letI : TopologicalSpace R := ⊥
  letI : DiscreteTopology R := ⟨rfl⟩
  exact pureRoot_mul_denominator u v w rationalHalf rationalHalf_add

/-- The actual pure series satisfy the symmetric binary three-type equation. -/
theorem pureU_three_type (u v w : R) :
    pureU u v w = MvPowerSeries.C u +
      MvPowerSeries.X (1 : Fin 2) * pureV u v w * pureW u v w := by
  have h := pureU_denominator u v w
  rw [Bo_eq_y_pureV] at h
  calc
    _ = pureU u v w * (1 - (MvPowerSeries.X (1 : Fin 2) * pureV u v w) ^ 2) +
        pureU u v w * (MvPowerSeries.X (1 : Fin 2) * pureV u v w) ^ 2 := by ring
    _ = (MvPowerSeries.C u + MvPowerSeries.C w * (MvPowerSeries.X (1 : Fin 2) * pureV u v w)) +
        pureU u v w * (MvPowerSeries.X (1 : Fin 2) * pureV u v w) ^ 2 := by rw [h]
    _ = _ := by unfold pureW; ring

theorem pureV_three_type (u v w : R) :
    pureV u v w = MvPowerSeries.C v +
      MvPowerSeries.X (1 : Fin 2) * pureU u v w * pureW u v w := by
  have h := pureU_three_type v u w
  rw [pureW_swap] at h
  exact h

/-- The third pure state has its required original w-leaf and y-internal term. -/
theorem pureW_three_type (u v w : R) :
    pureW u v w = MvPowerSeries.C w +
      MvPowerSeries.X (1 : Fin 2) * pureU u v w * pureV u v w := rfl

theorem pureW_denominator (u v w : R) :
    pureW u v w * (1 - Bo u v w ^ 2) = MvPowerSeries.C w + MvPowerSeries.C u * Bo u v w := by
  have hU := pureU_denominator u v w
  have hW : pureW u v w = MvPowerSeries.C w + pureU u v w * Bo u v w := by
    rw [Bo_eq_y_pureV]
    unfold pureW
    ring
  rw [hW]
  calc
    _ = MvPowerSeries.C w * (1 - Bo u v w ^ 2) + Bo u v w *
        (pureU u v w * (1 - Bo u v w ^ 2)) := by ring
    _ = MvPowerSeries.C w * (1 - Bo u v w ^ 2) + Bo u v w *
        (MvPowerSeries.C u + MvPowerSeries.C w * Bo u v w) := by rw [hU]
    _ = _ := by ring

/-- The label-2 forest denominator cancels as an actual unit, retaining every root correction. -/
theorem Ze_reduced_denominator (u v w : R) :
    Ze u v w * (1 - (MvPowerSeries.X (0 : Fin 2) * Zo u v w) ^ 2) =
      pureU u v w + (MvPowerSeries.X (0 : Fin 2) * Zo u v w) * pureW u v w := by
  letI : TopologicalSpace R := ⊥
  letI : DiscreteTopology R := ⟨rfl⟩
  have hZ := Ze_mul_denominator u v w rationalHalf rationalHalf_add
  have hU := pureU_denominator u v w
  have hW := pureW_denominator u v w
  have h : (Ze u v w * (1 - (MvPowerSeries.X (0 : Fin 2) * Zo u v w) ^ 2)) * (1 - Bo u v w ^ 2) =
      (pureU u v w + (MvPowerSeries.X (0 : Fin 2) * Zo u v w) * pureW u v w) * (1 - Bo u v w ^ 2) := by
    calc
      _ = MvPowerSeries.C u * (1 + (MvPowerSeries.X (0 : Fin 2) * Zo u v w) * Bo u v w) +
          MvPowerSeries.C w * ((MvPowerSeries.X (0 : Fin 2) * Zo u v w) + Bo u v w) := by simpa only [mul_assoc] using hZ
      _ = (MvPowerSeries.C u + MvPowerSeries.C w * Bo u v w) +
          (MvPowerSeries.X (0 : Fin 2) * Zo u v w) * (MvPowerSeries.C w + MvPowerSeries.C u * Bo u v w) := by ring
      _ = _ := by rw [← hU, ← hW]; ring
  have hi := congrArg (fun T => T * inverseOne (1 - Bo u v w ^ 2)) h
  have hD : MvPowerSeries.constantCoeff (1 - Bo u v w ^ 2) = 1 := by simp
  simp only [mul_assoc, mul_inverseOne _ hD, mul_one] at hi
  simpa only [mul_assoc] using hi

/-- The actual two-label root series is the type-0 core equation with actual pure states as leaves. -/
theorem Ze_core_three_type (u v w : R) :
    Ze u v w = pureU u v w + MvPowerSeries.X (0 : Fin 2) * Zo u v w * fullW u v w := by
  have h := Ze_reduced_denominator u v w
  calc
    _ = Ze u v w * (1 - (MvPowerSeries.X (0 : Fin 2) * Zo u v w) ^ 2) +
        Ze u v w * (MvPowerSeries.X (0 : Fin 2) * Zo u v w) ^ 2 := by ring
    _ = (pureU u v w + (MvPowerSeries.X (0 : Fin 2) * Zo u v w) * pureW u v w) +
        Ze u v w * (MvPowerSeries.X (0 : Fin 2) * Zo u v w) ^ 2 := by rw [h]
    _ = _ := by unfold fullW; ring

theorem Zo_core_three_type (u v w : R) :
    Zo u v w = pureV u v w + MvPowerSeries.X (0 : Fin 2) * Ze u v w * fullW u v w := by
  have h := Ze_core_three_type v u w
  rw [fullW_swap] at h
  exact h

theorem fullW_core_three_type (u v w : R) :
    fullW u v w = pureW u v w + MvPowerSeries.X (0 : Fin 2) * Ze u v w * Zo u v w := rfl

/-- A quadratic formal system with one positive-degree internal marker has a unique solution. -/
theorem quadratic_formal_system_unique {σ ι S : Type*} [CommRing S]
    (z : σ) (left right : ι → ι) (H F G : ι → MvPowerSeries σ S)
    (hF : ∀ i, F i = H i + MvPowerSeries.X z * F (left i) * F (right i))
    (hG : ∀ i, G i = H i + MvPowerSeries.X z * G (left i) * G (right i)) : F = G := by
  classical
  have hdiv : ∀ n : ℕ, ∀ i, MvPowerSeries.X z ^ n ∣ F i - G i := by
    intro n
    induction n with
    | zero => intro i; simp
    | succ n ih =>
      intro i
      obtain ⟨P, hP⟩ := ih (left i)
      obtain ⟨Q, hQ⟩ := ih (right i)
      refine ⟨P * F (right i) + G (left i) * Q, ?_⟩
      calc
        F i - G i = MvPowerSeries.X z *
            ((F (left i) - G (left i)) * F (right i) + G (left i) * (F (right i) - G (right i))) := by
          rw [hF i, hG i]
          ring
        _ = MvPowerSeries.X z ^ (n + 1) * (P * F (right i) + G (left i) * Q) := by
          rw [hP, hQ, pow_succ]
          ring
  funext i
  apply MvPowerSeries.ext
  intro d
  have hc := (MvPowerSeries.X_pow_dvd_iff.mp (hdiv (d z + 1) i)) d (by omega)
  simpa only [map_sub, sub_eq_zero] using hc

/-- The only zero-label-multiset block forest has both child blocks empty. -/
def emptyBlockForest : BlockForest 0 0 := ⟨([], []), by simp [blockOnes, blockTwos]⟩

theorem blockForest_zero_eq (P : BlockForest 0 0) : P = emptyBlockForest := by
  apply Subtype.ext
  apply Prod.ext
  · have h := P.first_length_le
    exact List.length_eq_zero_iff.mp (by omega)
  · have h := P.second_length_le
    exact List.length_eq_zero_iff.mp (by omega)

/-- The original empty-child tree contributes exactly its even-root leaf weight. -/
theorem ZeCoeff_zero_zero {S : Type*} [CommSemiring S] (u v w : S) : ZeCoeff u v w 0 0 = u := by
  letI : Unique (BlockForest 0 0) := { default := emptyBlockForest, uniq := blockForest_zero_eq }
  have he0 : Even (0 : ℕ) := ⟨0, rfl⟩
  rw [ZeCoeff_eq_blocks, Fintype.sum_unique]
  rw [blockForest_zero_eq (default : BlockForest 0 0)]
  simp [emptyBlockForest, childrenOddWeight, he0]

@[simp] theorem constantCoeff_Ze {S : Type*} [CommSemiring S] (u v w : S) :
    MvPowerSeries.constantCoeff (Ze u v w) = u := by
  change ZeCoeff u v w 0 0 = u
  exact ZeCoeff_zero_zero u v w

@[simp] theorem constantCoeff_Zo {S : Type*} [CommSemiring S] (u v w : S) :
    MvPowerSeries.constantCoeff (Zo u v w) = v := constantCoeff_Ze v u w

@[simp] theorem constantCoeff_pureU (u v w : R) : MvPowerSeries.constantCoeff (pureU u v w) = u := by
  change (if (0 : ℕ) = 0 then ZeCoeff u v w 0 0 else 0) = u
  simpa using ZeCoeff_zero_zero u v w

@[simp] theorem constantCoeff_pureV (u v w : R) : MvPowerSeries.constantCoeff (pureV u v w) = v :=
  constantCoeff_pureU v u w

@[simp] theorem constantCoeff_pureW (u v w : R) : MvPowerSeries.constantCoeff (pureW u v w) = w := by
  simp [pureW]

@[simp] theorem constantCoeff_fullW (u v w : R) : MvPowerSeries.constantCoeff (fullW u v w) = w := by
  simp [fullW]

/-- Actual pure binary states, in their fixed type order. -/
def pureStates (u v w : R) : Fin 3 → MvPowerSeries (Fin 2) R := ![pureU u v w, pureV u v w, pureW u v w]
def fullStates (u v w : R) : Fin 3 → MvPowerSeries (Fin 2) R := ![Ze u v w, Zo u v w, fullW u v w]
def leftType : Fin 3 → Fin 3 := ![1, 0, 0]
def rightType : Fin 3 → Fin 3 := ![2, 2, 1]
def leafStates (u v w : R) : Fin 3 → MvPowerSeries (Fin 2) R := ![MvPowerSeries.C u, MvPowerSeries.C v, MvPowerSeries.C w]

/-- A compact formal interface for the actual pure three-type solution. -/
theorem pureStates_system (u v w : R) : ∀ i : Fin 3,
    pureStates u v w i = leafStates u v w i + MvPowerSeries.X (1 : Fin 2) *
      pureStates u v w (leftType i) * pureStates u v w (rightType i) := by
  intro i
  fin_cases i
  · exact pureU_three_type u v w
  · exact pureV_three_type u v w
  · exact pureW_three_type u v w

/-- Actual core substitution, retaining the same pure leaf series on all three legs. -/
theorem fullStates_system (u v w : R) : ∀ i : Fin 3,
    fullStates u v w i = pureStates u v w i + MvPowerSeries.X (0 : Fin 2) *
      fullStates u v w (leftType i) * fullStates u v w (rightType i) := by
  intro i
  fin_cases i
  · exact Ze_core_three_type u v w
  · exact Zo_core_three_type u v w
  · exact fullW_core_three_type u v w

/-- Any proposed pure-model series satisfying the proved system equals the actual series. -/
theorem pureStates_unique (u v w : R) (F : Fin 3 → MvPowerSeries (Fin 2) R)
    (hF : ∀ i, F i = leafStates u v w i + MvPowerSeries.X (1 : Fin 2) * F (leftType i) * F (rightType i)) :
    F = pureStates u v w :=
  quadratic_formal_system_unique 1 leftType rightType _ F _ hF (pureStates_system u v w)

/-- Any exact core-model solution with these actual pure leaves equals original two-label tree counts. -/
theorem fullStates_unique (u v w : R) (F : Fin 3 → MvPowerSeries (Fin 2) R)
    (hF : ∀ i, F i = pureStates u v w i + MvPowerSeries.X (0 : Fin 2) * F (leftType i) * F (rightType i)) :
    F = fullStates u v w :=
  quadratic_formal_system_unique 0 leftType rightType _ F _ hF (fullStates_system u v w)

end
end Schett
