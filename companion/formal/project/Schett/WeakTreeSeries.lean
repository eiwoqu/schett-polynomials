import Schett.WeakForestClasses
import Mathlib.RingTheory.MvPowerSeries.Basic

/-!
Finite-coefficient generating expressions derived from actual tree and block
classes. The three vertex weights distinguish even-depth/even-outdegree,
odd-depth/even-outdegree, and odd-outdegree vertices, including leaves.
-/
namespace Schett

attribute [local instance] Classical.propDecidable
set_option backward.isDefEq.respectTransparency false

namespace RootedClass

noncomputable def oddDegree (C : RootedClass) : ℕ := C.size - C.ee - C.oe

theorem statistics_size (C : RootedClass) : C.ee + C.oe + C.oddDegree = C.size := by
  have h := C.tree.ee_add_oe_le
  change C.tree.ee + C.tree.oe + (C.size - C.tree.ee - C.tree.oe) = C.size
  omega

noncomputable def weightEven {R : Type*} [CommMonoid R] (u v w : R) (C : RootedClass) : R :=
  u ^ C.ee * v ^ C.oe * w ^ C.oddDegree
noncomputable def weightOdd {R : Type*} [CommMonoid R] (u v w : R) (C : RootedClass) : R :=
  v ^ C.ee * u ^ C.oe * w ^ C.oddDegree

end RootedClass

noncomputable def blockOddDegree (P : List RootedClass × List PureClass) : ℕ :=
  (P.1.map RootedClass.oddDegree).sum + (P.2.map fun C => C.val.oddDegree).sum

theorem block_size_statistics (P : List RootedClass × List PureClass) :
    blockOnes P + blockTwos P = blockEE P + blockOE P + blockOddDegree P := by
  have hA : ∀ L : List RootedClass,
      (L.map fun C => C.ones + 1).sum + (L.map RootedClass.twos).sum =
        (L.map RootedClass.ee).sum + (L.map RootedClass.oe).sum + (L.map RootedClass.oddDegree).sum := by
    intro L
    induction L with
    | nil => simp
    | cons C L ih =>
      have hs := C.size_eq
      have ht := C.statistics_size
      simp only [List.map_cons, List.sum_cons]
      omega
  have hB : ∀ L : List PureClass,
      (L.map fun C => C.val.twos + 1).sum =
        (L.map fun C => C.val.ee).sum + (L.map fun C => C.val.oe).sum + (L.map fun C => C.val.oddDegree).sum := by
    intro L
    induction L with
    | nil => simp
    | cons C L ih =>
      have hs := C.val.size_eq
      rw [C.property] at hs
      have ht := C.val.statistics_size
      simp only [List.map_cons, List.sum_cons]
      omega
  have ha := hA P.1
  have hb := hB P.2
  unfold blockOnes blockTwos blockEE blockOE blockOddDegree
  omega

namespace BlockForest

noncomputable def oddDegree {a b : ℕ} (P : BlockForest a b) : ℕ :=
  blockOddDegree P.val + if Even (P.val.1.length + P.val.2.length) then 0 else 1

theorem graft_oddDegree {a b : ℕ} (P : BlockForest a b) :
    (a + b + 1) - P.graft.val.ee - P.graft.val.oe = P.oddDegree := by
  have hs := block_size_statistics P.val
  rw [P.property.1, P.property.2] at hs
  rw [P.graft_ee, P.graft_oe]
  unfold ee oe oddDegree
  by_cases he : Even (P.val.1.length + P.val.2.length)
  · simp only [ite_eq_left he]
    omega
  · simp only [ite_eq_right he]
    omega

end BlockForest

noncomputable def childrenOddWeight {R : Type*} [CommMonoid R]
    (u v w : R) (P : List RootedClass × List PureClass) : R :=
  (P.1.map (RootedClass.weightOdd u v w)).prod *
    (P.2.map fun C => C.val.weightOdd u v w).prod
noncomputable def childrenEvenWeight {R : Type*} [CommMonoid R]
    (u v w : R) (P : List RootedClass × List PureClass) : R :=
  (P.1.map (RootedClass.weightEven u v w)).prod *
    (P.2.map fun C => C.val.weightEven u v w).prod

/-- Ordered component products have precisely the additive vertex exponents proved above. -/
theorem childrenOddWeight_eq {R : Type*} [CommMonoid R] (u v w : R)
    (P : List RootedClass × List PureClass) :
    childrenOddWeight u v w P = v ^ blockEE P * u ^ blockOE P * w ^ blockOddDegree P := by
  have hlist : ∀ L : List RootedClass,
      (L.map (RootedClass.weightOdd u v w)).prod =
        v ^ (L.map RootedClass.ee).sum * u ^ (L.map RootedClass.oe).sum *
          w ^ (L.map RootedClass.oddDegree).sum := by
    intro L
    induction L with
    | nil => simp
    | cons C L ih =>
      simp only [List.map_cons, List.prod_cons, List.sum_cons, ih, RootedClass.weightOdd, pow_add]
      ac_rfl
  have hpure : (P.2.map fun C => C.val.weightOdd u v w).prod =
      v ^ (P.2.map fun C => C.val.ee).sum * u ^ (P.2.map fun C => C.val.oe).sum *
        w ^ (P.2.map fun C => C.val.oddDegree).sum := by
    simpa only [List.map_map, Function.comp_def] using hlist (P.2.map Subtype.val)
  rw [childrenOddWeight, hlist P.1, hpure]
  unfold blockEE blockOE blockOddDegree
  simp only [pow_add]
  ac_rfl

theorem childrenEvenWeight_eq {R : Type*} [CommMonoid R] (u v w : R)
    (P : List RootedClass × List PureClass) :
    childrenEvenWeight u v w P = u ^ blockEE P * v ^ blockOE P * w ^ blockOddDegree P :=
  childrenOddWeight_eq v u w P

/-- Original even-root coefficient, defined by finite actual-tree enumeration. -/
noncomputable def ZeCoeff {R : Type*} [CommSemiring R] (u v w : R) (a b : ℕ) : R :=
  ∑ T : WeakTree a b, u ^ T.val.ee * v ^ T.val.oe * w ^ ((a + b + 1) - T.val.ee - T.val.oe)

/-- Original odd-root coefficient is the same actual tree with its two depth weights exchanged. -/
noncomputable def ZoCoeff {R : Type*} [CommSemiring R] (u v w : R) (a b : ℕ) : R :=
  ZeCoeff v u w a b

/-- The label-2 root is included in the y degree; there is no empty label-2 subtree. -/
noncomputable def BeCoeff {R : Type*} [CommSemiring R] (u v w : R) : ℕ → R
  | 0 => 0
  | b + 1 => ZeCoeff u v w 0 b
noncomputable def BoCoeff {R : Type*} [CommSemiring R] (u v w : R) : ℕ → R
  | 0 => 0
  | b + 1 => ZoCoeff u v w 0 b

@[simp] theorem BeCoeff_zero {R : Type*} [CommSemiring R] (u v w : R) : BeCoeff u v w 0 = 0 := rfl
@[simp] theorem BoCoeff_zero {R : Type*} [CommSemiring R] (u v w : R) : BoCoeff u v w 0 = 0 := rfl

/-- Coefficient-level even-root recurrence with independent ordered child blocks. -/
theorem ZeCoeff_eq_blocks {R : Type*} [CommSemiring R] (u v w : R) (a b : ℕ) :
    ZeCoeff u v w a b = ∑ P : BlockForest a b,
      (if Even (P.val.1.length + P.val.2.length) then u else w) * childrenOddWeight u v w P.val := by
  rw [ZeCoeff, ← BlockForest.sum_graft (fun T : WeakTree a b =>
    u ^ T.val.ee * v ^ T.val.oe * w ^ ((a + b + 1) - T.val.ee - T.val.oe))]
  apply Finset.sum_congr rfl
  intro P _
  rw [P.graft_ee, P.graft_oe]
  have hod := P.graft_oddDegree
  rw [P.graft_ee, P.graft_oe] at hod
  rw [hod, childrenOddWeight_eq]
  unfold BlockForest.ee BlockForest.oe BlockForest.oddDegree
  by_cases he : Even (P.val.1.length + P.val.2.length)
  · simp only [ite_eq_left he, pow_add, pow_one, pow_zero, mul_one]
    ac_rfl
  · simp only [ite_eq_right he, pow_add, pow_one, pow_zero, mul_one]
    ac_rfl

/-- Coefficient-level odd-root recurrence, with the parity weights exchanged. -/
theorem ZoCoeff_eq_blocks {R : Type*} [CommSemiring R] (u v w : R) (a b : ℕ) :
    ZoCoeff u v w a b = ∑ P : BlockForest a b,
      (if Even (P.val.1.length + P.val.2.length) then v else w) * childrenEvenWeight u v w P.val :=
  ZeCoeff_eq_blocks v u w a b

namespace BlockForest

theorem first_nil {b : ℕ} (P : BlockForest 0 b) : P.val.1 = [] := by
  have h := P.property.1
  unfold blockOnes at h
  cases he : P.val.1 with
  | nil => rfl
  | cons C L =>
    rw [he] at h
    simp only [List.map_cons, List.sum_cons] at h
    omega

end BlockForest

/-- An independent ordered list of pure label-2 components, with every restored root counted. -/
def PureBlockForest (b : ℕ) :=
  {L : List PureClass // (L.map fun C => C.val.twos + 1).sum = b}

noncomputable def pureBlockEquiv (b : ℕ) : BlockForest 0 b ≃ PureBlockForest b where
  toFun P := ⟨P.val.2, by
    have h := P.property.2
    have he := P.first_nil
    simpa only [blockTwos, he, List.map_nil, List.sum_nil, Nat.zero_add] using h⟩
  invFun L := ⟨([], L.val), by
    exact ⟨by simp [blockOnes], by simpa only [blockTwos, List.map_nil, List.sum_nil, Nat.zero_add] using L.property⟩⟩
  left_inv P := Subtype.ext (Prod.ext P.first_nil.symm rfl)
  right_inv L := Subtype.ext rfl

instance (b : ℕ) : Finite (PureBlockForest b) := Finite.of_equiv (BlockForest 0 b) (pureBlockEquiv b)
noncomputable instance (b : ℕ) : Fintype (PureBlockForest b) := Fintype.ofFinite _

/-- The exact even-state pure-class root recurrence; the root contributes one y. -/
theorem BeCoeff_succ_eq_pureBlocks {R : Type*} [CommSemiring R] (u v w : R) (b : ℕ) :
    BeCoeff u v w (b + 1) = ∑ L : PureBlockForest b,
      (if Even L.val.length then u else w) * (L.val.map fun C => C.val.weightOdd u v w).prod := by
  change ZeCoeff u v w 0 b = _
  rw [ZeCoeff_eq_blocks]
  rw [← (pureBlockEquiv b).symm.sum_comp (fun P : BlockForest 0 b =>
    (if Even (P.val.1.length + P.val.2.length) then u else w) * childrenOddWeight u v w P.val)]
  apply Finset.sum_congr rfl
  intro L _
  simp [pureBlockEquiv, childrenOddWeight]

/-- The exact odd-state pure-class root recurrence. -/
theorem BoCoeff_succ_eq_pureBlocks {R : Type*} [CommSemiring R] (u v w : R) (b : ℕ) :
    BoCoeff u v w (b + 1) = ∑ L : PureBlockForest b,
      (if Even L.val.length then v else w) * (L.val.map fun C => C.val.weightEven u v w).prod :=
  BeCoeff_succ_eq_pureBlocks v u w b

/-- Formal x,y series whose coefficients are actual even-root tree enumerators. -/
noncomputable def Ze {R : Type*} [CommSemiring R] (u v w : R) : MvPowerSeries (Fin 2) R :=
  fun d => ZeCoeff u v w (d 0) (d 1)
noncomputable def Zo {R : Type*} [CommSemiring R] (u v w : R) : MvPowerSeries (Fin 2) R :=
  fun d => ZoCoeff u v w (d 0) (d 1)

/-- Pure label-2 subtree series includes its root in the y exponent and has no x labels. -/
noncomputable def Be {R : Type*} [CommSemiring R] (u v w : R) : MvPowerSeries (Fin 2) R :=
  fun d => if d 0 = 0 then BeCoeff u v w (d 1) else 0
noncomputable def Bo {R : Type*} [CommSemiring R] (u v w : R) : MvPowerSeries (Fin 2) R :=
  fun d => if d 0 = 0 then BoCoeff u v w (d 1) else 0

@[simp] theorem coeff_Ze {R : Type*} [CommSemiring R] (u v w : R) (d : Fin 2 →₀ ℕ) :
    MvPowerSeries.coeff d (Ze u v w) = ZeCoeff u v w (d 0) (d 1) := rfl
@[simp] theorem coeff_Zo {R : Type*} [CommSemiring R] (u v w : R) (d : Fin 2 →₀ ℕ) :
    MvPowerSeries.coeff d (Zo u v w) = ZoCoeff u v w (d 0) (d 1) := rfl
@[simp] theorem coeff_Be {R : Type*} [CommSemiring R] (u v w : R) (d : Fin 2 →₀ ℕ) :
    MvPowerSeries.coeff d (Be u v w) = if d 0 = 0 then BeCoeff u v w (d 1) else 0 := rfl
@[simp] theorem coeff_Bo {R : Type*} [CommSemiring R] (u v w : R) (d : Fin 2 →₀ ℕ) :
    MvPowerSeries.coeff d (Bo u v w) = if d 0 = 0 then BoCoeff u v w (d 1) else 0 := rfl

@[simp] theorem constantCoeff_Be {R : Type*} [CommSemiring R] (u v w : R) :
    MvPowerSeries.constantCoeff (Be u v w) = 0 := by
  change (if (0 : Fin 2 →₀ ℕ) 0 = 0 then BeCoeff u v w ((0 : Fin 2 →₀ ℕ) 1) else 0) = 0
  simp

@[simp] theorem constantCoeff_Bo {R : Type*} [CommSemiring R] (u v w : R) :
    MvPowerSeries.constantCoeff (Bo u v w) = 0 := by
  change (if (0 : Fin 2 →₀ ℕ) 0 = 0 then BoCoeff u v w ((0 : Fin 2 →₀ ℕ) 1) else 0) = 0
  simp

/-- Label-1 child series also has zero constant coefficient because its restored root carries x. -/
@[simp] theorem constantCoeff_xZo {R : Type*} [CommSemiring R] (u v w : R) :
    MvPowerSeries.constantCoeff (MvPowerSeries.X (0 : Fin 2) * Zo u v w) = 0 := by simp
@[simp] theorem constantCoeff_xZe {R : Type*} [CommSemiring R] (u v w : R) :
    MvPowerSeries.constantCoeff (MvPowerSeries.X (0 : Fin 2) * Ze u v w) = 0 := by simp

/-- Every coefficient of the actual formal series obeys the proved two-block root rule. -/
theorem coeff_Ze_eq_blocks {R : Type*} [CommSemiring R] (u v w : R) (d : Fin 2 →₀ ℕ) :
    MvPowerSeries.coeff d (Ze u v w) = ∑ P : BlockForest (d 0) (d 1),
      (if Even (P.val.1.length + P.val.2.length) then u else w) * childrenOddWeight u v w P.val :=
  ZeCoeff_eq_blocks u v w (d 0) (d 1)

theorem coeff_Zo_eq_blocks {R : Type*} [CommSemiring R] (u v w : R) (d : Fin 2 →₀ ℕ) :
    MvPowerSeries.coeff d (Zo u v w) = ∑ P : BlockForest (d 0) (d 1),
      (if Even (P.val.1.length + P.val.2.length) then v else w) * childrenEvenWeight u v w P.val :=
  ZoCoeff_eq_blocks u v w (d 0) (d 1)

theorem list_length_le_sum_succ {A : Type*} (L : List A) (f : A → ℕ) :
    L.length ≤ (L.map fun C => f C + 1).sum := by
  induction L with
  | nil => simp
  | cons C L ih =>
    simp only [List.length_cons, List.map_cons, List.sum_cons]
    omega

namespace BlockForest

/-- Every child in the first block contributes its restored label-1 root. -/
theorem first_length_le {a b : ℕ} (P : BlockForest a b) : P.val.1.length ≤ a := by
  have h := list_length_le_sum_succ P.val.1 RootedClass.ones
  exact h.trans_eq P.property.1

/-- Every child in the second block contributes its restored label-2 root. -/
theorem second_length_le {a b : ℕ} (P : BlockForest a b) : P.val.2.length ≤ b := by
  have h := list_length_le_sum_succ P.val.2 (fun C => C.val.twos)
  have hb := P.property.2
  unfold blockTwos at hb
  omega

end BlockForest

namespace PureBlockForest

theorem length_le {b : ℕ} (L : PureBlockForest b) : L.val.length ≤ b :=
  (list_length_le_sum_succ L.val (fun C => C.val.twos)).trans_eq L.property

end PureBlockForest

end Schett
