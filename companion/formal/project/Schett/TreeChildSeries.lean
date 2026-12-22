import Schett.BigradedCauchy

/-!
Actual normalized child classes and their formal series. Restoring a root
contributes one x for label 1, or one y for label 2.
-/
namespace Schett

noncomputable section
attribute [local instance] Classical.propDecidable
set_option backward.isDefEq.respectTransparency false

def xyGrade (a b : ℕ) : Fin 2 →₀ ℕ := Finsupp.single 0 a + Finsupp.single 1 b

@[simp] theorem xyGrade_zero (a b : ℕ) : xyGrade a b 0 = a := by simp [xyGrade]
@[simp] theorem xyGrade_one (a b : ℕ) : xyGrade a b 1 = b := by simp [xyGrade]

theorem xyGrade_eta (d : Fin 2 →₀ ℕ) : xyGrade (d 0) (d 1) = d := by
  ext i
  have hi : i = 0 ∨ i = 1 := by
    by_cases h : i.val = 0
    · exact Or.inl (Fin.ext h)
    · exact Or.inr (Fin.ext (by have hlt := i.isLt; omega))
  rcases hi with rfl | rfl <;> simp

theorem xyGrade_eq_iff (a b : ℕ) (d : Fin 2 →₀ ℕ) :
    xyGrade a b = d ↔ a = d 0 ∧ b = d 1 := by
  constructor
  · intro h
    exact ⟨by simpa only [xyGrade_zero] using congrArg (fun f : Fin 2 →₀ ℕ => f 0) h,
      by simpa only [xyGrade_one] using congrArg (fun f : Fin 2 →₀ ℕ => f 1) h⟩
  · rintro ⟨rfl, rfl⟩
    exact xyGrade_eta d

abbrev FullCountFiber (a b : ℕ) := {T : FullTreeClass // T.1 = a ∧ T.2.1 = b}

def fullCountFiberEquiv (a b : ℕ) : FullCountFiber a b ≃ WeakTree a b where
  toFun T := by
    rcases T with ⟨⟨c, d, T⟩, hc, hd⟩
    dsimp at hc hd
    subst c
    subst d
    exact T
  invFun T := ⟨⟨a, b, T⟩, rfl, rfl⟩
  left_inv T := by
    rcases T with ⟨⟨c, d, T⟩, hc, hd⟩
    dsimp at hc hd
    subst c
    subst d
    rfl
  right_inv _ := rfl

abbrev OneChildFiber (d : Fin 2 →₀ ℕ) :=
  {T : FullTreeClass // xyGrade (T.1 + 1) T.2.1 = d}

def oneChildCountEquiv (d : Fin 2 →₀ ℕ) (hpos : 0 < d 0) :
    OneChildFiber d ≃ FullCountFiber (d 0 - 1) (d 1) where
  toFun T := ⟨T.val, by
    have h := (xyGrade_eq_iff _ _ d).mp T.property
    exact ⟨by omega, h.2⟩⟩
  invFun T := ⟨T.val, (xyGrade_eq_iff _ _ d).mpr
    ⟨by have h := T.property.1; omega, T.property.2⟩⟩
  left_inv T := Subtype.ext rfl
  right_inv T := Subtype.ext rfl

def oneChildFiberEquiv (d : Fin 2 →₀ ℕ) (hpos : 0 < d 0) :
    OneChildFiber d ≃ WeakTree (d 0 - 1) (d 1) :=
  (oneChildCountEquiv d hpos).trans (fullCountFiberEquiv _ _)

def oneChildFiberEmpty (d : Fin 2 →₀ ℕ) (hz : d 0 = 0) : IsEmpty (OneChildFiber d) :=
  ⟨fun T => by
    have h := ((xyGrade_eq_iff _ _ d).mp T.property).1
    omega⟩

/-- Normalized label-1 children; grade counts their restored root. -/
def oneChildClass : GradedClass (Fin 2) where
  Carrier := FullTreeClass
  grade T := xyGrade (T.1 + 1) T.2.1
  finite_fiber d := by
    change Finite (OneChildFiber d)
    by_cases hz : d 0 = 0
    · letI := oneChildFiberEmpty d hz
      infer_instance
    · exact Finite.of_equiv (WeakTree (d 0 - 1) (d 1)) (oneChildFiberEquiv d (by omega)).symm

abbrev PureCountFiber (b : ℕ) := {T : PureTreeClass // T.1 = b}

def pureCountFiberEquiv (b : ℕ) : PureCountFiber b ≃ WeakTree 0 b where
  toFun T := by
    rcases T with ⟨⟨c, T⟩, hc⟩
    dsimp at hc
    subst c
    exact T
  invFun T := ⟨⟨b, T⟩, rfl⟩
  left_inv T := by
    rcases T with ⟨⟨c, T⟩, hc⟩
    dsimp at hc
    subst c
    rfl
  right_inv _ := rfl

abbrev TwoChildFiber (d : Fin 2 →₀ ℕ) :=
  {T : PureTreeClass // xyGrade 0 (T.1 + 1) = d}

def twoChildCountEquiv (d : Fin 2 →₀ ℕ) (hz : d 0 = 0) (hpos : 0 < d 1) :
    TwoChildFiber d ≃ PureCountFiber (d 1 - 1) where
  toFun T := ⟨T.val, by
    have h := ((xyGrade_eq_iff _ _ d).mp T.property).2
    omega⟩
  invFun T := ⟨T.val, (xyGrade_eq_iff _ _ d).mpr
    ⟨hz.symm, by have h := T.property; omega⟩⟩
  left_inv T := Subtype.ext rfl
  right_inv T := Subtype.ext rfl

def twoChildFiberEquiv (d : Fin 2 →₀ ℕ) (hz : d 0 = 0) (hpos : 0 < d 1) :
    TwoChildFiber d ≃ WeakTree 0 (d 1 - 1) :=
  (twoChildCountEquiv d hz hpos).trans (pureCountFiberEquiv _)

def twoChildFiberEmptyX (d : Fin 2 →₀ ℕ) (hz : d 0 ≠ 0) : IsEmpty (TwoChildFiber d) :=
  ⟨fun T => hz (((xyGrade_eq_iff _ _ d).mp T.property).1.symm)⟩
def twoChildFiberEmptyY (d : Fin 2 →₀ ℕ) (hz : d 1 = 0) : IsEmpty (TwoChildFiber d) :=
  ⟨fun T => by
    have h := ((xyGrade_eq_iff _ _ d).mp T.property).2
    omega⟩

/-- Normalized label-2 children, with their restored root in the y degree. -/
def twoChildClass : GradedClass (Fin 2) where
  Carrier := PureTreeClass
  grade T := xyGrade 0 (T.1 + 1)
  finite_fiber d := by
    change Finite (TwoChildFiber d)
    by_cases hx : d 0 = 0
    · by_cases hy : d 1 = 0
      · letI := twoChildFiberEmptyY d hy
        infer_instance
      · exact Finite.of_equiv (WeakTree 0 (d 1 - 1)) (twoChildFiberEquiv d hx (by omega)).symm
    · letI := twoChildFiberEmptyX d hx
      infer_instance

/-- Multiplication by x has the expected coefficient shift, including its empty boundary. -/
theorem coeff_xZo {R : Type*} [CommSemiring R] (u v w : R) (d : Fin 2 →₀ ℕ) :
    MvPowerSeries.coeff d (MvPowerSeries.X (0 : Fin 2) * Zo u v w) =
      if d 0 = 0 then 0 else ZoCoeff u v w (d 0 - 1) (d 1) := by
  classical
  rw [MvPowerSeries.X, MvPowerSeries.coeff_monomial_mul]
  simp only [Finsupp.single_le_iff, coeff_Zo, one_mul, Finsupp.tsub_apply]
  by_cases hz : d 0 = 0
  · simp [hz]
  · have hp : 1 ≤ d 0 := by omega
    simp [hz, hp]

def oneOddWeight {R : Type*} [CommMonoid R] (u v w : R) (T : FullTreeClass) : R :=
  T.toRooted.weightOdd u v w
def oneEvenWeight {R : Type*} [CommMonoid R] (u v w : R) (T : FullTreeClass) : R :=
  T.toRooted.weightEven u v w
def twoOddWeight {R : Type*} [CommMonoid R] (u v w : R) (T : PureTreeClass) : R :=
  T.toPure.val.weightOdd u v w
def twoEvenWeight {R : Type*} [CommMonoid R] (u v w : R) (T : PureTreeClass) : R :=
  T.toPure.val.weightEven u v w

/-- The label-1 class series is exactly x times the actual opposite-depth root series. -/
theorem series_oneChild_odd {R : Type*} [CommSemiring R] (u v w : R) :
    oneChildClass.series (oneOddWeight u v w) = MvPowerSeries.X (0 : Fin 2) * Zo u v w := by
  apply MvPowerSeries.ext
  intro d
  letI : Fintype (OneChildFiber d) := inferInstanceAs (Fintype (oneChildClass.Fiber d))
  rw [GradedClass.coeff_series, coeff_xZo]
  change (∑ T : OneChildFiber d, oneOddWeight u v w T.val) = _
  by_cases hz : d 0 = 0
  · letI := oneChildFiberEmpty d hz
    simp [hz]
  · rw [ite_eq_right hz]
    have hpos : 0 < d 0 := by omega
    have hs := (oneChildFiberEquiv d hpos).symm.sum_comp
      (fun T : OneChildFiber d => oneOddWeight u v w T.val)
    rw [← hs]
    rfl

theorem BoCoeff_of_pos {R : Type*} [CommSemiring R] (u v w : R) (b : ℕ) (hb : 0 < b) :
    BoCoeff u v w b = ZoCoeff u v w 0 (b - 1) := by
  cases b with
  | zero => omega
  | succ b => rfl

/-- The label-2 class series is exactly the actual pure opposite-depth root series. -/
theorem series_twoChild_odd {R : Type*} [CommSemiring R] (u v w : R) :
    twoChildClass.series (twoOddWeight u v w) = Bo u v w := by
  apply MvPowerSeries.ext
  intro d
  letI : Fintype (TwoChildFiber d) := inferInstanceAs (Fintype (twoChildClass.Fiber d))
  rw [GradedClass.coeff_series, coeff_Bo]
  change (∑ T : TwoChildFiber d, twoOddWeight u v w T.val) = _
  by_cases hx : d 0 = 0
  · rw [ite_eq_left hx]
    by_cases hy : d 1 = 0
    · letI := twoChildFiberEmptyY d hy
      simp [hy]
    · have hpos : 0 < d 1 := by omega
      rw [BoCoeff_of_pos u v w (d 1) hpos]
      have hs := (twoChildFiberEquiv d hx hpos).symm.sum_comp
        (fun T : TwoChildFiber d => twoOddWeight u v w T.val)
      rw [← hs]
      rfl
  · letI := twoChildFiberEmptyX d hx
    simp [hx]

theorem series_oneChild_even {R : Type*} [CommSemiring R] (u v w : R) :
    oneChildClass.series (oneEvenWeight u v w) = MvPowerSeries.X (0 : Fin 2) * Ze u v w :=
  series_oneChild_odd v u w

theorem series_twoChild_even {R : Type*} [CommSemiring R] (u v w : R) :
    twoChildClass.series (twoEvenWeight u v w) = Be u v w :=
  series_twoChild_odd v u w

theorem coeff_xZo_pow_Bo_pow_lists {R : Type*} [CommSemiring R] (u v w : R)
    (r s : ℕ) (d : Fin 2 →₀ ℕ) :
    MvPowerSeries.coeff d ((MvPowerSeries.X (0 : Fin 2) * Zo u v w) ^ r * Bo u v w ^ s) =
      ∑ P : oneChildClass.PairListFiber twoChildClass r s d,
        (P.val.1.map (oneOddWeight u v w)).prod * (P.val.2.map (twoOddWeight u v w)).prod := by
  rw [← series_oneChild_odd u v w, ← series_twoChild_odd u v w]
  exact oneChildClass.coeff_pow_mul_pow_eq_pairLists twoChildClass _ _ r s d

theorem xyGrade_add (a b c d : ℕ) :
    xyGrade (a + c) (b + d) = xyGrade a b + xyGrade c d := by
  unfold xyGrade
  rw [Finsupp.single_add, Finsupp.single_add]
  ac_rfl

theorem oneChild_grades_sum (L : List FullTreeClass) :
    (L.map oneChildClass.grade).sum =
      xyGrade ((L.map fun T => T.1 + 1).sum) ((L.map fun T => T.2.1).sum) := by
  induction L with
  | nil => simp [xyGrade]
  | cons T L ih =>
    simp only [List.map_cons, List.sum_cons, ih]
    exact (xyGrade_add _ _ _ _).symm

theorem twoChild_grades_sum (L : List PureTreeClass) :
    (L.map twoChildClass.grade).sum = xyGrade 0 ((L.map fun T => T.1 + 1).sum) := by
  induction L with
  | nil => simp [xyGrade]
  | cons T L ih =>
    simp only [List.map_cons, List.sum_cons, ih]
    exact (xyGrade_add 0 _ 0 _).symm

@[simp] theorem fullTreeClassEquiv_ones (T : FullTreeClass) :
    (fullTreeClassEquiv T).ones = T.1 := FullTreeClass.toRooted_ones T
@[simp] theorem fullTreeClassEquiv_twos (T : FullTreeClass) :
    (fullTreeClassEquiv T).twos = T.2.1 := FullTreeClass.toRooted_twos T
@[simp] theorem pureTreeClassEquiv_twos (T : PureTreeClass) :
    (pureTreeClassEquiv T).val.twos = T.1 := T.2.property.2.2

/-- Forward classification of independent normalized child blocks into actual rooted classes. -/
def childBlocksEquiv :
    (List FullTreeClass × List PureTreeClass) ≃ (List RootedClass × List PureClass) :=
  Equiv.prodCongr (listMapEquiv fullTreeClassEquiv) (listMapEquiv pureTreeClassEquiv)

theorem childBlocks_ones (P : List FullTreeClass × List PureTreeClass) :
    blockOnes (childBlocksEquiv P) = (P.1.map fun T => T.1 + 1).sum := by
  simp [blockOnes, childBlocksEquiv, listMapEquiv, List.map_map, Function.comp_def]

theorem childBlocks_twos (P : List FullTreeClass × List PureTreeClass) :
    blockTwos (childBlocksEquiv P) =
      (P.1.map fun T => T.2.1).sum + (P.2.map fun T => T.1 + 1).sum := by
  simp [blockTwos, childBlocksEquiv, listMapEquiv, List.map_map, Function.comp_def]

theorem childBlocks_grade (P : List FullTreeClass × List PureTreeClass) :
    (P.1.map oneChildClass.grade).sum + (P.2.map twoChildClass.grade).sum =
      xyGrade (blockOnes (childBlocksEquiv P)) (blockTwos (childBlocksEquiv P)) := by
  rw [oneChild_grades_sum, twoChild_grades_sum, childBlocks_ones, childBlocks_twos,
    ← xyGrade_add, Nat.add_zero]

theorem childBlocks_weight_odd {R : Type*} [CommMonoid R] (u v w : R)
    (P : List FullTreeClass × List PureTreeClass) :
    childrenOddWeight u v w (childBlocksEquiv P) =
      (P.1.map (oneOddWeight u v w)).prod * (P.2.map (twoOddWeight u v w)).prod := by
  change (((P.1.map fullTreeClassEquiv).map (RootedClass.weightOdd u v w)).prod *
    ((P.2.map pureTreeClassEquiv).map (fun C => C.val.weightOdd u v w)).prod) = _
  simp only [List.map_map, Function.comp_def]
  rfl

abbrev FixedBlockForest (a b r s : ℕ) :=
  {P : BlockForest a b // P.val.1.length = r ∧ P.val.2.length = s}

def normalizedBlockFiberEquiv (a b r s : ℕ) :
    oneChildClass.PairListFiber twoChildClass r s (xyGrade a b) ≃ FixedBlockForest a b r s where
  toFun L := by
    let P := childBlocksEquiv L.val
    have hg : xyGrade (blockOnes P) (blockTwos P) = xyGrade a b :=
      (childBlocks_grade L.val).symm.trans L.property.2.2
    have hc := (xyGrade_eq_iff _ _ (xyGrade a b)).mp hg
    simp only [xyGrade_zero, xyGrade_one] at hc
    refine ⟨⟨P, hc⟩, ?_, ?_⟩
    · change (L.val.1.map fullTreeClassEquiv).length = r
      simpa only [List.length_map] using L.property.1
    · change (L.val.2.map pureTreeClassEquiv).length = s
      simpa only [List.length_map] using L.property.2.1
  invFun P := by
    let L := childBlocksEquiv.symm P.val.val
    refine ⟨L, ?_, ?_, ?_⟩
    · change (P.val.val.1.map fullTreeClassEquiv.symm).length = r
      simpa only [List.length_map] using P.property.1
    · change (P.val.val.2.map pureTreeClassEquiv.symm).length = s
      simpa only [List.length_map] using P.property.2
    · have hg := childBlocks_grade L
      rw [childBlocksEquiv.apply_symm_apply] at hg
      rw [P.val.property.1, P.val.property.2] at hg
      exact hg
  left_inv L := by
    apply Subtype.ext
    exact childBlocksEquiv.symm_apply_apply L.val
  right_inv P := by
    apply Subtype.ext
    apply Subtype.ext
    exact childBlocksEquiv.apply_symm_apply P.val.val

/-- The missing fixed-length coefficient bridge, now proved for the actual tree classes. -/
theorem coeff_xZo_pow_Bo_pow_fixedBlocks {R : Type*} [CommSemiring R] (u v w : R)
    (a b r s : ℕ) :
    MvPowerSeries.coeff (xyGrade a b)
      ((MvPowerSeries.X (0 : Fin 2) * Zo u v w) ^ r * Bo u v w ^ s) =
      ∑ P : FixedBlockForest a b r s, childrenOddWeight u v w P.val.val := by
  rw [coeff_xZo_pow_Bo_pow_lists]
  have hs := (normalizedBlockFiberEquiv a b r s).sum_comp
    (fun P : FixedBlockForest a b r s => childrenOddWeight u v w P.val.val)
  rw [← hs]
  apply Finset.sum_congr rfl
  intro L _
  change (L.val.1.map (oneOddWeight u v w)).prod * (L.val.2.map (twoOddWeight u v w)).prod =
    childrenOddWeight u v w (childBlocksEquiv L.val)
  exact (childBlocks_weight_odd u v w L.val).symm

/-- Decomposition by the uniquely determined two child-block lengths, with proved finite bounds. -/
def blockLengthEquiv (a b : ℕ) : BlockForest a b ≃
    Σ r : Fin (a + 1), Σ s : Fin (b + 1), FixedBlockForest a b r.val s.val where
  toFun P := ⟨⟨P.val.1.length, Nat.lt_succ_of_le P.first_length_le⟩,
    ⟨P.val.2.length, Nat.lt_succ_of_le P.second_length_le⟩, P, rfl, rfl⟩
  invFun P := P.2.2.val
  left_inv _ := rfl
  right_inv P := by
    rcases P with ⟨⟨r, hr⟩, ⟨s, hs⟩, P, hPr, hPs⟩
    dsimp at hPr hPs
    subst r
    subst s
    rfl

/-- The actual even-root coefficient is the parity-weighted finite sum of the genuine child powers. -/
theorem ZeCoeff_eq_power_sum {R : Type*} [CommSemiring R] (u v w : R) (a b : ℕ) :
    ZeCoeff u v w a b = ∑ r : Fin (a + 1), ∑ s : Fin (b + 1),
      (if Even (r.val + s.val) then u else w) *
        MvPowerSeries.coeff (xyGrade a b)
          ((MvPowerSeries.X (0 : Fin 2) * Zo u v w) ^ r.val * Bo u v w ^ s.val) := by
  rw [ZeCoeff_eq_blocks]
  have hs := (blockLengthEquiv a b).symm.sum_comp
    (fun P : BlockForest a b =>
      (if Even (P.val.1.length + P.val.2.length) then u else w) * childrenOddWeight u v w P.val)
  rw [← hs]
  simp only [Fintype.sum_sigma]
  apply Finset.sum_congr rfl
  intro r _
  apply Finset.sum_congr rfl
  intro s _
  change (∑ P : FixedBlockForest a b r.val s.val,
    (if Even (P.val.val.1.length + P.val.val.2.length) then u else w) * childrenOddWeight u v w P.val.val) = _
  calc
    _ = ∑ P : FixedBlockForest a b r.val s.val,
        (if Even (r.val + s.val) then u else w) * childrenOddWeight u v w P.val.val := by
      apply Finset.sum_congr rfl
      intro P _
      rw [P.property.1, P.property.2]
    _ = (if Even (r.val + s.val) then u else w) *
        ∑ P : FixedBlockForest a b r.val s.val, childrenOddWeight u v w P.val.val :=
      (Finset.mul_sum _ _ _).symm
    _ = _ := by rw [← coeff_xZo_pow_Bo_pow_fixedBlocks]

/-- The analogous odd-root finite coefficient identity. -/
theorem ZoCoeff_eq_power_sum {R : Type*} [CommSemiring R] (u v w : R) (a b : ℕ) :
    ZoCoeff u v w a b = ∑ r : Fin (a + 1), ∑ s : Fin (b + 1),
      (if Even (r.val + s.val) then v else w) *
        MvPowerSeries.coeff (xyGrade a b)
          ((MvPowerSeries.X (0 : Fin 2) * Ze u v w) ^ r.val * Be u v w ^ s.val) :=
  ZeCoeff_eq_power_sum v u w a b

/-- Pure root coefficients have a single actual geometric-power list, with the root y shift retained. -/
theorem BeCoeff_succ_eq_power_sum {R : Type*} [CommSemiring R] (u v w : R) (b : ℕ) :
    BeCoeff u v w (b + 1) = ∑ s : Fin (b + 1),
      (if Even s.val then u else w) * MvPowerSeries.coeff (xyGrade 0 b) (Bo u v w ^ s.val) := by
  change ZeCoeff u v w 0 b = _
  simpa [Fin.sum_univ_succ] using ZeCoeff_eq_power_sum u v w 0 b

theorem BoCoeff_succ_eq_power_sum {R : Type*} [CommSemiring R] (u v w : R) (b : ℕ) :
    BoCoeff u v w (b + 1) = ∑ s : Fin (b + 1),
      (if Even s.val then v else w) * MvPowerSeries.coeff (xyGrade 0 b) (Be u v w ^ s.val) :=
  BeCoeff_succ_eq_power_sum v u w b

end
end Schett
