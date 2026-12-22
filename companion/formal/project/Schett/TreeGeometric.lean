import Schett.TreeChildSeries
import Mathlib.RingTheory.MvPowerSeries.PiTopology
import Mathlib.RingTheory.MvPowerSeries.Inverse
import Mathlib.Tactic.Ring

/-!
Coefficientwise locally finite sums and geometric closure for the actual tree
series. The underlying child-power coefficients are already proved by actual
class equivalences in TreeChildSeries.
-/
namespace Schett

noncomputable section
attribute [local instance] Classical.propDecidable
set_option backward.isDefEq.respectTransparency false

/-- Coefficients beyond the actual child-length bounds vanish. -/
theorem coeff_child_powers_zero {R : Type*} [CommSemiring R] (u v w : R)
    (a b r s : ℕ) (hlarge : a < r ∨ b < s) :
    MvPowerSeries.coeff (xyGrade a b)
      ((MvPowerSeries.X (0 : Fin 2) * Zo u v w) ^ r * Bo u v w ^ s) = 0 := by
  rw [coeff_xZo_pow_Bo_pow_fixedBlocks]
  letI : IsEmpty (FixedBlockForest a b r s) := ⟨fun P => by
    have hr := P.val.first_length_le
    have hs := P.val.second_length_le
    rw [P.property.1] at hr
    rw [P.property.2] at hs
    omega⟩
  simp

/-- All normalized child weights have the same grade support, including signed weights. -/
theorem coeff_child_class_powers_zero {R : Type*} [CommSemiring R]
    (w : FullTreeClass → R) (v : PureTreeClass → R)
    (a b r s : ℕ) (hlarge : a < r ∨ b < s) :
    MvPowerSeries.coeff (xyGrade a b) (oneChildClass.series w ^ r * twoChildClass.series v ^ s) = 0 := by
  rw [oneChildClass.coeff_pow_mul_pow_eq_pairLists twoChildClass w v r s]
  letI : IsEmpty (oneChildClass.PairListFiber twoChildClass r s (xyGrade a b)) := ⟨fun P => by
    let Q := normalizedBlockFiberEquiv a b r s P
    have hr := Q.val.first_length_le
    have hs := Q.val.second_length_le
    rw [Q.property.1] at hr
    rw [Q.property.2] at hs
    omega⟩
  simp

/-- Changing every object weight's sign negates its actual series. -/
theorem gradedSeries_neg {σ R : Type*} [CommRing R] (C : GradedClass σ) (w : C.Carrier → R) :
    C.series (fun T => -w T) = -C.series w := by
  apply MvPowerSeries.ext
  intro d
  simp only [GradedClass.coeff_series, map_neg, Finset.sum_neg_distrib]

/-- Signed child powers retain the same finite grade support. -/
theorem coeff_neg_child_powers_zero {R : Type*} [CommRing R] (u v w : R)
    (a b r s : ℕ) (hlarge : a < r ∨ b < s) :
    MvPowerSeries.coeff (xyGrade a b)
      ((-(MvPowerSeries.X (0 : Fin 2) * Zo u v w)) ^ r * (-Bo u v w) ^ s) = 0 := by
  rw [← series_oneChild_odd u v w, ← series_twoChild_odd u v w,
    ← gradedSeries_neg, ← gradedSeries_neg]
  exact coeff_child_class_powers_zero _ _ a b r s hlarge

open scoped MvPowerSeries.WithPiTopology

section CoefficientwiseSums

variable {R : Type*} [CommRing R] [TopologicalSpace R] [DiscreteTopology R]

/-- A rectangular support bound makes each coefficient sum finite. -/
theorem hasSum_coeff_rect (f : ℕ × ℕ → MvPowerSeries (Fin 2) R)
    (hzero : ∀ (d : Fin 2 →₀ ℕ) (p : ℕ × ℕ), d 0 < p.1 ∨ d 1 < p.2 →
      MvPowerSeries.coeff d (f p) = 0) (d : Fin 2 →₀ ℕ) :
    HasSum (fun p => MvPowerSeries.coeff d (f p))
      (∑ r : Fin (d 0 + 1), ∑ s : Fin (d 1 + 1), MvPowerSeries.coeff d (f (r.val, s.val))) := by
  classical
  let rect := Finset.range (d 0 + 1) ×ˢ Finset.range (d 1 + 1)
  have hs : HasSum (fun p : ℕ × ℕ => MvPowerSeries.coeff d (f p))
      (∑ p ∈ rect, MvPowerSeries.coeff d (f p)) :=
    hasSum_sum_of_ne_finset_zero (s := rect) (fun p hp => by
    apply hzero d p
    dsimp only [rect] at hp
    simp only [Finset.mem_product, Finset.mem_range] at hp
    omega)
  have heq : (∑ p ∈ rect, MvPowerSeries.coeff d (f p)) =
      ∑ r : Fin (d 0 + 1), ∑ s : Fin (d 1 + 1), MvPowerSeries.coeff d (f (r.val, s.val)) := by
    rw [Finset.sum_product]
    simp only [Finset.sum_range]
  rw [heq] at hs
  exact hs

/-- Actual finite coefficient formulas characterize the pointwise infinite sum. -/
theorem hasSum_iff_rect_coeff (f : ℕ × ℕ → MvPowerSeries (Fin 2) R)
    (hzero : ∀ (d : Fin 2 →₀ ℕ) (p : ℕ × ℕ), d 0 < p.1 ∨ d 1 < p.2 →
      MvPowerSeries.coeff d (f p) = 0) (g : MvPowerSeries (Fin 2) R) :
    HasSum f g ↔ ∀ d : Fin 2 →₀ ℕ,
      MvPowerSeries.coeff d g =
        ∑ r : Fin (d 0 + 1), ∑ s : Fin (d 1 + 1), MvPowerSeries.coeff d (f (r.val, s.val)) := by
  rw [MvPowerSeries.WithPiTopology.hasSum_iff_hasSum_coeff]
  constructor
  · intro h d
    exact (h d).unique (hasSum_coeff_rect f hzero d)
  · intro h d
    rw [h d]
    exact hasSum_coeff_rect f hzero d

theorem summable_of_rect_coeff_support (f : ℕ × ℕ → MvPowerSeries (Fin 2) R)
    (hzero : ∀ (d : Fin 2 →₀ ℕ) (p : ℕ × ℕ), d 0 < p.1 ∨ d 1 < p.2 →
      MvPowerSeries.coeff d (f p) = 0) : Summable f := by
  rw [MvPowerSeries.WithPiTopology.summable_iff_summable_coeff]
  intro d
  exact (hasSum_coeff_rect f hzero d).summable

end CoefficientwiseSums

/-- The root parity weight attached to one actual ordered pair of child lengths. -/
def rootPowerTerm {R : Type*} [CommRing R] (u w : R)
    (A B : MvPowerSeries (Fin 2) R) (p : ℕ × ℕ) : MvPowerSeries (Fin 2) R :=
  MvPowerSeries.C (if Even (p.1 + p.2) then u else w) * (A ^ p.1 * B ^ p.2)

@[simp] theorem coeff_rootPowerTerm {R : Type*} [CommRing R] (u w : R)
    (A B : MvPowerSeries (Fin 2) R) (p : ℕ × ℕ) (d : Fin 2 →₀ ℕ) :
    MvPowerSeries.coeff d (rootPowerTerm u w A B p) =
      (if Even (p.1 + p.2) then u else w) * MvPowerSeries.coeff d (A ^ p.1 * B ^ p.2) := by
  rw [rootPowerTerm, MvPowerSeries.coeff_C_mul]

/-- The infinite child-power sum is the actual tree series, proved coefficientwise by finite counting. -/
theorem hasSum_rootPowerTerm_Ze {R : Type*} [CommRing R] [TopologicalSpace R] [DiscreteTopology R]
    (u v w : R) :
    HasSum (rootPowerTerm u w (MvPowerSeries.X (0 : Fin 2) * Zo u v w) (Bo u v w)) (Ze u v w) := by
  apply (hasSum_iff_rect_coeff _ ?_ _).mpr
  · intro d
    simp only [coeff_rootPowerTerm, coeff_Ze]
    have h := ZeCoeff_eq_power_sum u v w (d 0) (d 1)
    rw [xyGrade_eta d] at h
    exact h
  · intro d p hp
    rw [coeff_rootPowerTerm]
    have hz := coeff_child_powers_zero u v w (d 0) (d 1) p.1 p.2 hp
    rw [xyGrade_eta d] at hz
    rw [hz, mul_zero]

/-- Both signs of the actual child pair series are locally finite in the same rectangle. -/
theorem summable_child_pairs {R : Type*} [CommRing R] [TopologicalSpace R] [DiscreteTopology R]
    (u v w : R) :
    Summable (fun p : ℕ × ℕ => (MvPowerSeries.X (0 : Fin 2) * Zo u v w) ^ p.1 * Bo u v w ^ p.2) := by
  apply summable_of_rect_coeff_support
  intro d p hp
  have hz := coeff_child_powers_zero u v w (d 0) (d 1) p.1 p.2 hp
  simpa only [xyGrade_eta d] using hz

theorem summable_neg_child_pairs {R : Type*} [CommRing R] [TopologicalSpace R] [DiscreteTopology R]
    (u v w : R) :
    Summable (fun p : ℕ × ℕ => (-(MvPowerSeries.X (0 : Fin 2) * Zo u v w)) ^ p.1 * (-Bo u v w) ^ p.2) := by
  apply summable_of_rect_coeff_support
  intro d p hp
  have hz := coeff_neg_child_powers_zero u v w (d 0) (d 1) p.1 p.2 hp
  simpa only [xyGrade_eta d] using hz

/-- Sign records the parity of the combined two block lengths. -/
theorem neg_pair_powers {S : Type*} [CommRing S] (A B : S) (r s : ℕ) :
    (-A) ^ r * (-B) ^ s = if Even (r + s) then A ^ r * B ^ s else -(A ^ r * B ^ s) := by
  calc
    _ = (-1 : S) ^ (r + s) * (A ^ r * B ^ s) := by
      rw [neg_pow A r, neg_pow B s, pow_add]
      ac_rfl
    _ = _ := by
      rw [neg_one_pow_eq_ite]
      split_ifs <;> simp

/-- A parity selector is the average of the positive and signed geometric families. -/
theorem rootPowerTerm_average {R : Type*} [CommRing R] (u w half : R) (hh : half + half = 1)
    (A B : MvPowerSeries (Fin 2) R) (p : ℕ × ℕ) :
    rootPowerTerm u w A B p =
      MvPowerSeries.C (half * (u + w)) * (A ^ p.1 * B ^ p.2) +
      MvPowerSeries.C (half * (u - w)) * ((-A) ^ p.1 * (-B) ^ p.2) := by
  have hhC : (MvPowerSeries.C half : MvPowerSeries (Fin 2) R) + MvPowerSeries.C half = 1 := by
    rw [← map_add, hh, map_one]
  rw [rootPowerTerm, neg_pair_powers]
  by_cases he : Even (p.1 + p.2)
  · simp only [ite_eq_left he, map_mul, map_add, map_sub]
    symm
    calc
      _ = (MvPowerSeries.C half + MvPowerSeries.C half) *
          (MvPowerSeries.C u * (A ^ p.1 * B ^ p.2)) := by ring
      _ = _ := by rw [hhC, one_mul]
  · simp only [ite_eq_right he, map_mul, map_add, map_sub]
    symm
    calc
      _ = (MvPowerSeries.C half + MvPowerSeries.C half) *
          (MvPowerSeries.C w * (A ^ p.1 * B ^ p.2)) := by ring
      _ = _ := by rw [hhC, one_mul]

def geometric {R : Type*} [CommRing R] [TopologicalSpace R]
    (A : MvPowerSeries (Fin 2) R) : MvPowerSeries (Fin 2) R := ∑' k : ℕ, A ^ k

section GeometricClosure

variable {R : Type*} [CommRing R] [TopologicalSpace R] [DiscreteTopology R]

/-- Pure algebra/topology closes the parity-weighted locally finite double geometric family. -/
theorem hasSum_rootPowerTerm_geometric (u w half : R) (hh : half + half = 1)
    (A B : MvPowerSeries (Fin 2) R)
    (hA : MvPowerSeries.constantCoeff A = 0) (hB : MvPowerSeries.constantCoeff B = 0)
    (hpos : Summable (fun p : ℕ × ℕ => A ^ p.1 * B ^ p.2))
    (hneg : Summable (fun p : ℕ × ℕ => (-A) ^ p.1 * (-B) ^ p.2)) :
    HasSum (rootPowerTerm u w A B)
      (MvPowerSeries.C (half * (u + w)) * (geometric A * geometric B) +
        MvPowerSeries.C (half * (u - w)) * (geometric (-A) * geometric (-B))) := by
  have hAp := MvPowerSeries.WithPiTopology.summable_pow_of_constantCoeff_eq_zero hA
  have hBp := MvPowerSeries.WithPiTopology.summable_pow_of_constantCoeff_eq_zero hB
  have hAn := MvPowerSeries.WithPiTopology.summable_pow_of_constantCoeff_eq_zero
    (show MvPowerSeries.constantCoeff (-A) = 0 by simp [hA])
  have hBn := MvPowerSeries.WithPiTopology.summable_pow_of_constantCoeff_eq_zero
    (show MvPowerSeries.constantCoeff (-B) = 0 by simp [hB])
  have hp : HasSum (fun p : ℕ × ℕ => A ^ p.1 * B ^ p.2) (geometric A * geometric B) :=
    hAp.hasSum.mul hBp.hasSum hpos
  have hn : HasSum (fun p : ℕ × ℕ => (-A) ^ p.1 * (-B) ^ p.2)
      (geometric (-A) * geometric (-B)) := hAn.hasSum.mul hBn.hasSum hneg
  have hs := (hp.mul_left (MvPowerSeries.C (half * (u + w)))).add
    (hn.mul_left (MvPowerSeries.C (half * (u - w))))
  exact hs.congr_fun (fun p => rootPowerTerm_average u w half hh A B p)

/-- The average simplifies to the E/O numerator after multiplying by its legitimate denominators. -/
theorem geometric_average_mul_denominator (u w half : R) (hh : half + half = 1)
    (A B : MvPowerSeries (Fin 2) R)
    (hA : MvPowerSeries.constantCoeff A = 0) (hB : MvPowerSeries.constantCoeff B = 0) :
    (MvPowerSeries.C (half * (u + w)) * (geometric A * geometric B) +
      MvPowerSeries.C (half * (u - w)) * (geometric (-A) * geometric (-B))) *
        ((1 - A ^ 2) * (1 - B ^ 2)) =
      MvPowerSeries.C u * (1 + A * B) + MvPowerSeries.C w * (A + B) := by
  have hAp := MvPowerSeries.WithPiTopology.tsum_pow_mul_one_sub_of_constantCoeff_eq_zero hA
  have hBp := MvPowerSeries.WithPiTopology.tsum_pow_mul_one_sub_of_constantCoeff_eq_zero hB
  have hAn := MvPowerSeries.WithPiTopology.tsum_pow_mul_one_sub_of_constantCoeff_eq_zero
    (show MvPowerSeries.constantCoeff (-A) = 0 by simp [hA])
  have hBn := MvPowerSeries.WithPiTopology.tsum_pow_mul_one_sub_of_constantCoeff_eq_zero
    (show MvPowerSeries.constantCoeff (-B) = 0 by simp [hB])
  change geometric A * (1 - A) = 1 at hAp
  change geometric B * (1 - B) = 1 at hBp
  change geometric (-A) * (1 - -A) = 1 at hAn
  change geometric (-B) * (1 - -B) = 1 at hBn
  simp only [sub_neg_eq_add] at hAn hBn
  have hp : (geometric A * geometric B) * ((1 - A ^ 2) * (1 - B ^ 2)) = (1 + A) * (1 + B) := by
    calc
      _ = (geometric A * (1 - A)) * (geometric B * (1 - B)) * ((1 + A) * (1 + B)) := by ring
      _ = _ := by rw [hAp, hBp]; simp
  have hn : (geometric (-A) * geometric (-B)) * ((1 - A ^ 2) * (1 - B ^ 2)) = (1 - A) * (1 - B) := by
    calc
      _ = (geometric (-A) * (1 + A)) * (geometric (-B) * (1 + B)) * ((1 - A) * (1 - B)) := by ring
      _ = _ := by rw [hAn, hBn]; simp
  have hhC : (MvPowerSeries.C half : MvPowerSeries (Fin 2) R) + MvPowerSeries.C half = 1 := by
    rw [← map_add, hh, map_one]
  rw [add_mul,
    mul_assoc (MvPowerSeries.C (half * (u + w))) (geometric A * geometric B) ((1 - A ^ 2) * (1 - B ^ 2)),
    mul_assoc (MvPowerSeries.C (half * (u - w))) (geometric (-A) * geometric (-B)) ((1 - A ^ 2) * (1 - B ^ 2)), hp, hn]
  simp only [map_mul, map_add, map_sub]
  calc
    _ = (MvPowerSeries.C half + MvPowerSeries.C half) *
        (MvPowerSeries.C u * (1 + A * B) + MvPowerSeries.C w * (A + B)) := by ring
    _ = _ := by rw [hhC, one_mul]

/-- The first actual formal GF equation, in denominator-cleared form. -/
theorem Ze_mul_denominator (u v w half : R) (hh : half + half = 1) :
    Ze u v w * ((1 - (MvPowerSeries.X (0 : Fin 2) * Zo u v w) ^ 2) * (1 - Bo u v w ^ 2)) =
      MvPowerSeries.C u * (1 + (MvPowerSeries.X (0 : Fin 2) * Zo u v w) * Bo u v w) +
      MvPowerSeries.C w * ((MvPowerSeries.X (0 : Fin 2) * Zo u v w) + Bo u v w) := by
  have hZ := hasSum_rootPowerTerm_Ze u v w
  have hG := hasSum_rootPowerTerm_geometric u w half hh
    (MvPowerSeries.X (0 : Fin 2) * Zo u v w) (Bo u v w)
    (constantCoeff_xZo u v w) (constantCoeff_Bo u v w)
    (summable_child_pairs u v w) (summable_neg_child_pairs u v w)
  rw [hZ.unique hG]
  exact geometric_average_mul_denominator u w half hh _ _ (constantCoeff_xZo u v w) (constantCoeff_Bo u v w)

theorem Zo_mul_denominator (u v w half : R) (hh : half + half = 1) :
    Zo u v w * ((1 - (MvPowerSeries.X (0 : Fin 2) * Ze u v w) ^ 2) * (1 - Be u v w ^ 2)) =
      MvPowerSeries.C v * (1 + (MvPowerSeries.X (0 : Fin 2) * Ze u v w) * Be u v w) +
      MvPowerSeries.C w * ((MvPowerSeries.X (0 : Fin 2) * Ze u v w) + Be u v w) :=
  Ze_mul_denominator v u w half hh

end GeometricClosure

/-- Pure child powers cannot contain label-1 degree. -/
theorem coeff_Bo_pow_xpos {R : Type*} [CommSemiring R] (u v w : R)
    (a b s : ℕ) (ha : 0 < a) : MvPowerSeries.coeff (xyGrade a b) (Bo u v w ^ s) = 0 := by
  have h := coeff_xZo_pow_Bo_pow_fixedBlocks u v w a b 0 s
  simp only [pow_zero, one_mul] at h
  rw [h]
  letI : IsEmpty (FixedBlockForest a b 0 s) := ⟨fun P => by
    have hnil : P.val.val.1 = [] := List.length_eq_zero_iff.mp P.property.1
    have hc := P.val.property.1
    simp only [blockOnes, hnil, List.map_nil, List.sum_nil] at hc
    omega⟩
  simp

/-- The actual root-zero pure series, obtained from the original label-1-free tree class. -/
def pureRootSeries {R : Type*} [CommRing R] (u v w : R) : MvPowerSeries (Fin 2) R :=
  fun d => if d 0 = 0 then ZeCoeff u v w 0 (d 1) else 0

@[simp] theorem coeff_pureRootSeries {R : Type*} [CommRing R] (u v w : R) (d : Fin 2 →₀ ℕ) :
    MvPowerSeries.coeff d (pureRootSeries u v w) = if d 0 = 0 then ZeCoeff u v w 0 (d 1) else 0 := rfl

theorem BeCoeff_of_pos {R : Type*} [CommSemiring R] (u v w : R) (b : ℕ) (hb : 0 < b) :
    BeCoeff u v w b = ZeCoeff u v w 0 (b - 1) := by
  cases b with
  | zero => omega
  | succ b => rfl

/-- Restoring the label-2 root is exactly multiplication by y in the actual formal series. -/
theorem Be_eq_y_pureRoot {R : Type*} [CommRing R] (u v w : R) :
    Be u v w = MvPowerSeries.X (1 : Fin 2) * pureRootSeries u v w := by
  apply MvPowerSeries.ext
  intro d
  rw [coeff_Be, MvPowerSeries.X, MvPowerSeries.coeff_monomial_mul]
  simp only [Finsupp.single_le_iff, one_mul, MvPowerSeries.coeff_apply, pureRootSeries, Finsupp.tsub_apply]
  by_cases hy : d 1 = 0
  · simp [hy]
  · have hp : 1 ≤ d 1 := by omega
    rw [BeCoeff_of_pos u v w (d 1) (by omega)]
    simp [hy, hp]

def pureRootTerm {R : Type*} [CommRing R] (u w : R) (B : MvPowerSeries (Fin 2) R)
    (s : ℕ) : MvPowerSeries (Fin 2) R := MvPowerSeries.C (if Even s then u else w) * B ^ s

@[simp] theorem coeff_pureRootTerm {R : Type*} [CommRing R] (u w : R)
    (B : MvPowerSeries (Fin 2) R) (s : ℕ) (d : Fin 2 →₀ ℕ) :
    MvPowerSeries.coeff d (pureRootTerm u w B s) =
      (if Even s then u else w) * MvPowerSeries.coeff d (B ^ s) := by
  rw [pureRootTerm, MvPowerSeries.coeff_C_mul]

section PureGeometricClosure

variable {R : Type*} [CommRing R] [TopologicalSpace R] [DiscreteTopology R]

/-- The actual finite pure-tree recurrence yields its coefficientwise infinite geometric family. -/
theorem hasSum_pureRootTerm (u v w : R) :
    HasSum (pureRootTerm u w (Bo u v w)) (pureRootSeries u v w) := by
  apply MvPowerSeries.WithPiTopology.hasSum_iff_hasSum_coeff.mpr
  intro d
  have hs : HasSum (fun s : ℕ => MvPowerSeries.coeff d (pureRootTerm u w (Bo u v w) s))
      (∑ s ∈ Finset.range (d 1 + 1), MvPowerSeries.coeff d (pureRootTerm u w (Bo u v w) s)) :=
    hasSum_sum_of_ne_finset_zero (s := Finset.range (d 1 + 1)) (fun s hs => by
      rw [coeff_pureRootTerm]
      have hlarge : d 1 < s := by simp only [Finset.mem_range] at hs; omega
      have hz := coeff_child_powers_zero u v w (d 0) (d 1) 0 s (Or.inr hlarge)
      simp only [pow_zero, one_mul, xyGrade_eta d] at hz
      rw [hz, mul_zero])
  have heq : (∑ s ∈ Finset.range (d 1 + 1), MvPowerSeries.coeff d (pureRootTerm u w (Bo u v w) s)) =
      MvPowerSeries.coeff d (pureRootSeries u v w) := by
    rw [coeff_pureRootSeries]
    simp only [coeff_pureRootTerm]
    by_cases hx : d 0 = 0
    · rw [ite_eq_left hx, Finset.sum_range]
      have h := BeCoeff_succ_eq_power_sum u v w (d 1)
      change ZeCoeff u v w 0 (d 1) = _ at h
      have hd : xyGrade 0 (d 1) = d := by simpa only [hx] using xyGrade_eta d
      rw [hd] at h
      exact h.symm
    · rw [ite_eq_right hx]
      apply Finset.sum_eq_zero
      intro s _
      have hz := coeff_Bo_pow_xpos u v w (d 0) (d 1) s (by omega)
      rw [xyGrade_eta d] at hz
      rw [hz, mul_zero]
  rw [heq] at hs
  exact hs

theorem pureRootTerm_average (u w half : R) (hh : half + half = 1)
    (B : MvPowerSeries (Fin 2) R) (s : ℕ) :
    pureRootTerm u w B s = MvPowerSeries.C (half * (u + w)) * B ^ s +
      MvPowerSeries.C (half * (u - w)) * (-B) ^ s := by
  simpa only [rootPowerTerm, pureRootTerm, Nat.zero_add, pow_zero, one_mul, neg_zero] using
    rootPowerTerm_average u w half hh 0 B (0, s)

theorem hasSum_pureRootTerm_geometric (u w half : R) (hh : half + half = 1)
    (B : MvPowerSeries (Fin 2) R) (hB : MvPowerSeries.constantCoeff B = 0) :
    HasSum (pureRootTerm u w B)
      (MvPowerSeries.C (half * (u + w)) * geometric B +
        MvPowerSeries.C (half * (u - w)) * geometric (-B)) := by
  have hp := (MvPowerSeries.WithPiTopology.summable_pow_of_constantCoeff_eq_zero hB).hasSum
  have hn := (MvPowerSeries.WithPiTopology.summable_pow_of_constantCoeff_eq_zero
    (show MvPowerSeries.constantCoeff (-B) = 0 by simp [hB])).hasSum
  have hs := (hp.mul_left (MvPowerSeries.C (half * (u + w)))).add
    (hn.mul_left (MvPowerSeries.C (half * (u - w))))
  exact hs.congr_fun (fun s => pureRootTerm_average u w half hh B s)

theorem pure_geometric_average_mul_denominator (u w half : R) (hh : half + half = 1)
    (B : MvPowerSeries (Fin 2) R) (hB : MvPowerSeries.constantCoeff B = 0) :
    (MvPowerSeries.C (half * (u + w)) * geometric B +
      MvPowerSeries.C (half * (u - w)) * geometric (-B)) * (1 - B ^ 2) =
      MvPowerSeries.C u + MvPowerSeries.C w * B := by
  have hp := MvPowerSeries.WithPiTopology.tsum_pow_mul_one_sub_of_constantCoeff_eq_zero hB
  have hn := MvPowerSeries.WithPiTopology.tsum_pow_mul_one_sub_of_constantCoeff_eq_zero
    (show MvPowerSeries.constantCoeff (-B) = 0 by simp [hB])
  change geometric B * (1 - B) = 1 at hp
  change geometric (-B) * (1 - -B) = 1 at hn
  simp only [sub_neg_eq_add] at hn
  have hpd : geometric B * (1 - B ^ 2) = 1 + B := by
    calc
      _ = (geometric B * (1 - B)) * (1 + B) := by ring
      _ = _ := by rw [hp, one_mul]
  have hnd : geometric (-B) * (1 - B ^ 2) = 1 - B := by
    calc
      _ = (geometric (-B) * (1 + B)) * (1 - B) := by ring
      _ = _ := by rw [hn, one_mul]
  have hhC : (MvPowerSeries.C half : MvPowerSeries (Fin 2) R) + MvPowerSeries.C half = 1 := by
    rw [← map_add, hh, map_one]
  rw [add_mul,
    mul_assoc (MvPowerSeries.C (half * (u + w))) (geometric B) (1 - B ^ 2),
    mul_assoc (MvPowerSeries.C (half * (u - w))) (geometric (-B)) (1 - B ^ 2), hpd, hnd]
  simp only [map_mul, map_add, map_sub]
  calc
    _ = (MvPowerSeries.C half + MvPowerSeries.C half) * (MvPowerSeries.C u + MvPowerSeries.C w * B) := by ring
    _ = _ := by rw [hhC, one_mul]

theorem pureRoot_mul_denominator (u v w half : R) (hh : half + half = 1) :
    pureRootSeries u v w * (1 - Bo u v w ^ 2) = MvPowerSeries.C u + MvPowerSeries.C w * Bo u v w := by
  have hP := hasSum_pureRootTerm u v w
  have hG := hasSum_pureRootTerm_geometric u w half hh (Bo u v w) (constantCoeff_Bo u v w)
  rw [hP.unique hG]
  exact pure_geometric_average_mul_denominator u w half hh _ (constantCoeff_Bo u v w)

/-- Actual label-2 even-root GF equation, with its root y factor. -/
theorem Be_mul_denominator (u v w half : R) (hh : half + half = 1) :
    Be u v w * (1 - Bo u v w ^ 2) =
      MvPowerSeries.X (1 : Fin 2) * (MvPowerSeries.C u + MvPowerSeries.C w * Bo u v w) := by
  rw [Be_eq_y_pureRoot, mul_assoc, pureRoot_mul_denominator u v w half hh]

theorem Bo_mul_denominator (u v w half : R) (hh : half + half = 1) :
    Bo u v w * (1 - Be u v w ^ 2) =
      MvPowerSeries.X (1 : Fin 2) * (MvPowerSeries.C v + MvPowerSeries.C w * Be u v w) :=
  Be_mul_denominator v u w half hh

end PureGeometricClosure

/-- Standard formal inverse at constant coefficient one. Its inverse law is proved below. -/
def inverseOne {R : Type*} [CommRing R] (F : MvPowerSeries (Fin 2) R) : MvPowerSeries (Fin 2) R :=
  MvPowerSeries.invOfUnit F 1

theorem mul_inverseOne {R : Type*} [CommRing R] (F : MvPowerSeries (Fin 2) R)
    (hF : MvPowerSeries.constantCoeff F = 1) : F * inverseOne F = 1 := by
  exact MvPowerSeries.mul_invOfUnit F 1 (by simpa using hF)

theorem solve_mul_inverseOne {R : Type*} [CommRing R] (T N D : MvPowerSeries (Fin 2) R)
    (hD : MvPowerSeries.constantCoeff D = 1) (h : T * D = N) : T = N * inverseOne D := by
  calc
    T = T * (D * inverseOne D) := by rw [mul_inverseOne D hD, mul_one]
    _ = (T * D) * inverseOne D := (mul_assoc _ _ _).symm
    _ = _ := by rw [h]

/-- Even combined child-list lengths, expressed by the legitimate formal inverse. -/
def evenPair {R : Type*} [CommRing R] (A B : MvPowerSeries (Fin 2) R) : MvPowerSeries (Fin 2) R :=
  (1 + A * B) * inverseOne ((1 - A ^ 2) * (1 - B ^ 2))
/-- Odd combined child-list lengths. -/
def oddPair {R : Type*} [CommRing R] (A B : MvPowerSeries (Fin 2) R) : MvPowerSeries (Fin 2) R :=
  (A + B) * inverseOne ((1 - A ^ 2) * (1 - B ^ 2))

/-- The original actual-tree even-state GF equation. Topology is only an internal proof device. -/
theorem Ze_GF {R : Type*} [CommRing R] (u v w half : R) (hh : half + half = 1) :
    Ze u v w =
      MvPowerSeries.C u * evenPair (MvPowerSeries.X (0 : Fin 2) * Zo u v w) (Bo u v w) +
      MvPowerSeries.C w * oddPair (MvPowerSeries.X (0 : Fin 2) * Zo u v w) (Bo u v w) := by
  letI : TopologicalSpace R := ⊥
  letI : DiscreteTopology R := ⟨rfl⟩
  have h := Ze_mul_denominator u v w half hh
  have hD : MvPowerSeries.constantCoeff
      ((1 - (MvPowerSeries.X (0 : Fin 2) * Zo u v w) ^ 2) * (1 - Bo u v w ^ 2)) = 1 := by simp
  rw [solve_mul_inverseOne _ _ _ hD h]
  unfold evenPair oddPair
  ring

/-- The original actual-tree odd-state GF equation. -/
theorem Zo_GF {R : Type*} [CommRing R] (u v w half : R) (hh : half + half = 1) :
    Zo u v w =
      MvPowerSeries.C v * evenPair (MvPowerSeries.X (0 : Fin 2) * Ze u v w) (Be u v w) +
      MvPowerSeries.C w * oddPair (MvPowerSeries.X (0 : Fin 2) * Ze u v w) (Be u v w) :=
  Ze_GF v u w half hh

/-- The actual pure label-2 even-state equation, including its restored y-root. -/
theorem Be_GF {R : Type*} [CommRing R] (u v w half : R) (hh : half + half = 1) :
    Be u v w =
      (MvPowerSeries.X (1 : Fin 2) * (MvPowerSeries.C u + MvPowerSeries.C w * Bo u v w)) *
        inverseOne (1 - Bo u v w ^ 2) := by
  letI : TopologicalSpace R := ⊥
  letI : DiscreteTopology R := ⟨rfl⟩
  exact solve_mul_inverseOne _ _ _ (by simp) (Be_mul_denominator u v w half hh)

/-- The actual pure label-2 odd-state equation. -/
theorem Bo_GF {R : Type*} [CommRing R] (u v w half : R) (hh : half + half = 1) :
    Bo u v w =
      (MvPowerSeries.X (1 : Fin 2) * (MvPowerSeries.C v + MvPowerSeries.C w * Be u v w)) *
        inverseOne (1 - Be u v w ^ 2) :=
  Be_GF v u w half hh

/-- Both child series in each equation have zero constant term, so every denominator is a unit. -/
theorem actual_GF_denominators_units {R : Type*} [CommRing R] (u v w : R) :
    IsUnit ((1 - (MvPowerSeries.X (0 : Fin 2) * Zo u v w) ^ 2) * (1 - Bo u v w ^ 2)) ∧
    IsUnit ((1 - (MvPowerSeries.X (0 : Fin 2) * Ze u v w) ^ 2) * (1 - Be u v w ^ 2)) ∧
    IsUnit (1 - Bo u v w ^ 2) ∧ IsUnit (1 - Be u v w ^ 2) := by
  simp only [MvPowerSeries.isUnit_iff_constantCoeff]
  simp

/-- The four original-tree GF identities over any rational coefficient algebra. -/
theorem actual_tree_GF_system {R : Type*} [CommRing R] [Algebra ℚ R] (u v w : R) :
    (Ze u v w =
      MvPowerSeries.C u * evenPair (MvPowerSeries.X (0 : Fin 2) * Zo u v w) (Bo u v w) +
      MvPowerSeries.C w * oddPair (MvPowerSeries.X (0 : Fin 2) * Zo u v w) (Bo u v w)) ∧
    (Zo u v w =
      MvPowerSeries.C v * evenPair (MvPowerSeries.X (0 : Fin 2) * Ze u v w) (Be u v w) +
      MvPowerSeries.C w * oddPair (MvPowerSeries.X (0 : Fin 2) * Ze u v w) (Be u v w)) ∧
    (Be u v w =
      (MvPowerSeries.X (1 : Fin 2) * (MvPowerSeries.C u + MvPowerSeries.C w * Bo u v w)) *
        inverseOne (1 - Bo u v w ^ 2)) ∧
    (Bo u v w =
      (MvPowerSeries.X (1 : Fin 2) * (MvPowerSeries.C v + MvPowerSeries.C w * Be u v w)) *
        inverseOne (1 - Be u v w ^ 2)) := by
  let half : R := algebraMap ℚ R (1 / 2)
  have hh : half + half = 1 := by
    change algebraMap ℚ R (1 / 2) + algebraMap ℚ R (1 / 2) = 1
    rw [← map_add, show (1 / 2 : ℚ) + 1 / 2 = 1 by norm_num, map_one]
  exact ⟨Ze_GF u v w half hh, Zo_GF u v w half hh, Be_GF u v w half hh, Bo_GF u v w half hh⟩

end
end Schett
