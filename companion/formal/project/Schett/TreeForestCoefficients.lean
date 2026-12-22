import Schett.TreeCoreCoefficients
import Schett.ThreeTypeGoodBinomial
import Mathlib.Algebra.Order.Antidiag.Pi

/-!
Exact Good forest coefficient extraction from the actual three-type system.
The determinant candidate is verified by the same finite leaf recurrences as
the actual forest; no Lagrange inversion theorem is assumed.
-/
namespace Schett.ForestGood

noncomputable section
attribute [local instance] Classical.propDecidable
set_option backward.isDefEq.respectTransparency false

abbrev Triple := Fin 3 → ℕ

def total (v : Triple) : ℕ := v 0 + v 1 + v 2

def lower (v : Triple) (i : Fin 3) : Triple := Function.update v i (v i - 1)
def raise (v : Triple) (i : Fin 3) : Triple := Function.update v i (v i + 1)
def expandRoots (v : Triple) (i : Fin 3) : Triple := fun j => if j = i then v j - 1 else v j + 1

def good (l r : Triple) : ℤ := ThreeTypeGood.count (l 0) (l 1) (l 2) (r 0) (r 1) (r 2)

theorem total_ge (v : Triple) (i : Fin 3) : v i ≤ total v := by
  fin_cases i <;> simp [total] <;> omega

theorem total_lower (v : Triple) (i : Fin 3) (hv : 0 < v i) : total (lower v i) + 1 = total v := by
  fin_cases i <;> simp [total, lower] at * <;> omega

theorem total_raise (v : Triple) (i : Fin 3) : total (raise v i) = total v + 1 := by
  fin_cases i <;> simp [total, raise] <;> omega

theorem total_expandRoots (v : Triple) (i : Fin 3) (hv : 0 < v i) :
    total (expandRoots v i) = total v + 1 := by
  fin_cases i <;> simp [total, expandRoots] at * <;> omega

theorem lower_raise (v : Triple) (i : Fin 3) : lower (raise v i) i = v := by
  funext j
  by_cases h : j = i
  · subst j
    simp [lower, raise]
  · simp [lower, raise, h]

theorem raise_lower (v : Triple) (i : Fin 3) (hv : 0 < v i) : raise (lower v i) i = v := by
  funext j
  by_cases h : j = i
  · subst j
    simp [lower, raise, Nat.sub_add_cancel (Nat.succ_le_of_lt hv)]
  · simp [lower, raise, h]

theorem good_leaf (l r : Triple) (i : Fin 3) (hl : 0 < l i) :
    good l r = good (lower l i) r +
      if 0 < r i then good (expandRoots l i) (lower r i) else 0 := by
  fin_cases i
  · simpa [good, lower, expandRoots] using
      ThreeTypeGood.count_leaf_first (l 0) (l 1) (l 2) (r 0) (r 1) (r 2) hl
  · simpa [good, lower, expandRoots] using
      ThreeTypeGood.count_leaf_second (l 0) (l 1) (l 2) (r 0) (r 1) (r 2) hl
  · simpa [good, lower, expandRoots] using
      ThreeTypeGood.count_leaf_third (l 0) (l 1) (l 2) (r 0) (r 1) (r 2) hl

theorem good_zero_of_negative_leaf (l r : Triple) (i : Fin 3)
    (h : l i + total r < 2 * r i) : good l r = 0 := by
  fin_cases i
  · apply ThreeTypeGood.raw_zero_of_first_lt
    change l 0 + r 1 + r 2 < r 0
    change l 0 + total r < 2 * r 0 at h
    unfold total at h
    omega
  · apply ThreeTypeGood.raw_zero_of_second_lt
    change l 1 + r 0 + r 2 < r 1
    change l 1 + total r < 2 * r 1 at h
    unfold total at h
    omega
  · apply ThreeTypeGood.raw_zero_of_third_lt
    change l 2 + r 0 + r 1 < r 2
    change l 2 + total r < 2 * r 2 at h
    unfold total at h
    omega

abbrev Counts (n : ℕ) := ↥(Finset.finAntidiagonal 3 n)

theorem mem_counts_iff (v : Triple) (n : ℕ) : v ∈ Finset.finAntidiagonal 3 n ↔ total v = n := by
  simp [Finset.mem_finAntidiagonal, total, Fin.sum_univ_succ, Nat.add_assoc]

theorem total_counts {n : ℕ} (r : Counts n) : total r.val = n :=
  (mem_counts_iff r.val n).mp r.property

def positiveCountsEquiv (n : ℕ) (i : Fin 3) :
    {r : Counts (n + 1) // 0 < r.val i} ≃ Counts n where
  toFun r := ⟨lower r.val.val i, (mem_counts_iff _ n).mpr (by
    have h := total_lower r.val.val i r.property
    have hn := total_counts r.val
    omega)⟩
  invFun r := ⟨⟨raise r.val i, (mem_counts_iff _ (n + 1)).mpr (by
    rw [total_raise, total_counts r])⟩, by simp [raise]⟩
  left_inv r := by
    apply Subtype.ext
    apply Subtype.ext
    exact raise_lower r.val.val i r.property
  right_inv r := Subtype.ext (lower_raise r.val i)

def leafExponent (l r : Triple) (j : Fin 3) : ℕ := l j + total r - 2 * r j

def monomial {R : Type*} [CommMonoid R] (u : Fin 3 → R) (l r : Triple) : R :=
  ∏ j : Fin 3, u j ^ leafExponent l r j

def weight {R : Type*} [CommRing R] (u : Fin 3 → R) (l r : Triple) : R :=
  (good l r : R) * monomial u l r

def candidate {R : Type*} [CommRing R] (u : Fin 3 → R) (l : Triple) (n : ℕ) : R :=
  ∑ r : Counts n, weight u l r.val

theorem sum_shift_counts {R : Type*} [AddCommMonoid R] (n : ℕ) (i : Fin 3) (W : Triple → R) :
    (∑ r : Counts (n + 1), if 0 < r.val i then W (lower r.val i) else 0) =
      ∑ r : Counts n, W r.val := by
  classical
  rw [← Finset.sum_filter]
  have hp : ∀ r : Counts (n + 1),
      r ∈ Finset.univ.filter (fun r : Counts (n + 1) => 0 < r.val i) ↔ 0 < r.val i := by simp
  exact (Finset.sum_subtype _ hp (fun r : Counts (n + 1) => W (lower r.val i))).trans
    ((positiveCountsEquiv n i).sum_comp (fun r : Counts n => W r.val))

theorem leafExponent_lower_succ (l r : Triple) (i : Fin 3) (hl : 0 < l i)
    (hE : 0 < leafExponent l r i) : leafExponent l r i = leafExponent (lower l i) r i + 1 := by
  change l i + total r - 2 * r i = (lower l i i) + total r - 2 * r i + 1
  rw [show lower l i i = l i - 1 by simp [lower]]
  unfold leafExponent at hE
  omega

theorem leafExponent_lower_other (l r : Triple) (i j : Fin 3) (h : j ≠ i) :
    leafExponent l r j = leafExponent (lower l i) r j := by
  simp [leafExponent, lower, h]

theorem leafExponent_expand_lower (l r : Triple) (i j : Fin 3)
    (hl : 0 < l i) (hr : 0 < r i) :
    leafExponent (expandRoots l i) (lower r i) j = leafExponent l r j := by
  have ht := total_lower r i hr
  have hb := total_ge r i
  by_cases h : j = i
  · subst j
    change (if i = i then l i - 1 else l i + 1) + total (lower r i) - 2 * lower r i i = l i + total r - 2 * r i
    rw [ite_eq_left rfl, show lower r i i = r i - 1 by simp [lower]]
    omega
  · change (if j = i then l j - 1 else l j + 1) + total (lower r i) - 2 * lower r i j =
      l j + total r - 2 * r j
    rw [ite_eq_right h, show lower r i j = r j by simp [lower, h]]
    omega

theorem prod_powers_succ_at {R : Type*} [CommMonoid R] (u : Fin 3 → R)
    (e f : Triple) (i : Fin 3) (hi : f i = e i + 1) (hj : ∀ j, j ≠ i → f j = e j) :
    (∏ j : Fin 3, u j ^ f j) = u i * ∏ j : Fin 3, u j ^ e j := by
  have he : (∏ j ∈ Finset.univ.erase i, u j ^ f j) = ∏ j ∈ Finset.univ.erase i, u j ^ e j := by
    apply Finset.prod_congr rfl
    intro j hmem
    rw [hj j (Finset.mem_erase.mp hmem).1]
  calc
    _ = u i ^ f i * ∏ j ∈ Finset.univ.erase i, u j ^ f j :=
      (Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)).symm
    _ = u i * (u i ^ e i * ∏ j ∈ Finset.univ.erase i, u j ^ e j) := by
      rw [he, hi, pow_succ]
      ac_rfl
    _ = _ := congrArg (fun z => u i * z)
      (Finset.mul_prod_erase Finset.univ (fun j => u j ^ e j) (Finset.mem_univ i))

/-- The surviving leaf contributes its original weight; a zero leaf exponent has zero candidate coefficient. -/
theorem weight_surviving_leaf {R : Type*} [CommRing R] (u : Fin 3 → R)
    (l r : Triple) (i : Fin 3) (hl : 0 < l i) :
    u i * weight u (lower l i) r = (good (lower l i) r : R) * monomial u l r := by
  by_cases hE : 0 < leafExponent l r i
  · have hm : monomial u l r = u i * monomial u (lower l i) r :=
      prod_powers_succ_at u _ _ i (leafExponent_lower_succ l r i hl hE)
        (fun j hj => leafExponent_lower_other l r i j hj)
    rw [hm, weight]
    ring
  · have hg : good (lower l i) r = 0 := by
      apply good_zero_of_negative_leaf _ _ i
      change lower l i i + total r < 2 * r i
      rw [show lower l i i = l i - 1 by simp [lower]]
      unfold leafExponent at hE
      omega
    simp [weight, hg]

theorem monomial_expand_lower {R : Type*} [CommMonoid R] (u : Fin 3 → R)
    (l r : Triple) (i : Fin 3) (hl : 0 < l i) (hr : 0 < r i) :
    monomial u (expandRoots l i) (lower r i) = monomial u l r := by
  apply Finset.prod_congr rfl
  intro j _
  rw [leafExponent_expand_lower l r i j hl hr]

/-- The determinant candidate obeys the actual weighted single-root forest recurrence pointwise. -/
theorem weight_leaf {R : Type*} [CommRing R] (u : Fin 3 → R)
    (l r : Triple) (i : Fin 3) (hl : 0 < l i) :
    weight u l r = u i * weight u (lower l i) r +
      if 0 < r i then weight u (expandRoots l i) (lower r i) else 0 := by
  have hg := good_leaf l r i hl
  rw [weight_surviving_leaf u l r i hl]
  by_cases hr : 0 < r i
  · rw [ite_eq_left hr] at hg ⊢
    rw [weight, hg, Int.cast_add, add_mul, weight, monomial_expand_lower u l r i hl hr]
  · rw [ite_eq_right hr] at hg ⊢
    rw [weight, hg, add_zero]
    simp only [add_zero]

/-- Actual internal count is lowered exactly once when a root is expanded. -/
theorem candidate_leaf_succ {R : Type*} [CommRing R] (u : Fin 3 → R)
    (l : Triple) (i : Fin 3) (hl : 0 < l i) (n : ℕ) :
    candidate u l (n + 1) = u i * candidate u (lower l i) (n + 1) + candidate u (expandRoots l i) n := by
  unfold candidate
  calc
    _ = ∑ r : Counts (n + 1), (u i * weight u (lower l i) r.val +
        if 0 < r.val i then weight u (expandRoots l i) (lower r.val i) else 0) := by
      apply Finset.sum_congr rfl
      intro r _
      exact weight_leaf u l r.val i hl
    _ = _ := by rw [Finset.sum_add_distrib, ← Finset.mul_sum, sum_shift_counts]

theorem triple_eq_zero_of_total_zero (v : Triple) (h : total v = 0) : v = 0 := by
  unfold total at h
  funext i
  fin_cases i
  · change v 0 = 0
    omega
  · change v 1 = 0
    omega
  · change v 2 = 0
    omega

def zeroCounts : Counts 0 := ⟨0, (mem_counts_iff _ _).mpr rfl⟩

theorem counts_zero_eq (r : Counts 0) : r = zeroCounts :=
  Subtype.ext (triple_eq_zero_of_total_zero r.val (total_counts r))

theorem candidate_zero {R : Type*} [CommRing R] (u : Fin 3 → R) (l : Triple) :
    candidate u l 0 = ∏ j : Fin 3, u j ^ l j := by
  letI : Unique (Counts 0) := { default := zeroCounts, uniq := counts_zero_eq }
  rw [candidate, Fintype.sum_unique, counts_zero_eq (default : Counts 0)]
  simp [weight, good, monomial, leafExponent, zeroCounts, total]

theorem candidate_empty {R : Type*} [CommRing R] (u : Fin 3 → R) (n : ℕ) :
    candidate u 0 n = if n = 0 then 1 else 0 := by
  by_cases hn : n = 0
  · subst n
    rw [candidate_zero]
    simp
  · rw [ite_eq_right hn, candidate]
    apply Finset.sum_eq_zero
    intro r _
    have hg : good 0 r.val = 0 := by
      change ThreeTypeGood.count 0 0 0 (r.val 0) (r.val 1) (r.val 2) = 0
      rw [ThreeTypeGood.count_empty, ite_eq_right]
      intro hz
      exact hn ((total_counts r).symm.trans hz)
    simp [weight, hg]

theorem candidate_leaf_zero {R : Type*} [CommRing R] (u : Fin 3 → R)
    (l : Triple) (i : Fin 3) (hl : 0 < l i) :
    candidate u l 0 = u i * candidate u (lower l i) 0 := by
  rw [candidate_zero, candidate_zero]
  apply prod_powers_succ_at u _ _ i
  · change l i = lower l i i + 1
    rw [show lower l i i = l i - 1 by simp [lower]]
    omega
  · intro j hj
    simp [lower, hj]

def forest {R : Type*} [CommRing R] (G : Fin 3 → PowerSeries R) (l : Triple) : PowerSeries R :=
  ∏ j : Fin 3, G j ^ l j

theorem forest_raise {R : Type*} [CommRing R] (G : Fin 3 → PowerSeries R) (l : Triple) (i : Fin 3) :
    forest G (raise l i) = G i * forest G l := by
  exact prod_powers_succ_at G l (raise l i) i (by simp [raise]) (fun j hj => by simp [raise, hj])

theorem forest_lower {R : Type*} [CommRing R] (G : Fin 3 → PowerSeries R)
    (l : Triple) (i : Fin 3) (hl : 0 < l i) : forest G l = G i * forest G (lower l i) := by
  apply prod_powers_succ_at G _ _ i
  · change l i = lower l i i + 1
    rw [show lower l i i = l i - 1 by simp [lower]]
    omega
  · intro j hj
    simp [lower, hj]

theorem expandRoots_eq (l : Triple) (i : Fin 3) :
    expandRoots l i = raise (raise (lower l i) (leftType i)) (rightType i) := by
  funext j
  fin_cases i <;> fin_cases j <;> simp [expandRoots, raise, lower, leftType, rightType]

theorem forest_expand {R : Type*} [CommRing R] (G : Fin 3 → PowerSeries R) (l : Triple) (i : Fin 3) :
    forest G (expandRoots l i) = G (leftType i) * G (rightType i) * forest G (lower l i) := by
  rw [expandRoots_eq, forest_raise, forest_raise]
  ring

/-- Actual forests satisfy exactly the single-leaf recurrence verified for the determinant candidate. -/
theorem forest_leaf {R : Type*} [CommRing R] (u : Fin 3 → R) (G : Fin 3 → PowerSeries R)
    (hG : ∀ i, G i = PowerSeries.C (u i) + PowerSeries.X * G (leftType i) * G (rightType i))
    (l : Triple) (i : Fin 3) (hl : 0 < l i) :
    forest G l = PowerSeries.C (u i) * forest G (lower l i) + PowerSeries.X * forest G (expandRoots l i) := by
  rw [forest_lower G l i hl, hG i, forest_expand]
  ring

theorem exists_pos_of_total_pos (l : Triple) (h : 0 < total l) : ∃ i : Fin 3, 0 < l i := by
  by_cases h0 : 0 < l 0
  · exact ⟨0, h0⟩
  · by_cases h1 : 0 < l 1
    · exact ⟨1, h1⟩
    · exact ⟨2, by unfold total at h; omega⟩

/-- Exact Good forest extraction, including empty forests and every exceptional index. -/
theorem forest_coefficient {R : Type*} [CommRing R] (u : Fin 3 → R) (G : Fin 3 → PowerSeries R)
    (hG : ∀ i, G i = PowerSeries.C (u i) + PowerSeries.X * G (leftType i) * G (rightType i)) :
    ∀ n l, PowerSeries.coeff n (forest G l) = candidate u l n := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ihn =>
    have hroots : ∀ m l, total l = m → PowerSeries.coeff n (forest G l) = candidate u l n := by
      intro m
      induction m using Nat.strong_induction_on with
      | h m ihm =>
        intro l hlm
        by_cases hz : total l = 0
        · have hl := triple_eq_zero_of_total_zero l hz
          rw [hl, candidate_empty]
          simp [forest, PowerSeries.coeff_one]
        · obtain ⟨i, hi⟩ := exists_pos_of_total_pos l (by omega)
          have htotal := total_lower l i hi
          have hlow := ihm (total (lower l i)) (by omega) (lower l i) rfl
          cases n with
          | zero =>
            rw [forest_leaf u G hG l i hi, map_add, PowerSeries.coeff_C_mul,
              PowerSeries.coeff_zero_X_mul, add_zero, hlow, candidate_leaf_zero u l i hi]
          | succ k =>
            rw [forest_leaf u G hG l i hi, map_add, PowerSeries.coeff_C_mul,
              PowerSeries.coeff_succ_X_mul, hlow, ihn k (by omega) (expandRoots l i), candidate_leaf_succ u l i hi k]
    intro l
    exact hroots (total l) l rfl

def singletonRoots (i : Fin 3) : Triple := fun j => if j = i then 1 else 0

theorem forest_singleton {R : Type*} [CommRing R] (G : Fin 3 → PowerSeries R) (i : Fin 3) :
    forest G (singletonRoots i) = G i := by
  fin_cases i <;> simp [forest, singletonRoots, Fin.prod_univ_succ]

/-- An independently constructed core series, from the accepted finite core recurrence. -/
def coreSeries {R : Type*} [CommRing R] (H : Fin 3 → R) (i : Fin 3) : PowerSeries R :=
  PowerSeries.mk (fun n => coreCoefficient H n i)

theorem coreSeries_system {R : Type*} [CommRing R] (H : Fin 3 → R) : ∀ i,
    coreSeries H i = PowerSeries.C (H i) + PowerSeries.X * coreSeries H (leftType i) * coreSeries H (rightType i) := by
  intro i
  apply PowerSeries.ext
  intro n
  cases n with
  | zero => simp [coreSeries, mul_assoc]
  | succ n =>
    conv_lhs => rw [coreSeries, PowerSeries.coeff_mk]
    rw [map_add, PowerSeries.coeff_C_of_ne_zero (Nat.succ_ne_zero n), zero_add,
      mul_assoc, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_mul,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.sum_range, coreCoefficient_succ]
    apply Finset.sum_congr rfl
    intro k _
    simp only [coreSeries, PowerSeries.coeff_mk]

/-- The exact Good expression for the independent core polynomial, including internal count zero. -/
theorem coreCoefficient_good {R : Type*} [CommRing R] (H : Fin 3 → R) (n : ℕ) (i : Fin 3) :
    coreCoefficient H n i = candidate H (singletonRoots i) n := by
  have h := forest_coefficient H (coreSeries H) (coreSeries_system H) n (singletonRoots i)
  rw [forest_singleton] at h
  simpa only [coreSeries, PowerSeries.coeff_mk] using h

/-- Convert the single remaining y variable to ordinary power series, preserving every coefficient. -/
def toYSeries (R : Type*) [CommRing R] : MvPowerSeries (Fin 1) R →+* PowerSeries R :=
  (PowerSeries.map (MvPowerSeries.constantCoeff : MvPowerSeries (Fin 0) R →+* R)).comp
    (MvPowerSeries.finSuccEquiv R 0).toRingHom

theorem toYSeries_coeff {R : Type*} [CommRing R] (P : MvPowerSeries (Fin 1) R) (n : ℕ) :
    PowerSeries.coeff n (toYSeries R P) = MvPowerSeries.coeff (Finsupp.single (0 : Fin 1) n) P := by
  rw [toYSeries, RingHom.comp_apply, PowerSeries.coeff_map]
  change MvPowerSeries.coeff (0 : Fin 0 →₀ ℕ)
    (PowerSeries.coeff n (MvPowerSeries.finSuccEquiv R 0 P)) = _
  rw [MvPowerSeries.coeff_coeff_finSuccEquiv]
  have he : (0 : Fin 0 →₀ ℕ).cons n = Finsupp.single (0 : Fin 1) n := by
    ext j
    fin_cases j
    change (Finsupp.cons n (0 : Fin 0 →₀ ℕ)) 0 = (Finsupp.single (0 : Fin 1) n) 0
    rw [Finsupp.cons_zero, Finsupp.single_eq_same]
  rw [he]

@[simp] theorem toYSeries_C {R : Type*} [CommRing R] (u : R) :
    toYSeries R (MvPowerSeries.C u) = PowerSeries.C u := by
  change PowerSeries.map (MvPowerSeries.constantCoeff : MvPowerSeries (Fin 0) R →+* R)
    (MvPowerSeries.finSuccEquiv R 0 (MvPowerSeries.C u)) = PowerSeries.C u
  rw [MvPowerSeries.finSuccEquiv_C, PowerSeries.map_C]
  simp

@[simp] theorem toYSeries_X {R : Type*} [CommRing R] :
    toYSeries R (MvPowerSeries.X (0 : Fin 1)) = PowerSeries.X := by
  change PowerSeries.map (MvPowerSeries.constantCoeff : MvPowerSeries (Fin 0) R →+* R)
    (MvPowerSeries.finSuccEquiv R 0 (MvPowerSeries.X (0 : Fin 1))) = PowerSeries.X
  rw [MvPowerSeries.finSuccEquiv_X_zero, PowerSeries.map_X]

/-- Projection to the y-leaf coefficient ring of the actual two-variable series. -/
def innerProjection (R : Type*) [CommRing R] : MvPowerSeries (Fin 2) R →+* MvPowerSeries (Fin 1) R :=
  PowerSeries.constantCoeff.comp (splitX R).toRingHom

@[simp] theorem innerProjection_C {R : Type*} [CommRing R] (u : R) :
    innerProjection R (MvPowerSeries.C u) = MvPowerSeries.C u := by
  change PowerSeries.constantCoeff (splitX R (MvPowerSeries.C u)) = _
  rw [MvPowerSeries.finSuccEquiv_C, PowerSeries.constantCoeff_C]

@[simp] theorem innerProjection_y {R : Type*} [CommRing R] :
    innerProjection R (MvPowerSeries.X (1 : Fin 2)) = MvPowerSeries.X (0 : Fin 1) := by
  change PowerSeries.constantCoeff (splitX R (MvPowerSeries.X (1 : Fin 2))) = _
  rw [show splitX R (MvPowerSeries.X (1 : Fin 2)) = PowerSeries.C (MvPowerSeries.X (0 : Fin 1)) from
    MvPowerSeries.finSuccEquiv_X_succ (R := R) (0 : Fin 1), PowerSeries.constantCoeff_C]

def leafWeights {R : Type*} (u v w : R) : Fin 3 → R := ![u, v, w]

section ActualForest
variable {R : Type*} [CommRing R] [Algebra ℚ R]

theorem innerPureLeaves_system (u v w : R) : ∀ i,
    innerPureLeaves u v w i = MvPowerSeries.C (leafWeights u v w i) +
      MvPowerSeries.X (0 : Fin 1) * innerPureLeaves u v w (leftType i) * innerPureLeaves u v w (rightType i) := by
  intro i
  have h := congrArg (innerProjection R) (pureStates_system u v w i)
  have hl : leafStates u v w i = MvPowerSeries.C (leafWeights u v w i) := by fin_cases i <;> rfl
  rw [hl] at h
  simp only [map_add, map_mul, innerProjection_C, innerProjection_y] at h
  exact h

def actualPureSeries (u v w : R) (i : Fin 3) : PowerSeries R :=
  toYSeries R (innerPureLeaves u v w i)

theorem actualPureSeries_system (u v w : R) : ∀ i,
    actualPureSeries u v w i = PowerSeries.C (leafWeights u v w i) +
      PowerSeries.X * actualPureSeries u v w (leftType i) * actualPureSeries u v w (rightType i) := by
  intro i
  have h := congrArg (toYSeries R) (innerPureLeaves_system u v w i)
  simp only [map_add, map_mul, toYSeries_C, toYSeries_X] at h
  exact h

/-- All actual pure-forest coefficients equal the Good determinant sum, without exceptional-index assumptions. -/
theorem actual_pure_forest_coefficient (u v w : R) (l : Triple) (n : ℕ) :
    MvPowerSeries.coeff (Finsupp.single (0 : Fin 1) n)
      (∏ j : Fin 3, innerPureLeaves u v w j ^ l j) = candidate (leafWeights u v w) l n := by
  rw [← toYSeries_coeff]
  simp only [map_prod, map_pow]
  exact forest_coefficient _ _ (actualPureSeries_system u v w) n l

theorem intCast_series (z : ℤ) : (z : MvPowerSeries (Fin 1) R) = MvPowerSeries.C (z : R) := by
  symm
  exact map_intCast MvPowerSeries.C z

/-- Original plane-tree enumeration as the exact core/forest C(l,r) convolution. -/
theorem actual_tree_core_forest_C (u v w : R) (a b : ℕ) :
    MvPowerSeries.coeff (xyGrade a b) (Ze u v w) =
      ∑ r : Counts a, (good (singletonRoots 0) r.val : R) *
        candidate (leafWeights u v w) (leafExponent (singletonRoots 0) r.val) b := by
  rw [Ze_coeff_eq_coreCoefficient, coreCoefficient_good]
  unfold candidate
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro r _
  change MvPowerSeries.coeff (Finsupp.single (0 : Fin 1) b)
    ((good (singletonRoots 0) r.val : MvPowerSeries (Fin 1) R) *
      ∏ j : Fin 3, innerPureLeaves u v w j ^ leafExponent (singletonRoots 0) r.val j) = _
  rw [intCast_series, MvPowerSeries.coeff_C_mul, actual_pure_forest_coefficient]
  rfl

/-- The fully explicit double Good/binomial sum from the frozen three-type derivation. -/
theorem actual_tree_core_forest_double (u v w : R) (a b : ℕ) :
    MvPowerSeries.coeff (xyGrade a b) (Ze u v w) =
      ∑ r : Counts a, ∑ t : Counts b,
        (good (singletonRoots 0) r.val : R) *
          (good (leafExponent (singletonRoots 0) r.val) t.val : R) *
            monomial (leafWeights u v w) (leafExponent (singletonRoots 0) r.val) t.val := by
  rw [actual_tree_core_forest_C]
  simp only [candidate, weight, Finset.mul_sum, mul_assoc]

end ActualForest

theorem counts_component_le {n : ℕ} (r : Counts n) (i : Fin 3) : r.val i ≤ n :=
  (total_ge r.val i).trans_eq (total_counts r)

/-- Every nonzero determinant coefficient has a genuinely nonnegative leaf vector. -/
theorem good_support (l r : Triple) (hg : good l r ≠ 0) (i : Fin 3) :
    2 * r i ≤ l i + total r := by
  by_contra h
  exact hg (good_zero_of_negative_leaf l r i (by omega))

/-- A nonempty actual forest term has positive upper indices whenever its coefficient survives. -/
theorem good_positive_upper (l r : Triple) (hn : 0 < total r) (hg : good l r ≠ 0) (i : Fin 3) :
    0 < l i + total r - r i := by
  have hs := good_support l r hg i
  omega

/-- The two stages preserve the exact leaf-flow vector; no truncated negative intermediate leaves are used. -/
theorem leafExponent_two_stage (l r t : Triple) (hg : good l r ≠ 0) (j : Fin 3) :
    leafExponent (leafExponent l r) t j = l j + total r + total t - 2 * r j - 2 * t j := by
  have hs := good_support l r hg j
  unfold leafExponent
  omega

theorem monomial_two_stage {R : Type*} [CommMonoid R] (u : Fin 3 → R)
    (l r t : Triple) (hg : good l r ≠ 0) :
    monomial u (leafExponent l r) t =
      ∏ j : Fin 3, u j ^ (l j + total r + total t - 2 * r j - 2 * t j) := by
  apply Finset.prod_congr rfl
  intro j _
  rw [leafExponent_two_stage l r t hg j]

section ActualFlat
variable {R : Type*} [CommRing R] [Algebra ℚ R]

/-- Exact explicit original-tree core/forest formula with the paper's final leaf exponents. -/
theorem actual_tree_core_forest_flat (u v w : R) (a b : ℕ) :
    MvPowerSeries.coeff (xyGrade a b) (Ze u v w) =
      ∑ r : Counts a, ∑ t : Counts b,
        (good (singletonRoots 0) r.val : R) *
          (good (leafExponent (singletonRoots 0) r.val) t.val : R) *
            ∏ j : Fin 3, leafWeights u v w j ^
              (singletonRoots 0 j + a + b - 2 * r.val j - 2 * t.val j) := by
  rw [actual_tree_core_forest_double]
  apply Finset.sum_congr rfl
  intro r _
  by_cases hr : good (singletonRoots 0) r.val = 0
  · simp only [hr, Int.cast_zero, zero_mul, Finset.sum_const_zero]
  · apply Finset.sum_congr rfl
    intro t _
    have hm := monomial_two_stage (leafWeights u v w) (singletonRoots 0) r.val t.val hr
    rw [total_counts r, total_counts t] at hm
    rw [hm]

/-- Direct coefficient interface for the original scalar tree enumerator used by the physical-source modules. -/
theorem ZeCoeff_eq_good_double (u v w : R) (a b : ℕ) :
    ZeCoeff u v w a b =
      ∑ r : Counts a, ∑ t : Counts b,
        (good (singletonRoots 0) r.val : R) *
          (good (leafExponent (singletonRoots 0) r.val) t.val : R) *
            ∏ j : Fin 3, leafWeights u v w j ^
              (singletonRoots 0 j + a + b - 2 * r.val j - 2 * t.val j) := by
  simpa only [coeff_Ze, xyGrade_zero, xyGrade_one] using actual_tree_core_forest_flat u v w a b

end ActualFlat

end
end Schett.ForestGood
