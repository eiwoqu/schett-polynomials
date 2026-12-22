import Schett.TreeSubtree
import Mathlib.Data.List.OfFn

/-!
Root-label classification, exact label-count shifts and an ordered forest
of actual extracted trees. No analytic generating-function formula is used.
-/
namespace Schett

attribute [local instance] Classical.propDecidable

/-- A finite rooted tree with its original root-label marker retained. -/
abbrev MarkedTree := Σ n : ℕ, Fin 3 × Tree n

namespace Tree

/-- Weak edge inequalities imply the full path/prefix inequality. -/
theorem label_le_of_prefix {n : ℕ} (T : Tree n) {p v : Address n}
    (hp : p ∈ T.nodes) (hv : v ∈ T.nodes) (hpv : Address.IsPrefix p v) :
    T.label p ≤ T.label v := by
  have hgeneral : ∀ d, ∀ v : Address n, v ∈ T.nodes → v.1.val = d →
      ∀ p : Address n, p ∈ T.nodes → Address.IsPrefix p v → T.label p ≤ T.label v := by
    intro d
    induction d using Nat.strong_induction_on with
    | h d ih =>
      intro v hv hd p hp hpv
      by_cases he : p = v
      · simp only [he, le_refl]
      · have hlt : p.1.val < v.1.val := by
          have hle := hpv.1
          by_contra hh
          exact he (hpv.eq_of_depth_eq (by omega))
        obtain ⟨q, hq, hqv⟩ := T.prefix_closed v hv (by omega)
        have hqd : q.1.val < d := by have h := hqv.1; omega
        have hpq : Address.IsPrefix p q := hpv.of_common_extension
          (Address.isPrefix_of_child hqv) (by have h := hqv.1; omega)
        exact (ih q.1.val hqd q hq rfl p hp hpq).trans (T.weak_edges q hq v hv hqv)
  exact hgeneral v.1.val v hv rfl p hp hpv

/-- A tree with a single zero-labelled vertex has that vertex at its root. -/
theorem eq_root_of_label_zero {n : ℕ} (T : Tree n) (hzero : T.labelCount 0 = 1)
    {v : Address n} (hv : v ∈ T.nodes) (hlabel : T.label v = 0) : v = Address.root n := by
  classical
  unfold labelCount at hzero
  obtain ⟨z, hz⟩ := Finset.card_eq_one.mp hzero
  have hr : Address.root n = z := Finset.mem_singleton.mp
    (hz ▸ Finset.mem_filter.mpr ⟨T.root_mem, T.root_label⟩)
  have hvz : v = z := Finset.mem_singleton.mp
    (hz ▸ Finset.mem_filter.mpr ⟨hv, hlabel⟩)
  exact hvz.trans hr.symm

theorem rootChild_label_mono {n : ℕ} (T : Tree n) {p q : Address n}
    (hp : p ∈ T.rootChildren) (hq : q ∈ T.rootChildren)
    (hpos : Address.childIndex p ≤ Address.childIndex q) : T.label p ≤ T.label q := by
  have hpT := (T.mem_rootChildren p).mp hp
  have hqT := (T.mem_rootChildren q).mp hq
  apply T.weak_siblings (Address.root n) T.root_mem p hpT.1 q hqT.1
  refine ⟨hpT.2, hqT.2, ?_⟩
  intro hpPos hqPos
  change (Address.last p hpPos).val ≤ (Address.last q hqPos).val
  simpa only [Address.childIndex_eq_last p hpPos, Address.childIndex_eq_last q hqPos] using hpos

/-- Label 2 is inherited throughout a descendant block rooted at label 2. -/
theorem label_two_on_subtree {n : ℕ} (T : Tree n) {p v : Address n}
    (hp : p ∈ T.nodes) (hlabel : T.label p = 2) (hv : v ∈ T.subtreeNodes p) :
    T.label v = 2 := by
  have hvT := (T.mem_subtreeNodes p v).mp hv
  have hle := T.label_le_of_prefix hp hvT.1 hvT.2
  rw [hlabel] at hle
  apply Fin.ext
  have hlt := (T.label v).isLt
  change 2 ≤ (T.label v).val at hle
  omega

/-- Count one label in the occupied descendant block before resetting its root. -/
noncomputable def subtreeLabelCount {n : ℕ} (T : Tree n) (p : Address n) (k : Fin 3) : ℕ :=
  ((T.subtreeNodes p).filter fun v => T.label v = k).card

/-- A filter count separates one distinguished occupied point exactly. -/
theorem filter_card_erase_add {α : Type*} [DecidableEq α] (s : Finset α) (p : α) (hp : p ∈ s)
    (P : α → Prop) [DecidablePred P] :
    (s.filter P).card = ((s.erase p).filter P).card + if P p then 1 else 0 := by
  classical
  by_cases hP : P p
  · have hmem : p ∈ s.filter P := Finset.mem_filter.mpr ⟨hp, hP⟩
    have he : (s.filter P).erase p = (s.erase p).filter P := by
      ext v
      simp only [Finset.mem_erase, Finset.mem_filter]
      tauto
    have hcard := Finset.card_erase_add_one hmem
    rw [he] at hcard
    simpa only [ite_eq_left hP] using hcard.symm
  · have he : s.filter P = (s.erase p).filter P := by
      ext v
      simp only [Finset.mem_filter, Finset.mem_erase]
      constructor
      · rintro ⟨hv, hvP⟩
        exact ⟨⟨fun he => hP (he ▸ hvP), hv⟩, hvP⟩
      · exact fun h => ⟨h.1.2, h.2⟩
    simp only [ite_eq_right hP, Nat.add_zero, he]

/-- A reset root has label zero, while all other transported labels are unchanged. -/
theorem extractSubtree_label_if {n : ℕ} (T : Tree n) (p : Address n) (hp : p ∈ T.nodes)
    (v : ↥(T.subtreeNodes p)) :
    (T.extractSubtree p hp).label (T.subtreeAddress p v) =
      if v.val = p then 0 else T.label v.val := by
  by_cases he : v.val = p
  · rw [ite_eq_left he, (T.subtreeAddress_eq_root_iff p hp v).mpr he]
    exact (T.extractSubtree p hp).root_label
  · rw [ite_eq_right he]
    exact T.extractSubtree_label_nonroot p hp v he

/-- The exact reset count, first expressed with the old root omitted. -/
theorem extractSubtree_labelCount_erase {n : ℕ} (T : Tree n) (p : Address n)
    (hp : p ∈ T.nodes) (k : Fin 3) :
    (T.extractSubtree p hp).labelCount k =
      (((T.subtreeNodes p).erase p).filter fun v => T.label v = k).card +
        if (0 : Fin 3) = k then 1 else 0 := by
  classical
  let P : Address n → Prop := fun v => (if v = p then (0 : Fin 3) else T.label v) = k
  let Q : Address (T.subtreeNodes p).card → Prop := fun x => (T.extractSubtree p hp).label x = k
  have hcard := T.subtreeAddress_filter_card p P Q (by
    intro v
    simp only [P, Q, T.extractSubtree_label_if p hp v])
  have hnew : (T.extractSubtree p hp).labelCount k = ((T.subtreeImageNodes p).filter Q).card := by
    unfold labelCount
    apply congrArg Finset.card
    ext v
    simp only [Finset.mem_filter, extractSubtree_nodes, Q]
  rw [hnew, ← hcard]
  have hsep := filter_card_erase_add (T.subtreeNodes p) p (T.subtree_root_mem hp) P
  rw [hsep]
  apply congrArg₂ Nat.add
  · apply congrArg Finset.card
    ext v
    simp only [Finset.mem_filter, Finset.mem_erase]
    by_cases he : v = p
    · simp [he]
    · simp only [P, ite_eq_right he]
  · simp [P]

/-- Exact additive shift for every label, with no truncated-subtraction convention. -/
theorem extractSubtree_labelCount_shift {n : ℕ} (T : Tree n) (p : Address n)
    (hp : p ∈ T.nodes) (k : Fin 3) :
    (T.extractSubtree p hp).labelCount k + (if T.label p = k then 1 else 0) =
      T.subtreeLabelCount p k + (if (0 : Fin 3) = k then 1 else 0) := by
  have hold := filter_card_erase_add (T.subtreeNodes p) p (T.subtree_root_mem hp)
    (fun v => T.label v = k)
  rw [T.extractSubtree_labelCount_erase p hp k]
  unfold subtreeLabelCount
  omega

/-- Every proper extracted descendant of an original label-2 root is label 2. -/
theorem extractSubtree_all_two_nonroot {n : ℕ} (T : Tree n) (p : Address n)
    (hp : p ∈ T.nodes) (hlabel : T.label p = 2)
    (x : Address (T.subtreeNodes p).card) (hx : x ∈ (T.extractSubtree p hp).nodes)
    (hne : x ≠ Address.root (T.subtreeNodes p).card) : (T.extractSubtree p hp).label x = 2 := by
  obtain ⟨v, rfl⟩ := (T.mem_subtreeImageNodes p x).mp hx
  have hvne : v.val ≠ p := fun he => hne ((T.subtreeAddress_eq_root_iff p hp v).mpr he)
  rw [T.extractSubtree_label_nonroot p hp v hvne]
  exact T.label_two_on_subtree hp hlabel v.property

theorem subtreeLabelCount_two {n : ℕ} (T : Tree n) (p : Address n)
    (hp : p ∈ T.nodes) (hlabel : T.label p = 2) :
    T.subtreeLabelCount p 2 = (T.subtreeNodes p).card := by
  unfold subtreeLabelCount
  have he : (T.subtreeNodes p).filter (fun v => T.label v = 2) = T.subtreeNodes p :=
    Finset.filter_eq_self.mpr fun _ hv => T.label_two_on_subtree hp hlabel hv
  rw [he]

theorem subtreeLabelCount_one_of_two {n : ℕ} (T : Tree n) (p : Address n)
    (hp : p ∈ T.nodes) (hlabel : T.label p = 2) : T.subtreeLabelCount p 1 = 0 := by
  unfold subtreeLabelCount
  apply Finset.card_eq_zero.mpr
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro v hv
  have hmem := Finset.mem_filter.mp hv
  have htwo := T.label_two_on_subtree hp hlabel hmem.1
  have hne : (2 : Fin 3) ≠ 1 := by decide
  exact hne (htwo.symm.trans hmem.2)

theorem extractSubtree_one_shift {n : ℕ} (T : Tree n) (p : Address n) (hp : p ∈ T.nodes) :
    (T.extractSubtree p hp).labelCount 1 + (if T.label p = 1 then 1 else 0) =
      T.subtreeLabelCount p 1 := by
  simpa using T.extractSubtree_labelCount_shift p hp 1

theorem extractSubtree_two_shift {n : ℕ} (T : Tree n) (p : Address n) (hp : p ∈ T.nodes) :
    (T.extractSubtree p hp).labelCount 2 + (if T.label p = 2 then 1 else 0) =
      T.subtreeLabelCount p 2 := by
  simpa using T.extractSubtree_labelCount_shift p hp 2

theorem extractSubtree_labelCount_one_of_two {n : ℕ} (T : Tree n) (p : Address n)
    (hp : p ∈ T.nodes) (hlabel : T.label p = 2) : (T.extractSubtree p hp).labelCount 1 = 0 := by
  have h := T.extractSubtree_one_shift p hp
  rw [T.subtreeLabelCount_one_of_two p hp hlabel] at h
  simpa [hlabel] using h

theorem extractSubtree_labelCount_two_of_two {n : ℕ} (T : Tree n) (p : Address n)
    (hp : p ∈ T.nodes) (hlabel : T.label p = 2) :
    (T.extractSubtree p hp).labelCount 2 + 1 = (T.subtreeNodes p).card := by
  have h := T.extractSubtree_two_shift p hp
  rw [T.subtreeLabelCount_two p hp hlabel] at h
  simpa [hlabel] using h

/-- Root-child canonical positions are injective on the actual root-child class. -/
theorem rootChild_index_injective {n : ℕ} (T : Tree n) :
    Function.Injective (fun p : ↥T.rootChildren => Address.childIndex p.val) := by
  intro p q he
  have hp := (T.mem_rootChildren p.val).mp p.property
  have hq := (T.mem_rootChildren q.val).mp q.property
  apply Subtype.ext
  apply Address.child_unique hp.2 hq.2
  apply Fin.ext
  simpa only [Address.childIndex_eq_last p.val (Address.child_depth_pos hp.2),
    Address.childIndex_eq_last q.val (Address.child_depth_pos hq.2)] using he

noncomputable def rootPositions {n : ℕ} (T : Tree n) : Finset ℕ :=
  T.rootChildren.image Address.childIndex

theorem rootPositions_card {n : ℕ} (T : Tree n) : T.rootPositions.card = T.rootChildren.card := by
  apply Finset.card_image_iff.mpr
  intro p hp q hq he
  exact congrArg Subtype.val (T.rootChild_index_injective
    (show Address.childIndex (⟨p, hp⟩ : ↥T.rootChildren).val =
      Address.childIndex (⟨q, hq⟩ : ↥T.rootChildren).val from he))

theorem rootPositions_downward_closed {n : ℕ} (T : Tree n) {x y : ℕ}
    (hx : x ∈ T.rootPositions) (hy : y < x) : y ∈ T.rootPositions := by
  obtain ⟨p, hp, hpos⟩ := Finset.mem_image.mp hx
  have hpT := (T.mem_rootChildren p).mp hp
  have hl := Address.childIndex_eq_last p (Address.child_depth_pos hpT.2)
  have hyLast : y < (Address.last p (Address.child_depth_pos hpT.2)).val := by omega
  let j : Fin n := ⟨y, hyLast.trans (Address.last p (Address.child_depth_pos hpT.2)).isLt⟩
  obtain ⟨d, hd, hrd, hlast⟩ := T.siblings_no_gaps (Address.root n) T.root_mem
    p hpT.1 hpT.2 j hyLast
  refine Finset.mem_image.mpr ⟨d, (T.mem_rootChildren d).mpr ⟨hd, hrd⟩, ?_⟩
  rw [Address.childIndex_eq_last d (Address.child_depth_pos hrd)]
  exact congrArg Fin.val hlast

/-- A finite downward-closed set of natural positions is its cardinality's initial segment. -/
theorem positions_eq_range_card (s : Finset ℕ)
    (hdown : ∀ x ∈ s, ∀ y < x, y ∈ s) : s = Finset.range s.card := by
  ext x
  simp only [Finset.mem_range]
  constructor
  · intro hx
    have hsub : Finset.range (x + 1) ⊆ s := by
      intro y hy
      have hle : y ≤ x := by have h := Finset.mem_range.mp hy; omega
      rcases lt_or_eq_of_le hle with hlt | he
      · exact hdown x hx y hlt
      · exact he.symm ▸ hx
    have hc : x + 1 ≤ s.card := by
      simpa only [Finset.card_range] using Finset.card_le_card hsub
    omega
  · intro hx
    by_contra hnot
    have hsub : s ⊆ Finset.range x := by
      intro y hy
      apply Finset.mem_range.mpr
      by_contra hnotlt
      have hxy : x ≤ y := by omega
      rcases lt_or_eq_of_le hxy with hlt | he
      · exact hnot (hdown y hy x hlt)
      · exact hnot (he.symm ▸ hy)
    have hc : s.card ≤ x := by
      simpa only [Finset.card_range] using Finset.card_le_card hsub
    omega

theorem rootPositions_eq_range {n : ℕ} (T : Tree n) :
    T.rootPositions = Finset.range T.rootChildren.card := by
  simpa only [T.rootPositions_card] using
    positions_eq_range_card T.rootPositions (fun _ hx _ hy => T.rootPositions_downward_closed hx hy)

theorem exists_rootChildAt {n : ℕ} (T : Tree n) (j : Fin T.rootChildren.card) :
    ∃ p ∈ T.rootChildren, Address.childIndex p = j.val := by
  have hj : j.val ∈ T.rootPositions := by
    rw [T.rootPositions_eq_range]
    exact Finset.mem_range.mpr j.isLt
  exact Finset.mem_image.mp hj

/-- The j-th root child in its actual canonical order; no arbitrary permutation is selected. -/
noncomputable def rootChildAt {n : ℕ} (T : Tree n) (j : Fin T.rootChildren.card) :
    ↥T.rootChildren :=
  ⟨Classical.choose (T.exists_rootChildAt j), (Classical.choose_spec (T.exists_rootChildAt j)).1⟩

@[simp] theorem rootChildAt_index {n : ℕ} (T : Tree n) (j : Fin T.rootChildren.card) :
    Address.childIndex (T.rootChildAt j).val = j.val :=
  (Classical.choose_spec (T.exists_rootChildAt j)).2

theorem rootChildAt_injective {n : ℕ} (T : Tree n) : Function.Injective T.rootChildAt := by
  intro i j he
  have hv := congrArg (fun p : ↥T.rootChildren => Address.childIndex p.val) he
  rw [T.rootChildAt_index i, T.rootChildAt_index j] at hv
  exact Fin.ext hv

theorem rootChildAt_surjective {n : ℕ} (T : Tree n) : Function.Surjective T.rootChildAt := by
  intro p
  have hmem : Address.childIndex p.val ∈ T.rootPositions :=
    Finset.mem_image.mpr ⟨p.val, p.property, rfl⟩
  rw [T.rootPositions_eq_range] at hmem
  let j : Fin T.rootChildren.card := ⟨Address.childIndex p.val, Finset.mem_range.mp hmem⟩
  refine ⟨j, T.rootChild_index_injective ?_⟩
  exact T.rootChildAt_index j

noncomputable def rootChildEquiv {n : ℕ} (T : Tree n) : Fin T.rootChildren.card ≃ ↥T.rootChildren :=
  Equiv.ofBijective T.rootChildAt ⟨T.rootChildAt_injective, T.rootChildAt_surjective⟩

/-- The ordered root-deletion forest consists of actual extracted trees and original flags. -/
noncomputable def rootForest {n : ℕ} (T : Tree n) (j : Fin T.rootChildren.card) : MarkedTree :=
  let p := T.rootChildAt j
  ⟨(T.subtreeNodes p.val).card, T.extractSubtreeMarked p.val ((T.mem_rootChildren p.val).mp p.property).1⟩

@[simp] theorem rootForest_flag {n : ℕ} (T : Tree n) (j : Fin T.rootChildren.card) :
    (T.rootForest j).2.1 = T.label (T.rootChildAt j).val := rfl

noncomputable def rootForestList {n : ℕ} (T : Tree n) : List MarkedTree := List.ofFn T.rootForest

@[simp] theorem rootForestList_length {n : ℕ} (T : Tree n) :
    T.rootForestList.length = T.rootChildren.card := List.length_ofFn

/-- Summation through the proved canonical root-child equivalence. -/
theorem sum_rootChildAt {n : ℕ} (T : Tree n) (f : Address n → ℕ) :
    (∑ j : Fin T.rootChildren.card, f (T.rootChildAt j).val) = ∑ p ∈ T.rootChildren, f p := by
  calc
    _ = ∑ p : ↥T.rootChildren, f p.val :=
      (T.rootChildEquiv).sum_comp (fun p => f p.val)
    _ = ∑ p ∈ T.rootChildren, f p := Finset.sum_coe_sort _ _

theorem rootForest_total_size {n : ℕ} (T : Tree n) :
    (∑ j : Fin T.rootChildren.card, (T.rootForest j).1) + 1 = n := by
  have hsum := T.sum_rootChildAt (fun p => (T.subtreeNodes p).card)
  have hparts := T.sum_rootChild_block_card
  have hn : 0 < n := by
    have hpos : 0 < T.nodes.card := Finset.card_pos.mpr ⟨_, T.root_mem⟩
    rw [T.card_nodes] at hpos
    exact hpos
  change (∑ j : Fin T.rootChildren.card, (T.subtreeNodes (T.rootChildAt j).val).card) + 1 = n
  omega

/-- Restricting the child-block partition by any predicate preserves the exact counts. -/
theorem sum_rootChild_filtered_card {n : ℕ} (T : Tree n)
    (P : Address n → Prop) [DecidablePred P] :
    (∑ p ∈ T.rootChildren, ((T.subtreeNodes p).filter P).card) =
      ((T.nodes.erase (Address.root n)).filter P).card := by
  have hd : (T.rootChildren : Set (Address n)).PairwiseDisjoint
      (fun p => (T.subtreeNodes p).filter P) := by
    intro p hp q hq hne
    exact (T.rootChild_blocks_disjoint hp hq hne).mono
      (Finset.filter_subset _ _) (Finset.filter_subset _ _)
  rw [← Finset.card_biUnion hd]
  have he : T.rootChildren.biUnion (fun p => (T.subtreeNodes p).filter P) =
      (T.rootChildren.biUnion T.subtreeNodes).filter P := by
    ext v
    simp only [Finset.mem_biUnion, Finset.mem_filter]
    constructor
    · rintro ⟨p, hp, hv, hvP⟩
      exact ⟨⟨p, hp, hv⟩, hvP⟩
    · rintro ⟨⟨p, hp, hv⟩, hvP⟩
      exact ⟨p, hp, hv, hvP⟩
  rw [he, T.rootChild_blocks_union]

theorem filter_nodes_card_eq_rootForest {n : ℕ} (T : Tree n)
    (P : Address n → Prop) [DecidablePred P] :
    (T.nodes.filter P).card =
      (∑ j : Fin T.rootChildren.card, ((T.subtreeNodes (T.rootChildAt j).val).filter P).card) +
        if P (Address.root n) then 1 else 0 := by
  rw [T.sum_rootChildAt (fun p => ((T.subtreeNodes p).filter P).card),
    T.sum_rootChild_filtered_card P]
  exact filter_card_erase_add T.nodes (Address.root n) T.root_mem P

@[simp] theorem rootForest_ee {n : ℕ} (T : Tree n) (j : Fin T.rootChildren.card) :
    (T.rootForest j).2.2.ee = T.subtreeEE (T.rootChildAt j).val :=
  T.extractSubtree_ee (T.rootChildAt j).val
    ((T.mem_rootChildren _).mp (T.rootChildAt j).property).1

@[simp] theorem rootForest_oe {n : ℕ} (T : Tree n) (j : Fin T.rootChildren.card) :
    (T.rootForest j).2.2.oe = T.subtreeOE (T.rootChildAt j).val :=
  T.extractSubtree_oe (T.rootChildAt j).val
    ((T.mem_rootChildren _).mp (T.rootChildAt j).property).1

/-- Exact parity-statistic conservation under actual root deletion. -/
theorem oe_eq_rootForest_ee_sum {n : ℕ} (T : Tree n) :
    T.oe = ∑ j : Fin T.rootChildren.card, (T.rootForest j).2.2.ee := by
  have h := T.filter_nodes_card_eq_rootForest
    (fun v => Odd v.1.val ∧ Even (T.outdegree v))
  have hleft : T.oe = (T.nodes.filter fun v => Odd v.1.val ∧ Even (T.outdegree v)).card := by
    unfold oe
    apply congrArg Finset.card
    ext v
    simp only [Finset.mem_filter]
  rw [hleft, h]
  have hz : (if Odd (Address.root n).1.val ∧ Even (T.outdegree (Address.root n))
      then 1 else 0 : ℕ) = 0 := by simp
  rw [hz, Nat.add_zero]
  apply Finset.sum_congr rfl
  intro j _
  rw [T.rootForest_ee j, T.rootChild_subtreeEE_eq (T.rootChildAt j).property]

/-- The removed root contributes exactly its even-outdegree indicator. -/
theorem ee_eq_rootForest_oe_sum {n : ℕ} (T : Tree n) :
    T.ee = (∑ j : Fin T.rootChildren.card, (T.rootForest j).2.2.oe) +
      if Even (T.outdegree (Address.root n)) then 1 else 0 := by
  have h := T.filter_nodes_card_eq_rootForest
    (fun v => Even v.1.val ∧ Even (T.outdegree v))
  have hleft : T.ee = (T.nodes.filter fun v => Even v.1.val ∧ Even (T.outdegree v)).card := by
    unfold ee
    apply congrArg Finset.card
    ext v
    simp only [Finset.mem_filter]
  rw [hleft, h]
  have hz : (if Even (Address.root n).1.val ∧ Even (T.outdegree (Address.root n))
      then 1 else 0 : ℕ) = (if Even (T.outdegree (Address.root n)) then 1 else 0) := by
    have he0 : Even (0 : ℕ) := ⟨0, rfl⟩
    simp [he0]
  rw [hz]
  apply congrArg (fun z => z + if Even (T.outdegree (Address.root n)) then 1 else 0)
  apply Finset.sum_congr rfl
  intro j _
  rw [T.rootForest_oe j, T.rootChild_subtreeOE_eq (T.rootChildAt j).property]

theorem labelCount_eq_rootForest_sum {n : ℕ} (T : Tree n) (k : Fin 3) (hk : k ≠ 0) :
    T.labelCount k = ∑ j : Fin T.rootChildren.card,
      ((T.rootForest j).2.2.labelCount k + if (T.rootForest j).2.1 = k then 1 else 0) := by
  have h := T.filter_nodes_card_eq_rootForest (fun v => T.label v = k)
  have hleft : T.labelCount k = (T.nodes.filter fun v => T.label v = k).card := by
    unfold labelCount
    apply congrArg Finset.card
    ext v
    simp only [Finset.mem_filter]
  rw [hleft, h]
  have hz : (if T.label (Address.root n) = k then 1 else 0 : ℕ) = 0 := by
    simp [T.root_label, Ne.symm hk]
  rw [hz, Nat.add_zero]
  apply Finset.sum_congr rfl
  intro j _
  have hs := T.extractSubtree_labelCount_shift (T.rootChildAt j).val
    ((T.mem_rootChildren _).mp (T.rootChildAt j).property).1 k
  have he : ((T.subtreeNodes (T.rootChildAt j).val).filter fun v => T.label v = k).card =
      T.subtreeLabelCount (T.rootChildAt j).val k := by
    unfold subtreeLabelCount
    apply congrArg Finset.card
    ext v
    simp only [Finset.mem_filter]
  apply he.trans
  by_cases hflag : T.label (T.rootChildAt j).val = k
  · simpa [Ne.symm hk, rootForest, extractSubtreeMarked, hflag] using hs.symm
  · simpa [Ne.symm hk, rootForest, extractSubtreeMarked, hflag] using hs.symm

/-- Extracted component labels satisfy the compatibility needed for restoring the root flag. -/
theorem extractSubtree_root_flag_le_label {n : ℕ} (T : Tree n) (p : Address n)
    (hp : p ∈ T.nodes) (x : Address (T.subtreeNodes p).card)
    (hx : x ∈ (T.extractSubtree p hp).nodes) (hne : x ≠ Address.root (T.subtreeNodes p).card) :
    T.label p ≤ (T.extractSubtree p hp).label x := by
  obtain ⟨v, rfl⟩ := (T.mem_subtreeImageNodes p x).mp hx
  have hvne : v.val ≠ p := fun he => hne ((T.subtreeAddress_eq_root_iff p hp v).mpr he)
  rw [T.extractSubtree_label_nonroot p hp v hvne]
  have hv := (T.mem_subtreeNodes p v.val).mp v.property
  exact T.label_le_of_prefix hp hv.1 hv.2

theorem rootForest_flags_monotone {n : ℕ} (T : Tree n) :
    Monotone (fun j : Fin T.rootChildren.card => (T.rootForest j).2.1) := by
  intro i j hij
  change T.label (T.rootChildAt i).val ≤ T.label (T.rootChildAt j).val
  apply T.rootChild_label_mono (T.rootChildAt i).property (T.rootChildAt j).property
  change i.val ≤ j.val at hij
  simpa only [T.rootChildAt_index] using hij

/-- Every component is compatible with restoring its original root flag. -/
theorem rootForest_root_flag_le_label {n : ℕ} (T : Tree n) (j : Fin T.rootChildren.card)
    (x : Address (T.rootForest j).1) (hx : x ∈ (T.rootForest j).2.2.nodes)
    (hne : x ≠ Address.root (T.rootForest j).1) :
    (T.rootForest j).2.1 ≤ (T.rootForest j).2.2.label x :=
  T.extractSubtree_root_flag_le_label (T.rootChildAt j).val
    ((T.mem_rootChildren _).mp (T.rootChildAt j).property).1 x hx hne

end Tree

namespace WeakTree

theorem label_zero_iff_root {a b : ℕ} (T : WeakTree a b)
    {v : Address (a + b + 1)} (hv : v ∈ T.val.nodes) :
    T.val.label v = 0 ↔ v = Address.root (a + b + 1) := by
  constructor
  · exact T.val.eq_root_of_label_zero T.property.1 hv
  · intro h
    rw [h, T.val.root_label]

theorem rootChild_label_one_or_two {a b : ℕ} (T : WeakTree a b)
    {p : Address (a + b + 1)} (hp : p ∈ T.val.rootChildren) :
    T.val.label p = 1 ∨ T.val.label p = 2 := by
  have hpT := (T.val.mem_rootChildren p).mp hp
  have hp1 := (Address.isChild_root_iff p).mp hpT.2
  have hne : T.val.label p ≠ 0 := by
    intro hz
    have he := (T.label_zero_iff_root hpT.1).mp hz
    have hd := congrArg (fun v : Address (a + b + 1) => v.1.val) he
    simp only [Address.root_depth] at hd
    omega
  have hneval : (T.val.label p).val ≠ 0 := fun h => hne (Fin.ext h)
  have hlt := (T.val.label p).isLt
  by_cases h1 : (T.val.label p).val = 1
  · exact Or.inl (Fin.ext h1)
  · exact Or.inr (Fin.ext (by omega))

/-- Every label-1 root child precedes every label-2 root child. -/
theorem rootChild_one_before_two {a b : ℕ} (T : WeakTree a b)
    {p q : Address (a + b + 1)} (hp : p ∈ T.val.rootChildren) (hq : q ∈ T.val.rootChildren)
    (hp1 : T.val.label p = 1) (hq2 : T.val.label q = 2) :
    Address.childIndex p < Address.childIndex q := by
  by_contra hnot
  have hqp := T.val.rootChild_label_mono hq hp (Nat.le_of_not_gt hnot)
  rw [hq2, hp1] at hqp
  change (2 : ℕ) ≤ 1 at hqp
  omega

theorem rootChild_subtreeLabelCount_zero {a b : ℕ} (T : WeakTree a b)
    {p : Address (a + b + 1)} (hp : p ∈ T.val.rootChildren) : T.val.subtreeLabelCount p 0 = 0 := by
  unfold Tree.subtreeLabelCount
  apply Finset.card_eq_zero.mpr
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro v hv
  have hmem := Finset.mem_filter.mp hv
  have hvT := (T.val.mem_subtreeNodes p v).mp hmem.1
  have he := (T.label_zero_iff_root hvT.1).mp hmem.2
  have hp1 := (Address.isChild_root_iff p).mp ((T.val.mem_rootChildren p).mp hp).2
  have hdepth := hvT.2.1
  rw [he] at hdepth
  simp only [Address.root_depth] at hdepth
  omega

/-- Every extracted component from an actual WeakTree has exactly its reset zero root. -/
theorem extractSubtree_labelCount_zero_rootChild {a b : ℕ} (T : WeakTree a b)
    {p : Address (a + b + 1)} (hp : p ∈ T.val.rootChildren) :
    (T.val.extractSubtree p ((T.val.mem_rootChildren p).mp hp).1).labelCount 0 = 1 := by
  have hpT := ((T.val.mem_rootChildren p).mp hp).1
  have h := T.val.extractSubtree_labelCount_shift p hpT 0
  rw [T.rootChild_subtreeLabelCount_zero hp] at h
  have hne : T.val.label p ≠ 0 := by
    rcases T.rootChild_label_one_or_two hp with h1 | h2
    · simp [h1]
    · simp [h2]
  simpa [hne] using h

/-- Every actual component of the ordered forest carries an original root flag 1 or 2. -/
theorem rootForest_flag_one_or_two {a b : ℕ} (T : WeakTree a b)
    (j : Fin T.val.rootChildren.card) :
    (T.val.rootForest j).2.1 = 1 ∨ (T.val.rootForest j).2.1 = 2 := by
  rw [T.val.rootForest_flag j]
  exact T.rootChild_label_one_or_two (T.val.rootChildAt j).property

theorem rootForest_flags_monotone {a b : ℕ} (T : WeakTree a b) :
    Monotone (fun j : Fin T.val.rootChildren.card => (T.val.rootForest j).2.1) := by
  intro i j hij
  change T.val.label (T.val.rootChildAt i).val ≤ T.val.label (T.val.rootChildAt j).val
  apply T.val.rootChild_label_mono (T.val.rootChildAt i).property (T.val.rootChildAt j).property
  change i.val ≤ j.val at hij
  simpa only [T.val.rootChildAt_index] using hij

/-- Thus the flags form a block of 1s followed by a block of 2s. -/
theorem rootForest_flags_sorted {a b : ℕ} (T : WeakTree a b) :
    (List.ofFn fun j : Fin T.val.rootChildren.card => (T.val.rootForest j).2.1).Pairwise (· ≤ ·) := by
  apply List.pairwise_ofFn.mpr
  intro i j hij
  exact T.rootForest_flags_monotone hij.le

end WeakTree
end Schett
