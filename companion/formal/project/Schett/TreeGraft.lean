import Schett.TreeForest
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators

/-!
Grafting actual marked ordered trees. The compatibility fields are local
label inequalities and marker order, rather than any assumed counting
bijection or generating-function identity.
-/
namespace Schett

attribute [local instance] Classical.propDecidable

/-- An ordered tuple of actual marked trees compatible with restoring their root labels. -/
structure OrderedForest (k : ℕ) where
  component : Fin k → MarkedTree
  flags_mono : Monotone (fun i => (component i).2.1)
  root_compatible : ∀ (i : Fin k) (x : Address (component i).1),
    x ∈ (component i).2.2.nodes → x ≠ Address.root (component i).1 →
      (component i).2.1 ≤ (component i).2.2.label x

namespace Tree

noncomputable def rootDeletionForest {n : ℕ} (T : Tree n) : OrderedForest T.rootChildren.card where
  component := T.rootForest
  flags_mono := T.rootForest_flags_monotone
  root_compatible := T.rootForest_root_flag_le_label

end Tree

namespace OrderedForest

noncomputable def totalSize {k : ℕ} (F : OrderedForest k) : ℕ :=
  (∑ i : Fin k, (F.component i).1) + 1

theorem component_pos {k : ℕ} (F : OrderedForest k) (i : Fin k) : 0 < (F.component i).1 := by
  let T := (F.component i).2.2
  have h : 0 < T.nodes.card := Finset.card_pos.mpr ⟨_, T.root_mem⟩
  simpa only [T.card_nodes] using h

theorem component_lt_totalSize {k : ℕ} (F : OrderedForest k) (i : Fin k) :
    (F.component i).1 < F.totalSize := by
  have h : (F.component i).1 ≤ ∑ j : Fin k, (F.component j).1 :=
    Finset.single_le_sum (f := fun j : Fin k => (F.component j).1)
      (fun j _ => Nat.zero_le (F.component j).1) (Finset.mem_univ i)
  unfold totalSize
  omega

theorem arity_lt_totalSize {k : ℕ} (F : OrderedForest k) : k < F.totalSize := by
  have h : (∑ _i : Fin k, (1 : ℕ)) ≤ ∑ i : Fin k, (F.component i).1 :=
    Finset.sum_le_sum fun i _ => Nat.succ_le_of_lt (F.component_pos i)
  have hk : k ≤ ∑ i : Fin k, (F.component i).1 := by simpa using h
  unfold totalSize
  omega

/-- Add the component position as first coordinate in a common ambient address space. -/
noncomputable def graftAddress {k : ℕ} (F : OrderedForest k) (n : ℕ) (hn : F.totalSize = n)
    (i : Fin k) (x : Address (F.component i).1) : Address n :=
  ⟨⟨x.1.val + 1, by
      have hm : (F.component i).1 < n := hn ▸ F.component_lt_totalSize i
      have hx : x.1.val ≤ (F.component i).1 := Nat.le_of_lt_succ x.1.isLt
      omega⟩,
    fun j => if hj : j.val = 0 then
      ⟨i.val, by
        have hk : k < n := hn ▸ F.arity_lt_totalSize
        exact i.isLt.trans hk⟩
    else
      let t : Fin x.1.val := ⟨j.val - 1, by
        have hlt : j.val < x.1.val + 1 := j.isLt
        omega⟩
      ⟨(x.2 t).val, (x.2 t).isLt.trans (hn ▸ F.component_lt_totalSize i)⟩⟩

@[simp] theorem graftAddress_depth {k : ℕ} (F : OrderedForest k) (n : ℕ)
    (hn : F.totalSize = n) (i : Fin k) (x : Address (F.component i).1) :
    (F.graftAddress n hn i x).1.val = x.1.val + 1 := rfl

@[simp] theorem graftAddress_head {k : ℕ} (F : OrderedForest k) (n : ℕ)
    (hn : F.totalSize = n) (i : Fin k) (x : Address (F.component i).1) :
    ((F.graftAddress n hn i x).2 ⟨0, by simp only [graftAddress_depth]; omega⟩).val = i.val := by
  simp [graftAddress]

@[simp] theorem graftAddress_tail {k : ℕ} (F : OrderedForest k) (n : ℕ)
    (hn : F.totalSize = n) (i : Fin k) (x : Address (F.component i).1) (j : Fin x.1.val) :
    ((F.graftAddress n hn i x).2 ⟨j.val + 1, by
      simp only [graftAddress_depth]
      have hj := j.isLt
      omega⟩).val = (x.2 j).val := by
  simp [graftAddress]

/-- Grafted component identifiers are encoded in the first coordinate. -/
theorem graftAddress_index_eq_of_eq {k : ℕ} (F : OrderedForest k) (n : ℕ)
    (hn : F.totalSize = n) (i j : Fin k)
    (x : Address (F.component i).1) (y : Address (F.component j).1)
    (h : F.graftAddress n hn i x = F.graftAddress n hn j y) : i = j := by
  apply Fin.ext
  have he := Address.coordinates_eq_of_eq h
    ⟨0, by simp only [graftAddress_depth]; omega⟩
    ⟨0, by simp only [graftAddress_depth]; omega⟩ rfl
  simpa only [graftAddress_head] using he

theorem graftAddress_injective {k : ℕ} (F : OrderedForest k) (n : ℕ)
    (hn : F.totalSize = n) (i : Fin k) : Function.Injective (F.graftAddress n hn i) := by
  intro x y he
  have hd : x.1.val + 1 = y.1.val + 1 :=
    congrArg (fun z : Address n => z.1.val) he
  apply Address.ext_coordinates (by omega)
  intro j t hjt
  have hcoord := Address.coordinates_eq_of_eq he
    ⟨j.val + 1, by simp only [graftAddress_depth]; have hj := j.isLt; omega⟩
    ⟨t.val + 1, by simp only [graftAddress_depth]; have ht := t.isLt; omega⟩
    (by change j.val + 1 = t.val + 1; omega)
  simpa only [graftAddress_tail] using hcoord

/-- Actual component vertices, with their component identifier. -/
abbrev Node {k : ℕ} (F : OrderedForest k) := Σ i : Fin k, ↥(F.component i).2.2.nodes

noncomputable def nodeAddress {k : ℕ} (F : OrderedForest k) (n : ℕ) (hn : F.totalSize = n)
    (v : F.Node) : Address n := F.graftAddress n hn v.1 v.2.val

theorem nodeAddress_injective {k : ℕ} (F : OrderedForest k) (n : ℕ) (hn : F.totalSize = n) :
    Function.Injective (F.nodeAddress n hn) := by
  rintro ⟨i, x⟩ ⟨j, y⟩ he
  have hij : i = j := F.graftAddress_index_eq_of_eq n hn i j x.val y.val he
  cases hij
  have hxy : x = y := Subtype.ext (F.graftAddress_injective n hn i he)
  cases hxy
  rfl

theorem graftAddress_ne_root {k : ℕ} (F : OrderedForest k) (n : ℕ) (hn : F.totalSize = n)
    (i : Fin k) (x : Address (F.component i).1) :
    F.graftAddress n hn i x ≠ Address.root n := by
  intro he
  have hd := congrArg (fun v : Address n => v.1.val) he
  simp only [graftAddress_depth, Address.root_depth] at hd
  omega

theorem graftAddress_index_eq_of_child {k : ℕ} (F : OrderedForest k) (n : ℕ)
    (hn : F.totalSize = n) (i j : Fin k)
    (x : Address (F.component i).1) (y : Address (F.component j).1)
    (h : Address.IsChild (F.graftAddress n hn i x) (F.graftAddress n hn j y)) : i = j := by
  apply Fin.ext
  have he := congrArg Fin.val (h.2 ⟨0, by simp only [graftAddress_depth]; omega⟩)
  simpa only [graftAddress_head] using he.symm

/-- Within each component, grafting preserves and reflects the exact child relation. -/
theorem graftAddress_isChild_iff {k : ℕ} (F : OrderedForest k) (n : ℕ)
    (hn : F.totalSize = n) (i : Fin k) (x y : Address (F.component i).1) :
    Address.IsChild (F.graftAddress n hn i x) (F.graftAddress n hn i y) ↔ Address.IsChild x y := by
  constructor
  · intro h
    have hd : y.1.val + 1 = x.1.val + 1 + 1 := h.1
    refine ⟨by omega, ?_⟩
    intro j
    apply Fin.ext
    have he := congrArg Fin.val (h.2 ⟨j.val + 1, by
      change j.val + 1 < x.1.val + 1
      have hj := j.isLt
      omega⟩)
    have hy : j.val < y.1.val := by have hj := j.isLt; omega
    have hycoord := F.graftAddress_tail n hn i y ⟨j.val, hy⟩
    have hxcoord := F.graftAddress_tail n hn i x j
    exact hycoord.symm.trans (he.trans hxcoord)
  · intro h
    have hd : y.1.val = x.1.val + 1 := h.1
    refine ⟨by simp only [graftAddress_depth]; omega, ?_⟩
    intro j
    apply Fin.ext
    dsimp [graftAddress]
    by_cases hz : j.val = 0
    · simp only [dite_eq_left hz]
    · simp only [dite_eq_right hz]
      have hjold : j.val - 1 < x.1.val := by
        have hj : j.val < x.1.val + 1 := j.isLt
        omega
      exact congrArg Fin.val (h.2 ⟨j.val - 1, hjold⟩)

/-- The roots of the grafted components are exactly the children of the new root. -/
theorem isChild_root_graftAddress_iff {k : ℕ} (F : OrderedForest k) (n : ℕ)
    (hn : F.totalSize = n) (i : Fin k) (x : Address (F.component i).1) :
    Address.IsChild (Address.root n) (F.graftAddress n hn i x) ↔ x = Address.root (F.component i).1 := by
  rw [Address.isChild_root_iff]
  constructor
  · intro hd
    apply Address.eq_root_of_depth_zero
    have hd' : x.1.val + 1 = 1 := hd
    omega
  · intro he
    simp only [he, graftAddress_depth, Address.root_depth]

@[simp] theorem graftAddress_root_last {k : ℕ} (F : OrderedForest k) (n : ℕ)
    (hn : F.totalSize = n) (i : Fin k) :
    (Address.last (F.graftAddress n hn i (Address.root (F.component i).1))
      (by simp only [graftAddress_depth, Address.root_depth]; omega)).val = i.val := by
  simp [Address.last, graftAddress, Address.root]

theorem graftAddress_last_of_pos {k : ℕ} (F : OrderedForest k) (n : ℕ)
    (hn : F.totalSize = n) (i : Fin k) (x : Address (F.component i).1) (hx : 0 < x.1.val) :
    (Address.last (F.graftAddress n hn i x) (by simp only [graftAddress_depth]; omega)).val =
      (Address.last x hx).val := by
  have hne : x.1.val ≠ 0 := by omega
  simp [Address.last, graftAddress, hne]

noncomputable def restoredLabel {k : ℕ} (F : OrderedForest k) (i : Fin k)
    (x : Address (F.component i).1) : Fin 3 :=
  if x = Address.root (F.component i).1 then (F.component i).2.1 else (F.component i).2.2.label x

@[simp] theorem restoredLabel_root {k : ℕ} (F : OrderedForest k) (i : Fin k) :
    F.restoredLabel i (Address.root (F.component i).1) = (F.component i).2.1 := by
  simp [restoredLabel]

theorem restoredLabel_nonroot {k : ℕ} (F : OrderedForest k) (i : Fin k)
    (x : Address (F.component i).1) (hx : x ≠ Address.root (F.component i).1) :
    F.restoredLabel i x = (F.component i).2.2.label x := by
  simp only [restoredLabel, ite_eq_right hx]

theorem restoredLabel_weak_edges {k : ℕ} (F : OrderedForest k) (i : Fin k)
    (x y : Address (F.component i).1) (hx : x ∈ (F.component i).2.2.nodes)
    (hy : y ∈ (F.component i).2.2.nodes) (hxy : Address.IsChild x y) :
    F.restoredLabel i x ≤ F.restoredLabel i y := by
  have hyne : y ≠ Address.root (F.component i).1 := by
    intro he
    have hd := Address.child_depth_pos hxy
    rw [he, Address.root_depth] at hd
    omega
  rw [F.restoredLabel_nonroot i y hyne]
  by_cases hxroot : x = Address.root (F.component i).1
  · rw [hxroot, F.restoredLabel_root i]
    exact F.root_compatible i y hy hyne
  · rw [F.restoredLabel_nonroot i x hxroot]
    exact (F.component i).2.2.weak_edges x hx y hy hxy

/-- The occupied nonroot node set; the only extra node in the graft is the new root. -/
noncomputable def graftNodes {k : ℕ} (F : OrderedForest k) (n : ℕ) (hn : F.totalSize = n) :
    Finset (Address n) := insert (Address.root n) (Finset.univ.image (F.nodeAddress n hn))

@[simp] theorem mem_graftNodes {k : ℕ} (F : OrderedForest k) (n : ℕ) (hn : F.totalSize = n)
    (x : Address n) : x ∈ F.graftNodes n hn ↔
      x = Address.root n ∨ ∃ v : F.Node, F.nodeAddress n hn v = x := by
  simp [graftNodes]

theorem node_card {k : ℕ} (F : OrderedForest k) :
    Fintype.card F.Node = ∑ i : Fin k, (F.component i).1 := by
  rw [Fintype.card_sigma]
  apply Finset.sum_congr rfl
  intro i _
  rw [Fintype.card_coe, (F.component i).2.2.card_nodes]

theorem graftNodes_card {k : ℕ} (F : OrderedForest k) (n : ℕ) (hn : F.totalSize = n) :
    (F.graftNodes n hn).card = n := by
  have hr : Address.root n ∉ Finset.univ.image (F.nodeAddress n hn) := by
    intro h
    obtain ⟨v, _, hv⟩ := Finset.mem_image.mp h
    exact F.graftAddress_ne_root n hn v.1 v.2.val hv
  rw [graftNodes, Finset.card_insert_of_notMem hr,
    Finset.card_image_of_injective _ (F.nodeAddress_injective n hn), Finset.card_univ, F.node_card]
  exact hn

noncomputable def graftLabel {k : ℕ} (F : OrderedForest k) (n : ℕ) (hn : F.totalSize = n)
    (x : Address n) : Fin 3 :=
  if h : ∃ v : F.Node, F.nodeAddress n hn v = x then
    F.restoredLabel (Classical.choose h).1 (Classical.choose h).2.val else 0

theorem graftLabel_node {k : ℕ} (F : OrderedForest k) (n : ℕ) (hn : F.totalSize = n)
    (v : F.Node) : F.graftLabel n hn (F.nodeAddress n hn v) = F.restoredLabel v.1 v.2.val := by
  have h : ∃ w : F.Node, F.nodeAddress n hn w = F.nodeAddress n hn v := ⟨v, rfl⟩
  rw [graftLabel, dite_eq_left h]
  have he : Classical.choose h = v := F.nodeAddress_injective n hn (Classical.choose_spec h)
  rw [he]

@[simp] theorem graftLabel_root {k : ℕ} (F : OrderedForest k) (n : ℕ) (hn : F.totalSize = n) :
    F.graftLabel n hn (Address.root n) = 0 := by
  have hr : ¬ ∃ v : F.Node, F.nodeAddress n hn v = Address.root n := by
    rintro ⟨v, hv⟩
    exact F.graftAddress_ne_root n hn v.1 v.2.val hv
  simp only [graftLabel, dite_eq_right hr]

theorem graftLabel_inactive {k : ℕ} (F : OrderedForest k) (n : ℕ) (hn : F.totalSize = n)
    (x : Address n) (hx : x ∉ F.graftNodes n hn) : F.graftLabel n hn x = 0 := by
  have he : ¬ ∃ v : F.Node, F.nodeAddress n hn v = x := by
    intro h
    exact hx ((F.mem_graftNodes n hn x).mpr (Or.inr h))
  simp only [graftLabel, dite_eq_right he]

theorem graftAddress_mem {k : ℕ} (F : OrderedForest k) (n : ℕ) (hn : F.totalSize = n)
    (i : Fin k) (x : Address (F.component i).1) (hx : x ∈ (F.component i).2.2.nodes) :
    F.graftAddress n hn i x ∈ F.graftNodes n hn :=
  (F.mem_graftNodes n hn _).mpr (Or.inr ⟨⟨i, ⟨x, hx⟩⟩, rfl⟩)

theorem graftNodes_prefix_closed {k : ℕ} (F : OrderedForest k) (n : ℕ)
    (hn : F.totalSize = n) (c : Address n) (hc : c ∈ F.graftNodes n hn) (hd : 0 < c.1.val) :
    ∃ p ∈ F.graftNodes n hn, Address.IsChild p c := by
  rcases (F.mem_graftNodes n hn c).mp hc with he | ⟨⟨i, x, hx⟩, rfl⟩
  · simp only [he, Address.root_depth] at hd
    omega
  · by_cases hxroot : x = Address.root (F.component i).1
    · exact ⟨Address.root n, (F.mem_graftNodes n hn _).mpr (Or.inl rfl),
        (F.isChild_root_graftAddress_iff n hn i x).mpr hxroot⟩
    · have hxpos : 0 < x.1.val := by
        by_contra h
        exact hxroot (Address.eq_root_of_depth_zero x (by omega))
      obtain ⟨p, hp, hpx⟩ := (F.component i).2.2.prefix_closed x hx hxpos
      exact ⟨F.graftAddress n hn i p, F.graftAddress_mem n hn i p hp,
        (F.graftAddress_isChild_iff n hn i p x).mpr hpx⟩

theorem graftNodes_siblings_no_gaps {k : ℕ} (F : OrderedForest k) (n : ℕ)
    (hn : F.totalSize = n) (p : Address n) (hp : p ∈ F.graftNodes n hn)
    (c : Address n) (hc : c ∈ F.graftNodes n hn) (hpc : Address.IsChild p c)
    (j : Fin n) (hj : j < Address.last c (Address.child_depth_pos hpc)) :
    ∃ d ∈ F.graftNodes n hn, ∃ hd : Address.IsChild p d,
      Address.last d (Address.child_depth_pos hd) = j := by
  have hcne : c ≠ Address.root n := by
    intro he
    have hd := Address.child_depth_pos hpc
    rw [he, Address.root_depth] at hd
    omega
  obtain ⟨⟨i, x, hx⟩, hcx⟩ := ((F.mem_graftNodes n hn c).mp hc).resolve_left hcne
  subst c
  rcases (F.mem_graftNodes n hn p).mp hp with rfl | ⟨⟨t, y, hy⟩, rfl⟩
  · have hxroot := (F.isChild_root_graftAddress_iff n hn i x).mp hpc
    subst x
    have hji : j.val < i.val := by
      have hh := F.graftAddress_root_last n hn i
      exact lt_of_lt_of_eq hj hh
    let j0 : Fin k := ⟨j.val, hji.trans i.isLt⟩
    let r := Address.root (F.component j0).1
    have hd : Address.IsChild (Address.root n) (F.graftAddress n hn j0 r) :=
      (F.isChild_root_graftAddress_iff n hn j0 r).mpr rfl
    refine ⟨F.graftAddress n hn j0 r,
      F.graftAddress_mem n hn j0 r (F.component j0).2.2.root_mem, hd, ?_⟩
    apply Fin.ext
    exact F.graftAddress_root_last n hn j0
  · have hti : t = i := F.graftAddress_index_eq_of_child n hn t i y x hpc
    subst t
    have hyx := (F.graftAddress_isChild_iff n hn i y x).mp hpc
    have hxpos := Address.child_depth_pos hyx
    have hlast := F.graftAddress_last_of_pos n hn i x hxpos
    have hjx : j.val < (Address.last x hxpos).val := lt_of_lt_of_eq hj hlast
    let j0 : Fin (F.component i).1 := ⟨j.val, hjx.trans (Address.last x hxpos).isLt⟩
    obtain ⟨d, hd, hyd, hlastd⟩ := (F.component i).2.2.siblings_no_gaps y hy x hx hyx j0 hjx
    have hg : Address.IsChild (F.graftAddress n hn i y) (F.graftAddress n hn i d) :=
      (F.graftAddress_isChild_iff n hn i y d).mpr hyd
    refine ⟨F.graftAddress n hn i d, F.graftAddress_mem n hn i d hd, hg, ?_⟩
    apply Fin.ext
    calc
      (Address.last (F.graftAddress n hn i d) _).val = (Address.last d _).val :=
        F.graftAddress_last_of_pos n hn i d (Address.child_depth_pos hyd)
      _ = j.val := congrArg Fin.val hlastd

theorem graftLabel_weak_edges {k : ℕ} (F : OrderedForest k) (n : ℕ)
    (hn : F.totalSize = n) (p : Address n) (hp : p ∈ F.graftNodes n hn)
    (c : Address n) (hc : c ∈ F.graftNodes n hn) (hpc : Address.IsChild p c) :
    F.graftLabel n hn p ≤ F.graftLabel n hn c := by
  have hcne : c ≠ Address.root n := by
    intro he
    have hd := Address.child_depth_pos hpc
    rw [he, Address.root_depth] at hd
    omega
  obtain ⟨⟨i, x, hx⟩, rfl⟩ := ((F.mem_graftNodes n hn c).mp hc).resolve_left hcne
  rcases (F.mem_graftNodes n hn p).mp hp with rfl | ⟨⟨t, y, hy⟩, rfl⟩
  · rw [F.graftLabel_root n hn]
    exact Fin.zero_le _
  · have hti : t = i := F.graftAddress_index_eq_of_child n hn t i y x hpc
    subst t
    have hyx := (F.graftAddress_isChild_iff n hn i y x).mp hpc
    rw [F.graftLabel_node n hn ⟨i, ⟨y, hy⟩⟩, F.graftLabel_node n hn ⟨i, ⟨x, hx⟩⟩]
    exact F.restoredLabel_weak_edges i y x hy hx hyx

theorem graftLabel_weak_siblings {k : ℕ} (F : OrderedForest k) (n : ℕ)
    (hn : F.totalSize = n) (p : Address n) (hp : p ∈ F.graftNodes n hn)
    (c : Address n) (hc : c ∈ F.graftNodes n hn)
    (d : Address n) (hd : d ∈ F.graftNodes n hn) (hs : Address.SiblingLE p c d) :
    F.graftLabel n hn c ≤ F.graftLabel n hn d := by
  have hcne : c ≠ Address.root n := by
    intro he
    have hh := Address.child_depth_pos hs.1
    rw [he, Address.root_depth] at hh
    omega
  have hdne : d ≠ Address.root n := by
    intro he
    have hh := Address.child_depth_pos hs.2.1
    rw [he, Address.root_depth] at hh
    omega
  obtain ⟨⟨i, x, hx⟩, rfl⟩ := ((F.mem_graftNodes n hn c).mp hc).resolve_left hcne
  obtain ⟨⟨j, z, hz⟩, rfl⟩ := ((F.mem_graftNodes n hn d).mp hd).resolve_left hdne
  rw [F.graftLabel_node n hn ⟨i, ⟨x, hx⟩⟩, F.graftLabel_node n hn ⟨j, ⟨z, hz⟩⟩]
  rcases (F.mem_graftNodes n hn p).mp hp with rfl | ⟨⟨t, y, hy⟩, rfl⟩
  · have hxroot := (F.isChild_root_graftAddress_iff n hn i x).mp hs.1
    have hzroot := (F.isChild_root_graftAddress_iff n hn j z).mp hs.2.1
    subst x
    subst z
    rw [F.restoredLabel_root i, F.restoredLabel_root j]
    apply F.flags_mono
    change i.val ≤ j.val
    have hle := hs.2.2 (Address.child_depth_pos hs.1) (Address.child_depth_pos hs.2.1)
    change (Address.last (F.graftAddress n hn i (Address.root _)) _).val ≤
      (Address.last (F.graftAddress n hn j (Address.root _)) _).val at hle
    simpa only [F.graftAddress_root_last n hn] using hle
  · have hti := F.graftAddress_index_eq_of_child n hn t i y x hs.1
    have htj := F.graftAddress_index_eq_of_child n hn t j y z hs.2.1
    subst t
    subst j
    have hyx := (F.graftAddress_isChild_iff n hn i y x).mp hs.1
    have hyz := (F.graftAddress_isChild_iff n hn i y z).mp hs.2.1
    have hxpos := Address.child_depth_pos hyx
    have hzpos := Address.child_depth_pos hyz
    have hxnr : x ≠ Address.root (F.component i).1 := by
      intro he
      rw [he, Address.root_depth] at hxpos
      omega
    have hznr : z ≠ Address.root (F.component i).1 := by
      intro he
      rw [he, Address.root_depth] at hzpos
      omega
    rw [F.restoredLabel_nonroot i x hxnr, F.restoredLabel_nonroot i z hznr]
    apply (F.component i).2.2.weak_siblings y hy x hx z hz
    refine ⟨hyx, hyz, ?_⟩
    intro hxp hzp
    have hle := hs.2.2 (Address.child_depth_pos hs.1) (Address.child_depth_pos hs.2.1)
    have hxl := F.graftAddress_last_of_pos n hn i x hxpos
    have hzl := F.graftAddress_last_of_pos n hn i z hzpos
    change (Address.last x hxp).val ≤ (Address.last z hzp).val
    change (Address.last (F.graftAddress n hn i x) _).val ≤
      (Address.last (F.graftAddress n hn i z) _).val at hle
    omega

/-- Graft the tuple beneath a fresh zero-labelled root. All plane-tree axioms are proved. -/
noncomputable def graft {k : ℕ} (F : OrderedForest k) (n : ℕ) (hn : F.totalSize = n) : Tree n where
  nodes := F.graftNodes n hn
  label := F.graftLabel n hn
  root_mem := (F.mem_graftNodes n hn _).mpr (Or.inl rfl)
  root_label := F.graftLabel_root n hn
  inactive_zero := F.graftLabel_inactive n hn
  card_nodes := F.graftNodes_card n hn
  prefix_closed := F.graftNodes_prefix_closed n hn
  siblings_no_gaps := F.graftNodes_siblings_no_gaps n hn
  weak_edges := F.graftLabel_weak_edges n hn
  weak_siblings := F.graftLabel_weak_siblings n hn

end OrderedForest
namespace Tree

set_option backward.isDefEq.respectTransparency false

@[simp] theorem rootDeletionForest_totalSize {n : ℕ} (T : Tree n) :
    T.rootDeletionForest.totalSize = n := T.rootForest_total_size

theorem rootChildAt_head {n : ℕ} (T : Tree n) (i : Fin T.rootChildren.card)
    (j : Fin (T.rootChildAt i).val.1.val) (hj : j.val = 0) :
    ((T.rootChildAt i).val.2 j).val = i.val := by
  have hp := (T.mem_rootChildren _).mp (T.rootChildAt i).property
  have hd : (T.rootChildAt i).val.1.val = 1 := (Address.isChild_root_iff _).mp hp.2
  have hidx := T.rootChildAt_index i
  rw [Address.childIndex_eq_last _ (by omega)] at hidx
  unfold Address.last at hidx
  have hjEq : (⟨(T.rootChildAt i).val.1.val - 1, by omega⟩ :
      Fin (T.rootChildAt i).val.1.val) = j := Fin.ext (by dsimp; omega)
  rw [hjEq] at hidx
  exact hidx

/-- Stripping a root-child prefix and then grafting at its true ordered position restores the address. -/
theorem graftAddress_subtreeAddress {n : ℕ} (T : Tree n) (i : Fin T.rootChildren.card)
    (v : ↥(T.subtreeNodes (T.rootChildAt i).val)) :
    T.rootDeletionForest.graftAddress n T.rootDeletionForest_totalSize i
      (T.subtreeAddress (T.rootChildAt i).val v) = v.val := by
  let p := (T.rootChildAt i).val
  have hp := (T.mem_rootChildren p).mp (T.rootChildAt i).property
  have hpd : p.1.val = 1 := (Address.isChild_root_iff p).mp hp.2
  have hpv := ((T.mem_subtreeNodes p v.val).mp v.property).2
  have hdepth := Address.depth_eq_prefix_add_relative hpv
  have hdstrip := T.subtreeAddress_depth p v
  apply Address.ext_coordinates (by
    rw [OrderedForest.graftAddress_depth]
    change Address.relativeDepth p v.val + 1 = v.val.1.val
    omega)
  intro s t hst
  by_cases hs0 : s.val = 0
  · have ht0 : t.val = 0 := by omega
    have hsEq : s = ⟨0, by
        rw [OrderedForest.graftAddress_depth]
        omega⟩ := Fin.ext hs0
    rw [hsEq, OrderedForest.graftAddress_head]
    have htpre : t.val < p.1.val := by omega
    have hcoord := congrArg Fin.val (hpv.2 ⟨t.val, htpre⟩)
    have hhead := T.rootChildAt_head i ⟨t.val, htpre⟩ ht0
    exact (hcoord.trans hhead).symm
  · have hsl : s.val - 1 < (T.subtreeAddress p v).1.val := by
      have hss : s.val < (T.subtreeAddress p v).1.val + 1 := s.isLt
      omega
    let r : Fin (T.subtreeAddress p v).1.val := ⟨s.val - 1, hsl⟩
    have hsEq : s = ⟨r.val + 1, by
        exact Nat.add_lt_add_right r.isLt 1⟩ := Fin.ext (by dsimp [r]; omega)
    rw [hsEq, OrderedForest.graftAddress_tail]
    have htp : p.1.val ≤ t.val := by omega
    have hcoord := T.subtreeAddress_coordinate p v t htp
    have hrEq : r = ⟨t.val - p.1.val, by
        change t.val - p.1.val < Address.relativeDepth p v.val
        have htt := t.isLt
        omega⟩ := Fin.ext (by dsimp [r]; omega)
    rw [hrEq]
    exact hcoord

theorem rootDeletion_nodeAddress_mem {n : ℕ} (T : Tree n)
    (v : T.rootDeletionForest.Node) :
    T.rootDeletionForest.nodeAddress n T.rootDeletionForest_totalSize v ∈ T.nodes := by
  rcases v with ⟨i, x, hx⟩
  change x ∈ T.subtreeImageNodes (T.rootChildAt i).val at hx
  obtain ⟨v, rfl⟩ := (T.mem_subtreeImageNodes _ x).mp hx
  change T.rootDeletionForest.graftAddress n T.rootDeletionForest_totalSize i
    (T.subtreeAddress _ v) ∈ T.nodes
  rw [T.graftAddress_subtreeAddress i v]
  exact ((T.mem_subtreeNodes _ _).mp v.property).1

theorem exists_rootDeletion_node {n : ℕ} (T : Tree n) (x : Address n)
    (hx : x ∈ T.nodes) (hne : x ≠ Address.root n) :
    ∃ v : T.rootDeletionForest.Node,
      T.rootDeletionForest.nodeAddress n T.rootDeletionForest_totalSize v = x := by
  obtain ⟨p, ⟨hp, hpx⟩, _⟩ := T.existsUnique_rootChild_prefix hx hne
  obtain ⟨i, hi⟩ := T.rootChildAt_surjective ⟨p, hp⟩
  have hip : (T.rootChildAt i).val = p := congrArg Subtype.val hi
  have hxblock : x ∈ T.subtreeNodes (T.rootChildAt i).val :=
    (T.mem_subtreeNodes _ x).mpr ⟨hx, hip.symm ▸ hpx⟩
  let v : ↥(T.subtreeNodes (T.rootChildAt i).val) := ⟨x, hxblock⟩
  have hmem : T.subtreeAddress _ v ∈ (T.rootDeletionForest.component i).2.2.nodes :=
    (T.mem_subtreeImageNodes _ _).mpr ⟨v, rfl⟩
  exact ⟨⟨i, ⟨T.subtreeAddress _ v, hmem⟩⟩, T.graftAddress_subtreeAddress i v⟩

theorem rootDeletion_graftNodes {n : ℕ} (T : Tree n) :
    T.rootDeletionForest.graftNodes n T.rootDeletionForest_totalSize = T.nodes := by
  ext x
  rw [OrderedForest.mem_graftNodes]
  constructor
  · rintro (rfl | ⟨v, rfl⟩)
    · exact T.root_mem
    · exact T.rootDeletion_nodeAddress_mem v
  · intro hx
    by_cases he : x = Address.root n
    · exact Or.inl he
    · exact Or.inr (T.exists_rootDeletion_node x hx he)

theorem rootDeletion_restoredLabel {n : ℕ} (T : Tree n) (i : Fin T.rootChildren.card)
    (v : ↥(T.subtreeNodes (T.rootChildAt i).val)) :
    T.rootDeletionForest.restoredLabel i (T.subtreeAddress _ v) = T.label v.val := by
  have hp := ((T.mem_rootChildren _).mp (T.rootChildAt i).property).1
  change (if T.subtreeAddress _ v = Address.root (T.subtreeNodes (T.rootChildAt i).val).card
    then T.label (T.rootChildAt i).val
    else (T.extractSubtree _ hp).label (T.subtreeAddress _ v)) = T.label v.val
  by_cases he : v.val = (T.rootChildAt i).val
  · have hroot := (T.subtreeAddress_eq_root_iff _ hp v).mpr he
    rw [ite_eq_left hroot, he]
  · have hnr : T.subtreeAddress _ v ≠ Address.root _ :=
      fun h => he ((T.subtreeAddress_eq_root_iff _ hp v).mp h)
    rw [ite_eq_right hnr]
    exact T.extractSubtree_label_nonroot _ hp v he

/-- One inverse is equality of the actual finite labelled plane tree, not merely an isomorphism. -/
theorem graft_rootDeletionForest {n : ℕ} (T : Tree n) :
    T.rootDeletionForest.graft n T.rootDeletionForest_totalSize = T := by
  apply Tree.ext T.rootDeletion_graftNodes
  intro x hx
  change x ∈ T.rootDeletionForest.graftNodes n T.rootDeletionForest_totalSize at hx
  change T.rootDeletionForest.graftLabel n T.rootDeletionForest_totalSize x = T.label x
  rcases (OrderedForest.mem_graftNodes _ _ _ x).mp hx with rfl | ⟨⟨i, x, hxnode⟩, rfl⟩
  · rw [OrderedForest.graftLabel_root, T.root_label]
  · change x ∈ T.subtreeImageNodes (T.rootChildAt i).val at hxnode
    obtain ⟨v, rfl⟩ := (T.mem_subtreeImageNodes _ x).mp hxnode
    rw [T.rootDeletionForest.graftLabel_node n T.rootDeletionForest_totalSize
      ⟨i, ⟨T.subtreeAddress _ v, (T.mem_subtreeImageNodes _ _).mpr ⟨v, rfl⟩⟩⟩]
    rw [T.rootDeletion_restoredLabel i v]
    change T.label v.val = T.label (T.rootDeletionForest.graftAddress n
      T.rootDeletionForest_totalSize i (T.subtreeAddress _ v))
    rw [T.graftAddress_subtreeAddress i v]

end Tree

end Schett
