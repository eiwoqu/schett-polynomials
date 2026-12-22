import Schett.TreeParity

/-!
Root deletion at the level of canonical node sets. This module does not
identify the original tree enumerator with any analytic generating function.
-/
namespace Schett

attribute [local instance] Classical.propDecidable

namespace Address

/-- A canonical address prefix, including the empty root prefix. -/
def IsPrefix {n : ℕ} (p v : Address n) : Prop :=
  ∃ h : p.1.val ≤ v.1.val,
    ∀ i : Fin p.1.val, v.2 ⟨i.val, by omega⟩ = p.2 i

@[refl] theorem IsPrefix.refl {n : ℕ} (v : Address n) : IsPrefix v v :=
  ⟨le_rfl, fun _ => rfl⟩

theorem IsPrefix.trans {n : ℕ} {p q v : Address n}
    (hpq : IsPrefix p q) (hqv : IsPrefix q v) : IsPrefix p v := by
  refine ⟨hpq.1.trans hqv.1, ?_⟩
  intro i
  exact (hqv.2 ⟨i.val, by have hi := i.isLt; have h := hpq.1; omega⟩).trans (hpq.2 i)

theorem isPrefix_of_child {n : ℕ} {p c : Address n} (h : IsChild p c) :
    IsPrefix p c := ⟨by have hh := h.1; omega, h.2⟩

/-- Comparable prefixes of one common address are prefixes of one another. -/
theorem IsPrefix.of_common_extension {n : ℕ} {p q v : Address n}
    (hpv : IsPrefix p v) (hqv : IsPrefix q v) (hpq : p.1.val ≤ q.1.val) :
    IsPrefix p q := by
  refine ⟨hpq, ?_⟩
  intro i
  exact (hqv.2 ⟨i.val, by have hi := i.isLt; omega⟩).symm.trans (hpv.2 i)

theorem IsPrefix.eq_of_depth_eq {n : ℕ} {p q : Address n}
    (h : IsPrefix p q) (he : p.1.val = q.1.val) : p = q := by
  rcases p with ⟨kp, fp⟩
  rcases q with ⟨kq, fq⟩
  have hk : kq = kp := Fin.ext he.symm
  cases hk
  have hf : fp = fq := by
    funext i
    exact (h.2 i).symm
  cases hf
  rfl

/-- The length-k prefix of an address. -/
def take {n : ℕ} (v : Address n) (k : ℕ) (hk : k ≤ v.1.val) : Address n :=
  ⟨⟨k, by have hn := v.1.isLt; omega⟩, fun i => v.2 ⟨i.val, by have hi : i.val < k := i.isLt; omega⟩⟩

@[simp] theorem take_depth {n : ℕ} (v : Address n) (k : ℕ) (hk : k ≤ v.1.val) :
    (take v k hk).1.val = k := rfl

theorem take_isPrefix {n : ℕ} (v : Address n) (k : ℕ) (hk : k ≤ v.1.val) :
    IsPrefix (take v k hk) v := ⟨hk, fun _ => rfl⟩

@[simp] theorem take_self {n : ℕ} (v : Address n) : take v v.1.val le_rfl = v :=
  (take_isPrefix v _ _).eq_of_depth_eq rfl

theorem root_isPrefix {n : ℕ} (v : Address n) : IsPrefix (root n) v :=
  ⟨Nat.zero_le _, fun i => Fin.elim0 i⟩

theorem isChild_root_iff {n : ℕ} (v : Address n) :
    IsChild (root n) v ↔ v.1.val = 1 := by
  constructor
  · intro h
    simpa using h.1
  · intro h
    exact ⟨by simpa using h, fun i => Fin.elim0 i⟩

/-- A root child has exactly one coordinate. -/
theorem rootChild_prefix_unique {n : ℕ} {p q v : Address n}
    (hp : IsChild (root n) p) (hq : IsChild (root n) q)
    (hpv : IsPrefix p v) (hqv : IsPrefix q v) : p = q := by
  have hp1 := (isChild_root_iff p).mp hp
  have hq1 := (isChild_root_iff q).mp hq
  exact (hpv.of_common_extension hqv (by omega)).eq_of_depth_eq (by omega)

theorem take_succ_isChild {n : ℕ} (v : Address n) (k : ℕ)
    (hk : k + 1 ≤ v.1.val) :
    IsChild (take v k (by omega)) (take v (k + 1) hk) :=
  ⟨rfl, fun _ => rfl⟩

theorem last_take_succ {n : ℕ} (v : Address n) (k : ℕ)
    (hk : k + 1 ≤ v.1.val) :
    last (take v (k + 1) hk) (by simp only [take_depth]; omega) =
      v.2 ⟨k, by omega⟩ := by
  dsimp [last, take]

/-- A total final-position function for comparing child positions. -/
noncomputable def childIndex {n : ℕ} (v : Address n) : ℕ :=
  if h : 0 < v.1.val then (last v h).val else 0

theorem childIndex_eq_last {n : ℕ} (v : Address n) (h : 0 < v.1.val) :
    childIndex v = (last v h).val := by simp [childIndex, h]

/-- Local depth after deleting a fixed prefix. -/
def relativeDepth {n : ℕ} (p v : Address n) : ℕ := v.1.val - p.1.val

theorem depth_eq_prefix_add_relative {n : ℕ} {p v : Address n} (h : IsPrefix p v) :
    v.1.val = p.1.val + relativeDepth p v := by
  dsimp [relativeDepth]
  have hh := h.1
  omega

theorem even_relative_iff_odd {n : ℕ} {p v : Address n}
    (hp : IsChild (root n) p) (hpv : IsPrefix p v) :
    Even (relativeDepth p v) ↔ Odd v.1.val := by
  have h1 := (isChild_root_iff p).mp hp
  have hd : v.1.val = relativeDepth p v + 1 := by
    have hh := depth_eq_prefix_add_relative hpv
    omega
  rw [hd]
  simp only [Nat.odd_add_one, Nat.not_odd_iff_even]

theorem odd_relative_iff_even {n : ℕ} {p v : Address n}
    (hp : IsChild (root n) p) (hpv : IsPrefix p v) :
    Odd (relativeDepth p v) ↔ Even v.1.val := by
  have h1 := (isChild_root_iff p).mp hp
  have hd : v.1.val = relativeDepth p v + 1 := by
    have hh := depth_eq_prefix_add_relative hpv
    omega
  rw [hd]
  simp only [Nat.even_add_one, Nat.not_even_iff_odd]

end Address

namespace Tree

/-- Every prefix of an occupied address is occupied. -/
theorem prefix_mem {n : ℕ} (T : Tree n) {p v : Address n}
    (hv : v ∈ T.nodes) (hpv : Address.IsPrefix p v) : p ∈ T.nodes := by
  have hgeneral : ∀ d, ∀ v : Address n, v ∈ T.nodes → v.1.val = d →
      ∀ p : Address n, Address.IsPrefix p v → p ∈ T.nodes := by
    intro d
    induction d using Nat.strong_induction_on with
    | h d ih =>
      intro v hv hd p hpv
      by_cases he : p.1.val = v.1.val
      · simpa [hpv.eq_of_depth_eq he] using hv
      · have hvpos : 0 < v.1.val := by have hle := hpv.1; omega
        obtain ⟨q, hq, hqv⟩ := T.prefix_closed v hv hvpos
        have hqd : q.1.val < d := by have h := hqv.1; omega
        have hpq : p.1.val ≤ q.1.val := by
          have h1 := hpv.1
          have h2 := hqv.1
          omega
        exact ih q.1.val hqd q hq rfl p
          (hpv.of_common_extension (Address.isPrefix_of_child hqv) hpq)
  exact hgeneral v.1.val v hv rfl p hpv

/-- Occupied descendants, including the specified subtree root. -/
noncomputable def subtreeNodes {n : ℕ} (T : Tree n) (p : Address n) : Finset (Address n) :=
  T.nodes.filter (Address.IsPrefix p)

/-- Immediate children of the original root, in their canonical positions. -/
noncomputable def rootChildren {n : ℕ} (T : Tree n) : Finset (Address n) :=
  T.nodes.filter (Address.IsChild (Address.root n))

@[simp] theorem mem_subtreeNodes {n : ℕ} (T : Tree n) (p v : Address n) :
    v ∈ T.subtreeNodes p ↔ v ∈ T.nodes ∧ Address.IsPrefix p v :=
  Finset.mem_filter

@[simp] theorem mem_rootChildren {n : ℕ} (T : Tree n) (p : Address n) :
    p ∈ T.rootChildren ↔ p ∈ T.nodes ∧ Address.IsChild (Address.root n) p :=
  Finset.mem_filter

theorem subtreeNodes_subset {n : ℕ} (T : Tree n) (p : Address n) :
    T.subtreeNodes p ⊆ T.nodes := Finset.filter_subset _ _

theorem subtree_root_mem {n : ℕ} (T : Tree n) {p : Address n} (hp : p ∈ T.nodes) :
    p ∈ T.subtreeNodes p := Finset.mem_filter.mpr ⟨hp, Address.IsPrefix.refl p⟩

theorem subtree_child_closed {n : ℕ} (T : Tree n) {p v c : Address n}
    (hv : v ∈ T.subtreeNodes p) (hc : c ∈ T.nodes) (hvc : Address.IsChild v c) :
    c ∈ T.subtreeNodes p := by
  exact Finset.mem_filter.mpr
    ⟨hc, (Finset.mem_filter.mp hv).2.trans (Address.isPrefix_of_child hvc)⟩

/-- Every nonroot vertex of a descendant block has a parent in that block. -/
theorem subtree_parent_exists {n : ℕ} (T : Tree n) {p v : Address n}
    (hv : v ∈ T.subtreeNodes p) (hne : v ≠ p) :
    ∃ q ∈ T.subtreeNodes p, Address.IsChild q v := by
  have hvT := (T.mem_subtreeNodes p v).mp hv
  have hlt : p.1.val < v.1.val := by
    have hle := hvT.2.1
    by_contra hnot
    have he : p.1.val = v.1.val := by omega
    exact hne (hvT.2.eq_of_depth_eq he).symm
  obtain ⟨q, hq, hqv⟩ := T.prefix_closed v hvT.1 (by omega)
  have hpq : p.1.val ≤ q.1.val := by have hh := hqv.1; omega
  exact ⟨q, Finset.mem_filter.mpr
    ⟨hq, hvT.2.of_common_extension (Address.isPrefix_of_child hqv) hpq⟩, hqv⟩

/-- Root deletion gives each nonroot vertex exactly one root-child block. -/
theorem existsUnique_rootChild_prefix {n : ℕ} (T : Tree n) {v : Address n}
    (hv : v ∈ T.nodes) (hne : v ≠ Address.root n) :
    ∃! c, c ∈ T.rootChildren ∧ Address.IsPrefix c v := by
  have hpos : 0 < v.1.val := by
    by_contra hh
    exact hne (Address.eq_root_of_depth_zero v (by omega))
  let c := Address.take v 1 (by omega)
  have hcv : Address.IsPrefix c v := Address.take_isPrefix v 1 _
  have hcT : c ∈ T.nodes := T.prefix_mem hv hcv
  have hrc : Address.IsChild (Address.root n) c :=
    (Address.isChild_root_iff c).mpr rfl
  refine ⟨c, ⟨Finset.mem_filter.mpr ⟨hcT, hrc⟩, hcv⟩, ?_⟩
  intro q hq
  exact Address.rootChild_prefix_unique (Finset.mem_filter.mp hq.1).2 hrc hq.2 hcv

theorem rootChild_blocks_disjoint {n : ℕ} (T : Tree n) {p q : Address n}
    (hp : p ∈ T.rootChildren) (hq : q ∈ T.rootChildren) (hne : p ≠ q) :
    Disjoint (T.subtreeNodes p) (T.subtreeNodes q) := by
  apply Finset.disjoint_left.mpr
  intro v hvp hvq
  exact hne (Address.rootChild_prefix_unique
    (Finset.mem_filter.mp hp).2 (Finset.mem_filter.mp hq).2
    (Finset.mem_filter.mp hvp).2 (Finset.mem_filter.mp hvq).2)

/-- The pairwise-disjoint child blocks partition precisely the nonroot nodes. -/
theorem rootChild_blocks_union {n : ℕ} (T : Tree n) :
    T.rootChildren.biUnion T.subtreeNodes = T.nodes.erase (Address.root n) := by
  ext v
  simp only [Finset.mem_biUnion, Finset.mem_erase]
  constructor
  · rintro ⟨c, hc, hv⟩
    have hcv := (Finset.mem_filter.mp hv).2
    have hc1 := (Address.isChild_root_iff c).mp (Finset.mem_filter.mp hc).2
    refine ⟨?_, (Finset.mem_filter.mp hv).1⟩
    intro he
    have hd : c.1.val ≤ v.1.val := hcv.1
    rw [he] at hd
    simp [hc1] at hd
  · rintro ⟨hne, hv⟩
    obtain ⟨c, hc, _⟩ := T.existsUnique_rootChild_prefix hv hne
    exact ⟨c, hc.1, Finset.mem_filter.mpr ⟨hv, hc.2⟩⟩

/-- Cardinalities add exactly across the root-child partition. -/
theorem sum_rootChild_block_card {n : ℕ} (T : Tree n) :
    (∑ c ∈ T.rootChildren, (T.subtreeNodes c).card) = n - 1 := by
  have hd : (T.rootChildren : Set (Address n)).PairwiseDisjoint T.subtreeNodes := by
    intro p hp q hq hne
    exact T.rootChild_blocks_disjoint hp hq hne
  rw [← Finset.card_biUnion hd, T.rootChild_blocks_union,
    Finset.card_erase_of_mem T.root_mem, T.card_nodes]

/-- The complete local prefix chain injects into a subtree block. -/
theorem relativeDepth_lt_subtree_card {n : ℕ} (T : Tree n) {p v : Address n}
    (hv : v ∈ T.subtreeNodes p) :
    Address.relativeDepth p v < (T.subtreeNodes p).card := by
  have hpv := (T.mem_subtreeNodes p v).mp hv
  let f : Fin (Address.relativeDepth p v + 1) → ↥(T.subtreeNodes p) := fun i =>
    ⟨Address.take v (p.1.val + i.val) (by
      have hi := i.isLt
      have hp := hpv.2.1
      dsimp [Address.relativeDepth] at hi
      omega), by
      have htake := Address.take_isPrefix v (p.1.val + i.val) (by
        have hi := i.isLt
        have hp := hpv.2.1
        dsimp [Address.relativeDepth] at hi
        omega)
      exact (T.mem_subtreeNodes p _).mpr
        ⟨T.prefix_mem hpv.1 htake, hpv.2.of_common_extension htake (by
          simp only [Address.take_depth]
          omega)⟩⟩
  have hf : Function.Injective f := by
    intro i j hij
    have hdepth : p.1.val + i.val = p.1.val + j.val :=
      congrArg (fun w : ↥(T.subtreeNodes p) => w.val.1.val) hij
    apply Fin.ext
    omega
  have hcard := Fintype.card_le_of_injective f hf
  simp only [Fintype.card_fin, Fintype.card_coe] at hcard
  omega

/-- Outdegree measured wholly inside an occupied descendant block. -/
noncomputable def subtreeOutdegree {n : ℕ} (T : Tree n) (p v : Address n) : ℕ :=
  ((T.subtreeNodes p).filter (Address.IsChild v)).card

/-- Deleting the ancestors and other blocks does not change a vertex's outdegree. -/
theorem subtreeOutdegree_eq {n : ℕ} (T : Tree n) {p v : Address n}
    (hv : v ∈ T.subtreeNodes p) : T.subtreeOutdegree p v = T.outdegree v := by
  unfold subtreeOutdegree outdegree
  congr 1
  ext c
  simp only [Finset.mem_filter, mem_subtreeNodes]
  constructor
  · exact fun h => ⟨h.1.1, h.2⟩
  · exact fun h => ⟨(T.mem_subtreeNodes p c).mp (T.subtree_child_closed hv h.1 h.2), h.2⟩

/-- Sibling positions remain gap-free within every descendant block. -/
theorem subtree_siblings_no_gaps {n : ℕ} (T : Tree n) {p v c : Address n}
    (hv : v ∈ T.subtreeNodes p) (hc : c ∈ T.subtreeNodes p)
    (hvc : Address.IsChild v c) (j : Fin n)
    (hj : j < Address.last c (Address.child_depth_pos hvc)) :
    ∃ d ∈ T.subtreeNodes p, ∃ hd : Address.IsChild v d,
      Address.last d (Address.child_depth_pos hd) = j := by
  obtain ⟨d, hdT, hvd, hjd⟩ := T.siblings_no_gaps v
    ((T.mem_subtreeNodes p v).mp hv).1 c ((T.mem_subtreeNodes p c).mp hc).1 hvc j hj
  exact ⟨d, T.subtree_child_closed hv hdT hvd, hvd, hjd⟩

/-- Every child position up to an occupied one is occupied in the same block. -/
theorem subtree_child_at_le {n : ℕ} (T : Tree n) {p v c : Address n}
    (hv : v ∈ T.subtreeNodes p) (hc : c ∈ T.subtreeNodes p)
    (hvc : Address.IsChild v c) (j : Fin n)
    (hj : j ≤ Address.last c (Address.child_depth_pos hvc)) :
    ∃ d ∈ T.subtreeNodes p, ∃ hd : Address.IsChild v d,
      Address.last d (Address.child_depth_pos hd) = j := by
  rcases lt_or_eq_of_le hj with hlt | heq
  · exact T.subtree_siblings_no_gaps hv hc hvc j hlt
  · exact ⟨c, hc, hvc, heq.symm⟩

/-- Child positions inside a block are bounded by the block's own cardinality. -/
theorem subtree_child_position_lt_card {n : ℕ} (T : Tree n) {p v c : Address n}
    (hv : v ∈ T.subtreeNodes p) (hc : c ∈ T.subtreeNodes p)
    (hvc : Address.IsChild v c) :
    (Address.last c (Address.child_depth_pos hvc)).val < (T.subtreeNodes p).card := by
  let k := (Address.last c (Address.child_depth_pos hvc)).val
  have hex : ∀ i : Fin (k + 1), ∃ d ∈ T.subtreeNodes p,
      Address.IsChild v d ∧ Address.childIndex d = i.val := by
    intro i
    have hin : i.val < n := by
      have hi := i.isLt
      have hk : k < n := (Address.last c (Address.child_depth_pos hvc)).isLt
      omega
    have hile : (⟨i.val, hin⟩ : Fin n) ≤ Address.last c (Address.child_depth_pos hvc) := by
      change i.val ≤ k
      have hi := i.isLt
      omega
    obtain ⟨d, hd, hvd, hjd⟩ := T.subtree_child_at_le hv hc hvc ⟨i.val, hin⟩ hile
    refine ⟨d, hd, hvd, ?_⟩
    rw [Address.childIndex_eq_last d (Address.child_depth_pos hvd)]
    exact congrArg Fin.val hjd
  let f : Fin (k + 1) → ↥(T.subtreeNodes p) := fun i =>
    ⟨Classical.choose (hex i), (Classical.choose_spec (hex i)).1⟩
  have hindex : ∀ i, Address.childIndex (f i).val = i.val := by
    intro i
    exact (Classical.choose_spec (hex i)).2.2
  have hf : Function.Injective f := by
    intro i j hij
    have he := congrArg (fun w : ↥(T.subtreeNodes p) => Address.childIndex w.val) hij
    rw [hindex i, hindex j] at he
    exact Fin.ext he
  have hcard := Fintype.card_le_of_injective f hf
  simp only [Fintype.card_fin, Fintype.card_coe] at hcard
  change k < (T.subtreeNodes p).card
  omega

/-- Every coordinate retained after stripping the subtree prefix fits the smaller bound. -/
theorem subtree_coordinate_lt_card {n : ℕ} (T : Tree n) {p v : Address n}
    (hv : v ∈ T.subtreeNodes p) (i : Fin v.1.val) (hi : p.1.val ≤ i.val) :
    (v.2 i).val < (T.subtreeNodes p).card := by
  have hpv := (T.mem_subtreeNodes p v).mp hv
  have h1 : i.val + 1 ≤ v.1.val := by omega
  let q := Address.take v i.val (by omega)
  let c := Address.take v (i.val + 1) h1
  have hqv : Address.IsPrefix q v := Address.take_isPrefix v _ _
  have hcv : Address.IsPrefix c v := Address.take_isPrefix v _ _
  have hq : q ∈ T.subtreeNodes p := (T.mem_subtreeNodes p q).mpr
    ⟨T.prefix_mem hpv.1 hqv, hpv.2.of_common_extension hqv hi⟩
  have hc : c ∈ T.subtreeNodes p := (T.mem_subtreeNodes p c).mpr
    ⟨T.prefix_mem hpv.1 hcv, hpv.2.of_common_extension hcv (by change p.1.val ≤ i.val + 1; omega)⟩
  have hqc : Address.IsChild q c := Address.take_succ_isChild v i.val h1
  have h := T.subtree_child_position_lt_card hq hc hqc
  have he : Address.last c (Address.child_depth_pos hqc) = v.2 i :=
    Address.last_take_succ v i.val h1
  rw [he] at h
  exact h

theorem subtree_weak_edges {n : ℕ} (T : Tree n) {p v c : Address n}
    (hv : v ∈ T.subtreeNodes p) (hc : c ∈ T.subtreeNodes p)
    (hvc : Address.IsChild v c) : T.label v ≤ T.label c :=
  T.weak_edges v ((T.mem_subtreeNodes p v).mp hv).1
    c ((T.mem_subtreeNodes p c).mp hc).1 hvc

theorem subtree_weak_siblings {n : ℕ} (T : Tree n) {p v c d : Address n}
    (hv : v ∈ T.subtreeNodes p) (hc : c ∈ T.subtreeNodes p)
    (hd : d ∈ T.subtreeNodes p) (hcd : Address.SiblingLE v c d) : T.label c ≤ T.label d :=
  T.weak_siblings v ((T.mem_subtreeNodes p v).mp hv).1
    c ((T.mem_subtreeNodes p c).mp hc).1 d ((T.mem_subtreeNodes p d).mp hd).1 hcd

/-- The two depth parity classes exchange after removing the original root. -/
theorem rootChild_depth_parity {n : ℕ} (T : Tree n) {p v : Address n}
    (hp : p ∈ T.rootChildren) (hv : v ∈ T.subtreeNodes p) :
    (Even (Address.relativeDepth p v) ↔ Odd v.1.val) ∧
      (Odd (Address.relativeDepth p v) ↔ Even v.1.val) :=
  ⟨Address.even_relative_iff_odd (Finset.mem_filter.mp hp).2 (Finset.mem_filter.mp hv).2,
   Address.odd_relative_iff_even (Finset.mem_filter.mp hp).2 (Finset.mem_filter.mp hv).2⟩

/-- Even-outdegree vertices at even local depth inside a descendant block. -/
noncomputable def subtreeEE {n : ℕ} (T : Tree n) (p : Address n) : ℕ :=
  ((T.subtreeNodes p).filter fun v =>
    Even (Address.relativeDepth p v) ∧ Even (T.subtreeOutdegree p v)).card

/-- Even-outdegree vertices at odd local depth inside a descendant block. -/
noncomputable def subtreeOE {n : ℕ} (T : Tree n) (p : Address n) : ℕ :=
  ((T.subtreeNodes p).filter fun v =>
    Odd (Address.relativeDepth p v) ∧ Even (T.subtreeOutdegree p v)).card

theorem rootChild_subtreeEE_eq {n : ℕ} (T : Tree n) {p : Address n}
    (hp : p ∈ T.rootChildren) :
    T.subtreeEE p =
      ((T.subtreeNodes p).filter fun v => Odd v.1.val ∧ Even (T.outdegree v)).card := by
  unfold subtreeEE
  apply congrArg Finset.card
  apply Finset.filter_congr
  intro v hv
  rw [T.subtreeOutdegree_eq hv]
  exact and_congr (T.rootChild_depth_parity hp hv).1 Iff.rfl

theorem rootChild_subtreeOE_eq {n : ℕ} (T : Tree n) {p : Address n}
    (hp : p ∈ T.rootChildren) :
    T.subtreeOE p =
      ((T.subtreeNodes p).filter fun v => Even v.1.val ∧ Even (T.outdegree v)).card := by
  unfold subtreeOE
  apply congrArg Finset.card
  apply Finset.filter_congr
  intro v hv
  rw [T.subtreeOutdegree_eq hv]
  exact and_congr (T.rootChild_depth_parity hp hv).2 Iff.rfl

end Tree
end Schett
