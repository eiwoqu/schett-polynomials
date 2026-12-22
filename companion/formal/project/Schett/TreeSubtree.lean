import Schett.TreeDecomposition

/-!
Actual subtree extraction into its own finite address space. Only the
extracted root label is reset to zero. No generating-function equality
is asserted by this construction.
-/
namespace Schett

attribute [local instance] Classical.propDecidable

namespace Address

theorem ext_coordinates {n : ℕ} {v w : Address n} (hd : v.1.val = w.1.val)
    (hc : ∀ (i : Fin v.1.val) (j : Fin w.1.val), i.val = j.val →
      (v.2 i).val = (w.2 j).val) : v = w := by
  rcases v with ⟨kv, fv⟩
  rcases w with ⟨kw, fw⟩
  have hk : kw = kv := Fin.ext hd.symm
  cases hk
  have hf : fv = fw := by
    funext i
    exact Fin.ext (hc i i rfl)
  cases hf
  rfl

theorem coordinates_eq_of_eq {n : ℕ} {v w : Address n} (h : v = w)
    (i : Fin v.1.val) (j : Fin w.1.val) (hij : i.val = j.val) :
    (v.2 i).val = (w.2 j).val := by
  cases h
  have he : i = j := Fin.ext hij
  cases he
  rfl

end Address

namespace Tree

/-- Delete the common prefix and shrink every coordinate to the block cardinality. -/
noncomputable def subtreeAddress {n : ℕ} (T : Tree n) (p : Address n)
    (v : ↥(T.subtreeNodes p)) : Address (T.subtreeNodes p).card :=
  ⟨⟨Address.relativeDepth p v.val, by
      have h := T.relativeDepth_lt_subtree_card v.property
      omega⟩,
    fun i =>
      let j : Fin v.val.1.val := ⟨p.1.val + i.val, by
        have hd := Address.depth_eq_prefix_add_relative
          ((T.mem_subtreeNodes p v.val).mp v.property).2
        have hi : i.val < Address.relativeDepth p v.val := i.isLt
        omega⟩
      ⟨(v.val.2 j).val, T.subtree_coordinate_lt_card v.property j (by
        change p.1.val ≤ p.1.val + i.val
        omega)⟩⟩

@[simp] theorem subtreeAddress_depth {n : ℕ} (T : Tree n) (p : Address n)
    (v : ↥(T.subtreeNodes p)) :
    (T.subtreeAddress p v).1.val = Address.relativeDepth p v.val := rfl

/-- Coordinate correspondence for every retained original coordinate. -/
theorem subtreeAddress_coordinate {n : ℕ} (T : Tree n) (p : Address n)
    (v : ↥(T.subtreeNodes p)) (i : Fin v.val.1.val) (hi : p.1.val ≤ i.val) :
    ((T.subtreeAddress p v).2 ⟨i.val - p.1.val, by
      have hd := Address.depth_eq_prefix_add_relative
        ((T.mem_subtreeNodes p v.val).mp v.property).2
      have _hilt := i.isLt
      change i.val - p.1.val < Address.relativeDepth p v.val
      omega⟩).val = (v.val.2 i).val := by
  have hb : p.1.val + (i.val - p.1.val) < v.val.1.val := by
    have hii := i.isLt
    omega
  change (v.val.2 ⟨p.1.val + (i.val - p.1.val), hb⟩).val = (v.val.2 i).val
  have he : (⟨p.1.val + (i.val - p.1.val), hb⟩ : Fin v.val.1.val) = i :=
    Fin.ext (by change p.1.val + (i.val - p.1.val) = i.val; omega)
  rw [he]

/-- Prefix deletion is injective inside one descendant block. -/
theorem subtreeAddress_injective {n : ℕ} (T : Tree n) (p : Address n) :
    Function.Injective (T.subtreeAddress p) := by
  intro v w h
  have hvp := ((T.mem_subtreeNodes p v.val).mp v.property).2
  have hwp := ((T.mem_subtreeNodes p w.val).mp w.property).2
  have hdv := Address.depth_eq_prefix_add_relative hvp
  have hdw := Address.depth_eq_prefix_add_relative hwp
  have hrel : Address.relativeDepth p v.val = Address.relativeDepth p w.val :=
    congrArg (fun x : Address (T.subtreeNodes p).card => x.1.val) h
  apply Subtype.ext
  apply Address.ext_coordinates (by omega)
  intro i j hij
  by_cases hi : i.val < p.1.val
  · have hj : j.val < p.1.val := by omega
    have he : (⟨j.val, hj⟩ : Fin p.1.val) = ⟨i.val, hi⟩ := Fin.ext hij.symm
    have hw := congrArg Fin.val (hwp.2 ⟨j.val, hj⟩)
    have hpc := congrArg (fun k : Fin p.1.val => (p.2 k).val) he
    exact (congrArg Fin.val (hvp.2 ⟨i.val, hi⟩)).trans (hw.trans hpc).symm
  · have hiv : p.1.val ≤ i.val := by omega
    have hjw : p.1.val ≤ j.val := by omega
    have hil : i.val - p.1.val < Address.relativeDepth p v.val := by
      have hii := i.isLt
      omega
    have hjl : j.val - p.1.val < Address.relativeDepth p w.val := by
      have hjj := j.isLt
      omega
    have hh := Address.coordinates_eq_of_eq h
      ⟨i.val - p.1.val, hil⟩ ⟨j.val - p.1.val, hjl⟩ (by
        change i.val - p.1.val = j.val - p.1.val
        omega)
    rw [T.subtreeAddress_coordinate p v i hiv,
      T.subtreeAddress_coordinate p w j hjw] at hh
    exact hh

@[simp] theorem subtreeAddress_root {n : ℕ} (T : Tree n) (p : Address n)
    (hp : p ∈ T.nodes) :
    T.subtreeAddress p ⟨p, T.subtree_root_mem hp⟩ = Address.root (T.subtreeNodes p).card := by
  apply Address.eq_root_of_depth_zero
  simp [Address.relativeDepth]

theorem subtreeAddress_eq_root_iff {n : ℕ} (T : Tree n) (p : Address n)
    (hp : p ∈ T.nodes) (v : ↥(T.subtreeNodes p)) :
    T.subtreeAddress p v = Address.root (T.subtreeNodes p).card ↔ v.val = p := by
  constructor
  · intro h
    have he := T.subtreeAddress_injective p (h.trans (T.subtreeAddress_root p hp).symm)
    exact congrArg Subtype.val he
  · intro h
    have he : v = ⟨p, T.subtree_root_mem hp⟩ := Subtype.ext h
    rw [he, T.subtreeAddress_root p hp]

/-- Immediate-child relations are preserved and reflected exactly. -/
theorem subtreeAddress_isChild_iff {n : ℕ} (T : Tree n) (p : Address n)
    (v w : ↥(T.subtreeNodes p)) :
    Address.IsChild (T.subtreeAddress p v) (T.subtreeAddress p w) ↔
      Address.IsChild v.val w.val := by
  have hvp := ((T.mem_subtreeNodes p v.val).mp v.property).2
  have hwp := ((T.mem_subtreeNodes p w.val).mp w.property).2
  have hdv := Address.depth_eq_prefix_add_relative hvp
  have hdw := Address.depth_eq_prefix_add_relative hwp
  constructor
  · intro h
    have hrel : Address.relativeDepth p w.val = Address.relativeDepth p v.val + 1 := h.1
    refine ⟨by omega, ?_⟩
    intro i
    apply Fin.ext
    by_cases hi : i.val < p.1.val
    · exact (congrArg Fin.val (hwp.2 ⟨i.val, hi⟩)).trans
        (congrArg Fin.val (hvp.2 ⟨i.val, hi⟩)).symm
    · have hile : p.1.val ≤ i.val := by omega
      have hil : i.val - p.1.val < Address.relativeDepth p v.val := by
        have hii := i.isLt
        omega
      have hh := congrArg Fin.val (h.2 ⟨i.val - p.1.val, hil⟩)
      have hwcoord := T.subtreeAddress_coordinate p w
        ⟨i.val, by have hii := i.isLt; omega⟩ hile
      have hvcoord := T.subtreeAddress_coordinate p v i hile
      exact hwcoord.symm.trans (hh.trans hvcoord)
  · intro h
    have hlen : w.val.1.val = v.val.1.val + 1 := h.1
    refine ⟨by change Address.relativeDepth p w.val = Address.relativeDepth p v.val + 1; omega, ?_⟩
    intro i
    apply Fin.ext
    have hi : p.1.val + i.val < v.val.1.val := by
      have hii : i.val < Address.relativeDepth p v.val := i.isLt
      omega
    change (w.val.2 ⟨p.1.val + i.val, _⟩).val =
      (v.val.2 ⟨p.1.val + i.val, hi⟩).val
    exact congrArg (fun x : Fin n => x.val) (h.2 ⟨p.1.val + i.val, hi⟩)

/-- Numeric child positions are unchanged by deleting the common prefix. -/
theorem subtreeAddress_last {n : ℕ} (T : Tree n) (p : Address n)
    (v w : ↥(T.subtreeNodes p)) (h : Address.IsChild v.val w.val) :
    (Address.last (T.subtreeAddress p w)
      (Address.child_depth_pos ((T.subtreeAddress_isChild_iff p v w).mpr h))).val =
      (Address.last w.val (Address.child_depth_pos h)).val := by
  dsimp [Address.last, subtreeAddress]
  apply congrArg (fun i : Fin w.val.1.val => (w.val.2 i).val)
  apply Fin.ext
  have hpv := ((T.mem_subtreeNodes p v.val).mp v.property).2.1
  have hc : w.val.1.val = v.val.1.val + 1 := h.1
  dsimp [Address.relativeDepth]
  omega

/-- The transported node set in the smaller address space. -/
noncomputable def subtreeImageNodes {n : ℕ} (T : Tree n) (p : Address n) :
    Finset (Address (T.subtreeNodes p).card) :=
  Finset.univ.image (T.subtreeAddress p)

@[simp] theorem mem_subtreeImageNodes {n : ℕ} (T : Tree n) (p : Address n)
    (x : Address (T.subtreeNodes p).card) :
    x ∈ T.subtreeImageNodes p ↔ ∃ v : ↥(T.subtreeNodes p), T.subtreeAddress p v = x := by
  simp [subtreeImageNodes]

theorem subtreeImageNodes_card {n : ℕ} (T : Tree n) (p : Address n) :
    (T.subtreeImageNodes p).card = (T.subtreeNodes p).card := by
  rw [subtreeImageNodes, Finset.card_image_of_injective _ (T.subtreeAddress_injective p)]
  simp only [Finset.card_univ, Fintype.card_coe]

theorem subtreeImageNodes_root_mem {n : ℕ} (T : Tree n) (p : Address n) (hp : p ∈ T.nodes) :
    Address.root (T.subtreeNodes p).card ∈ T.subtreeImageNodes p :=
  (T.mem_subtreeImageNodes p _).mpr ⟨⟨p, T.subtree_root_mem hp⟩, T.subtreeAddress_root p hp⟩

/-- Original labels recovered through the injective address map; zero off its image. -/
noncomputable def subtreeLookupLabel {n : ℕ} (T : Tree n) (p : Address n)
    (x : Address (T.subtreeNodes p).card) : Fin 3 :=
  if h : ∃ v : ↥(T.subtreeNodes p), T.subtreeAddress p v = x then
    T.label (Classical.choose h).val else 0

theorem subtreeLookupLabel_at {n : ℕ} (T : Tree n) (p : Address n)
    (v : ↥(T.subtreeNodes p)) :
    T.subtreeLookupLabel p (T.subtreeAddress p v) = T.label v.val := by
  have h : ∃ w : ↥(T.subtreeNodes p), T.subtreeAddress p w = T.subtreeAddress p v := ⟨v, rfl⟩
  rw [subtreeLookupLabel, dite_eq_left h]
  have he : Classical.choose h = v := T.subtreeAddress_injective p (Classical.choose_spec h)
  rw [he]

/-- Only the extracted root is reset. All other occupied labels are inherited. -/
noncomputable def subtreeResetLabel {n : ℕ} (T : Tree n) (p : Address n)
    (x : Address (T.subtreeNodes p).card) : Fin 3 :=
  if x = Address.root (T.subtreeNodes p).card then 0 else T.subtreeLookupLabel p x

@[simp] theorem subtreeResetLabel_root {n : ℕ} (T : Tree n) (p : Address n) :
    T.subtreeResetLabel p (Address.root (T.subtreeNodes p).card) = 0 := by
  simp [subtreeResetLabel]

theorem subtreeResetLabel_at_nonroot {n : ℕ} (T : Tree n) (p : Address n)
    (hp : p ∈ T.nodes) (v : ↥(T.subtreeNodes p)) (hne : v.val ≠ p) :
    T.subtreeResetLabel p (T.subtreeAddress p v) = T.label v.val := by
  have hr : T.subtreeAddress p v ≠ Address.root (T.subtreeNodes p).card :=
    fun h => hne ((T.subtreeAddress_eq_root_iff p hp v).mp h)
  rw [subtreeResetLabel, ite_eq_right hr, T.subtreeLookupLabel_at p v]

theorem subtreeResetLabel_inactive {n : ℕ} (T : Tree n) (p : Address n)
    (x : Address (T.subtreeNodes p).card) (hx : x ∉ T.subtreeImageNodes p) :
    T.subtreeResetLabel p x = 0 := by
  unfold subtreeResetLabel
  split_ifs with hr
  · rfl
  · unfold subtreeLookupLabel
    split_ifs with hex
    · exact False.elim (hx ((T.mem_subtreeImageNodes p x).mpr hex))
    · rfl

/-- A proper descendant child cannot be the root of its own containing block. -/
theorem subtree_child_ne_root {n : ℕ} (T : Tree n) (p : Address n)
    (v w : ↥(T.subtreeNodes p)) (h : Address.IsChild v.val w.val) : w.val ≠ p := by
  intro he
  have hpv := ((T.mem_subtreeNodes p v.val).mp v.property).2.1
  have hc : w.val.1.val = v.val.1.val + 1 := h.1
  rw [he] at hc
  omega

/-- An actual smaller-bound tree, with only its root label replaced by zero. -/
noncomputable def extractSubtree {n : ℕ} (T : Tree n) (p : Address n) (hp : p ∈ T.nodes) :
    Tree (T.subtreeNodes p).card where
  nodes := T.subtreeImageNodes p
  label := T.subtreeResetLabel p
  root_mem := T.subtreeImageNodes_root_mem p hp
  root_label := T.subtreeResetLabel_root p
  inactive_zero := T.subtreeResetLabel_inactive p
  card_nodes := T.subtreeImageNodes_card p
  prefix_closed := by
    intro x hx hxpos
    obtain ⟨v, rfl⟩ := (T.mem_subtreeImageNodes p x).mp hx
    have hvne : v.val ≠ p := by
      intro he
      rw [(T.subtreeAddress_eq_root_iff p hp v).mpr he] at hxpos
      exact Nat.lt_irrefl 0 hxpos
    obtain ⟨q, hq, hqv⟩ := T.subtree_parent_exists v.property hvne
    exact ⟨T.subtreeAddress p ⟨q, hq⟩,
      (T.mem_subtreeImageNodes p _).mpr ⟨⟨q, hq⟩, rfl⟩,
      (T.subtreeAddress_isChild_iff p ⟨q, hq⟩ v).mpr hqv⟩
  siblings_no_gaps := by
    intro x hx y hy hxy j hj
    obtain ⟨v, rfl⟩ := (T.mem_subtreeImageNodes p x).mp hx
    obtain ⟨w, rfl⟩ := (T.mem_subtreeImageNodes p y).mp hy
    have hvw : Address.IsChild v.val w.val := (T.subtreeAddress_isChild_iff p v w).mp hxy
    have hlast := T.subtreeAddress_last p v w hvw
    have hjnat : j.val < (Address.last w.val (Address.child_depth_pos hvw)).val := by
      have h : j.val < (Address.last (T.subtreeAddress p w) (Address.child_depth_pos hxy)).val := hj
      omega
    let jold : Fin n := ⟨j.val, hjnat.trans (Address.last w.val (Address.child_depth_pos hvw)).isLt⟩
    obtain ⟨d, hd, hvd, hlastd⟩ := T.subtree_siblings_no_gaps v.property w.property hvw jold hjnat
    let dv : ↥(T.subtreeNodes p) := ⟨d, hd⟩
    have hnew : Address.IsChild (T.subtreeAddress p v) (T.subtreeAddress p dv) :=
      (T.subtreeAddress_isChild_iff p v dv).mpr hvd
    refine ⟨T.subtreeAddress p dv, (T.mem_subtreeImageNodes p _).mpr ⟨dv, rfl⟩, hnew, ?_⟩
    apply Fin.ext
    exact (T.subtreeAddress_last p v dv hvd).trans (congrArg Fin.val hlastd)
  weak_edges := by
    intro x hx y hy hxy
    obtain ⟨v, rfl⟩ := (T.mem_subtreeImageNodes p x).mp hx
    obtain ⟨w, rfl⟩ := (T.mem_subtreeImageNodes p y).mp hy
    have hvw : Address.IsChild v.val w.val := (T.subtreeAddress_isChild_iff p v w).mp hxy
    have hwne := T.subtree_child_ne_root p v w hvw
    by_cases hvroot : v.val = p
    · rw [(T.subtreeAddress_eq_root_iff p hp v).mpr hvroot, T.subtreeResetLabel_root p]
      exact Fin.zero_le _
    · rw [T.subtreeResetLabel_at_nonroot p hp v hvroot,
        T.subtreeResetLabel_at_nonroot p hp w hwne]
      exact T.subtree_weak_edges v.property w.property hvw
  weak_siblings := by
    intro x hx y hy z hz hxyz
    obtain ⟨v, rfl⟩ := (T.mem_subtreeImageNodes p x).mp hx
    obtain ⟨w, rfl⟩ := (T.mem_subtreeImageNodes p y).mp hy
    obtain ⟨d, rfl⟩ := (T.mem_subtreeImageNodes p z).mp hz
    have hvw : Address.IsChild v.val w.val := (T.subtreeAddress_isChild_iff p v w).mp hxyz.1
    have hvd : Address.IsChild v.val d.val := (T.subtreeAddress_isChild_iff p v d).mp hxyz.2.1
    have hwne := T.subtree_child_ne_root p v w hvw
    have hdne := T.subtree_child_ne_root p v d hvd
    rw [T.subtreeResetLabel_at_nonroot p hp w hwne,
      T.subtreeResetLabel_at_nonroot p hp d hdne]
    apply T.subtree_weak_siblings v.property w.property d.property
    refine ⟨hvw, hvd, ?_⟩
    intro hwpos hdpos
    change (Address.last w.val hwpos).val ≤ (Address.last d.val hdpos).val
    rw [← T.subtreeAddress_last p v w hvw, ← T.subtreeAddress_last p v d hvd]
    exact hxyz.2.2 _ _

/-- Retain the original root label externally alongside the reset-root tree. -/
noncomputable def extractSubtreeMarked {n : ℕ} (T : Tree n) (p : Address n) (hp : p ∈ T.nodes) :
    Fin 3 × Tree (T.subtreeNodes p).card := (T.label p, T.extractSubtree p hp)

@[simp] theorem extractSubtreeMarked_flag {n : ℕ} (T : Tree n) (p : Address n)
    (hp : p ∈ T.nodes) : (T.extractSubtreeMarked p hp).1 = T.label p := rfl

@[simp] theorem extractSubtree_nodes {n : ℕ} (T : Tree n) (p : Address n)
    (hp : p ∈ T.nodes) : (T.extractSubtree p hp).nodes = T.subtreeImageNodes p := rfl

@[simp] theorem extractSubtree_label_nonroot {n : ℕ} (T : Tree n) (p : Address n)
    (hp : p ∈ T.nodes) (v : ↥(T.subtreeNodes p)) (hne : v.val ≠ p) :
    (T.extractSubtree p hp).label (T.subtreeAddress p v) = T.label v.val :=
  T.subtreeResetLabel_at_nonroot p hp v hne

/-- Filtered cardinalities are preserved by the exact finite address transport. -/
theorem subtreeAddress_filter_card {n : ℕ} (T : Tree n) (p : Address n)
    (P : Address n → Prop) (Q : Address (T.subtreeNodes p).card → Prop)
    [DecidablePred P] [DecidablePred Q]
    (hPQ : ∀ v : ↥(T.subtreeNodes p), P v.val ↔ Q (T.subtreeAddress p v)) :
    ((T.subtreeNodes p).filter P).card = ((T.subtreeImageNodes p).filter Q).card := by
  refine Finset.card_bij
    (fun v hv => T.subtreeAddress p ⟨v, (Finset.mem_filter.mp hv).1⟩) ?_ ?_ ?_
  · intro v hv
    let vv : ↥(T.subtreeNodes p) := ⟨v, (Finset.mem_filter.mp hv).1⟩
    exact Finset.mem_filter.mpr
      ⟨(T.mem_subtreeImageNodes p _).mpr ⟨vv, rfl⟩, (hPQ vv).mp (Finset.mem_filter.mp hv).2⟩
  · intro v hv w hw he
    exact congrArg Subtype.val (T.subtreeAddress_injective p he)
  · intro x hx
    obtain ⟨v, hv⟩ := (T.mem_subtreeImageNodes p x).mp (Finset.mem_filter.mp hx).1
    have hQ : Q (T.subtreeAddress p v) := hv.symm ▸ (Finset.mem_filter.mp hx).2
    refine ⟨v.val, Finset.mem_filter.mpr ⟨v.property, (hPQ v).mpr hQ⟩, ?_⟩
    exact hv

/-- Every extracted vertex has exactly its original outdegree, including the new root. -/
theorem extractSubtree_outdegree {n : ℕ} (T : Tree n) (p : Address n)
    (hp : p ∈ T.nodes) (v : ↥(T.subtreeNodes p)) :
    (T.extractSubtree p hp).outdegree (T.subtreeAddress p v) = T.outdegree v.val := by
  have hcard := T.subtreeAddress_filter_card p (Address.IsChild v.val)
    (Address.IsChild (T.subtreeAddress p v))
    (fun w => (T.subtreeAddress_isChild_iff p v w).symm)
  calc
    (T.extractSubtree p hp).outdegree (T.subtreeAddress p v) =
        ((T.subtreeImageNodes p).filter (Address.IsChild (T.subtreeAddress p v))).card := rfl
    _ = ((T.subtreeNodes p).filter (Address.IsChild v.val)).card := hcard.symm
    _ = T.outdegree v.val := T.subtreeOutdegree_eq v.property

/-- Exact even-depth, even-outdegree statistic after extraction. -/
theorem extractSubtree_ee {n : ℕ} (T : Tree n) (p : Address n) (hp : p ∈ T.nodes) :
    (T.extractSubtree p hp).ee = T.subtreeEE p := by
  have hcard := T.subtreeAddress_filter_card p
    (fun v => Even (Address.relativeDepth p v) ∧ Even (T.subtreeOutdegree p v))
    (fun x => Even x.1.val ∧ Even ((T.extractSubtree p hp).outdegree x)) (by
      intro v
      rw [T.extractSubtree_outdegree p hp v, T.subtreeOutdegree_eq v.property]
      rfl)
  calc
    (T.extractSubtree p hp).ee = ((T.subtreeImageNodes p).filter
        fun x => Even x.1.val ∧ Even ((T.extractSubtree p hp).outdegree x)).card := by
      unfold ee
      apply congrArg Finset.card
      ext x
      simp only [Finset.mem_filter, extractSubtree_nodes]
    _ = ((T.subtreeNodes p).filter fun v =>
        Even (Address.relativeDepth p v) ∧ Even (T.subtreeOutdegree p v)).card := by
      exact hcard.symm
    _ = T.subtreeEE p := by
      unfold subtreeEE
      apply congrArg Finset.card
      ext x
      simp only [Finset.mem_filter]

/-- Exact odd-depth, even-outdegree statistic after extraction. -/
theorem extractSubtree_oe {n : ℕ} (T : Tree n) (p : Address n) (hp : p ∈ T.nodes) :
    (T.extractSubtree p hp).oe = T.subtreeOE p := by
  have hcard := T.subtreeAddress_filter_card p
    (fun v => Odd (Address.relativeDepth p v) ∧ Even (T.subtreeOutdegree p v))
    (fun x => Odd x.1.val ∧ Even ((T.extractSubtree p hp).outdegree x)) (by
      intro v
      rw [T.extractSubtree_outdegree p hp v, T.subtreeOutdegree_eq v.property]
      rfl)
  calc
    (T.extractSubtree p hp).oe = ((T.subtreeImageNodes p).filter
        fun x => Odd x.1.val ∧ Even ((T.extractSubtree p hp).outdegree x)).card := by
      unfold oe
      apply congrArg Finset.card
      ext x
      simp only [Finset.mem_filter, extractSubtree_nodes]
    _ = ((T.subtreeNodes p).filter fun v =>
        Odd (Address.relativeDepth p v) ∧ Even (T.subtreeOutdegree p v)).card := by
      exact hcard.symm
    _ = T.subtreeOE p := by
      unfold subtreeOE
      apply congrArg Finset.card
      ext x
      simp only [Finset.mem_filter]

/-- For a root-child block, extracted even depths are precisely original odd depths. -/
theorem extractSubtree_ee_rootChild {n : ℕ} (T : Tree n) (p : Address n)
    (hp : p ∈ T.rootChildren) :
    (T.extractSubtree p ((T.mem_rootChildren p).mp hp).1).ee =
      ((T.subtreeNodes p).filter fun v => Odd v.1.val ∧ Even (T.outdegree v)).card :=
  (T.extractSubtree_ee p _).trans (T.rootChild_subtreeEE_eq hp)

/-- For a root-child block, extracted odd depths are precisely original even depths. -/
theorem extractSubtree_oe_rootChild {n : ℕ} (T : Tree n) (p : Address n)
    (hp : p ∈ T.rootChildren) :
    (T.extractSubtree p ((T.mem_rootChildren p).mp hp).1).oe =
      ((T.subtreeNodes p).filter fun v => Even v.1.val ∧ Even (T.outdegree v)).card :=
  (T.extractSubtree_oe p _).trans (T.rootChild_subtreeOE_eq hp)

end Tree
end Schett
