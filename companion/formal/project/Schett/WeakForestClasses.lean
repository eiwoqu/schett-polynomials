import Schett.WeakTreeForest
import Mathlib.Data.List.OfFn
import Mathlib.Algebra.BigOperators.Fin

/-!
Classification of actual root-reset component trees and the sorted two-block
forest product. Every normalization is proved from finite label counts.
-/
namespace Schett

attribute [local instance] Classical.propDecidable
set_option backward.isDefEq.respectTransparency false

namespace Tree

/-- The three label fibers partition the actual occupied node set. -/
theorem labelCount_sum {n : ℕ} (T : Tree n) :
    T.labelCount 0 + T.labelCount 1 + T.labelCount 2 = n := by
  have h := Finset.card_eq_sum_card_fiberwise
    (s := T.nodes) (t := (Finset.univ : Finset (Fin 3))) (f := T.label)
    (fun _ _ => Finset.mem_univ _)
  have hsum : (∑ k : Fin 3, T.labelCount k) = T.nodes.card := by
    calc
      _ = ∑ k : Fin 3, (T.nodes.filter fun v => T.label v = k).card := by
        apply Finset.sum_congr rfl
        intro k _
        unfold labelCount
        apply congrArg Finset.card
        ext v
        simp only [Finset.mem_filter]
      _ = _ := h.symm
  simpa [Fin.sum_univ_succ, T.card_nodes, Nat.add_assoc] using hsum

/-- Changing an equal ambient bound changes no actual tree data. -/
def reindex {m n : ℕ} (h : m = n) (T : Tree m) : Tree n := h ▸ T

@[simp] theorem reindex_labelCount {m n : ℕ} (h : m = n) (T : Tree m) (k : Fin 3) :
    (T.reindex h).labelCount k = T.labelCount k := by cases h; rfl

@[simp] theorem reindex_ee {m n : ℕ} (h : m = n) (T : Tree m) :
    (T.reindex h).ee = T.ee := by cases h; rfl

@[simp] theorem reindex_oe {m n : ℕ} (h : m = n) (T : Tree m) :
    (T.reindex h).oe = T.oe := by cases h; rfl

theorem reindex_heq {m n : ℕ} (h : m = n) (T : Tree m) : HEq (T.reindex h) T := by
  cases h
  rfl

theorem label_ne_of_count_zero {n : ℕ} (T : Tree n) {k : Fin 3}
    (hzero : T.labelCount k = 0) {x : Address n} (hx : x ∈ T.nodes) : T.label x ≠ k := by
  intro he
  have hm : x ∈ T.nodes.filter (fun v => T.label v = k) := Finset.mem_filter.mpr ⟨hx, he⟩
  have hp : 0 < T.labelCount k := Finset.card_pos.mpr ⟨x, hm⟩
  omega

end Tree

/-- An actual finite component with its dummy zero root, before fixing its two label counts. -/
structure RootedClass where
  size : ℕ
  tree : Tree size
  zero : tree.labelCount 0 = 1

namespace RootedClass

noncomputable def ones (C : RootedClass) : ℕ := C.tree.labelCount 1
noncomputable def twos (C : RootedClass) : ℕ := C.tree.labelCount 2
noncomputable def ee (C : RootedClass) : ℕ := C.tree.ee
noncomputable def oe (C : RootedClass) : ℕ := C.tree.oe

theorem size_eq (C : RootedClass) : C.ones + C.twos + 1 = C.size := by
  have h := C.tree.labelCount_sum
  rw [C.zero] at h
  change C.tree.labelCount 1 + C.tree.labelCount 2 + 1 = C.size
  omega

theorem eq_of_parts (C D : RootedClass) (hs : C.size = D.size)
    (ht : HEq C.tree D.tree) : C = D := by
  cases C
  cases D
  dsimp at hs ht
  cases hs
  have h := eq_of_heq ht
  cases h
  rfl

theorem tree_heq_of_eq {C D : RootedClass} (h : C = D) : HEq C.tree D.tree := by cases h; rfl

theorem one_le_nonroot (C : RootedClass) (x : Address C.size)
    (hx : x ∈ C.tree.nodes) (hne : x ≠ Address.root C.size) : (1 : Fin 3) ≤ C.tree.label x := by
  have hz : C.tree.label x ≠ 0 := fun h => hne (C.tree.eq_root_of_label_zero C.zero hx h)
  have hzval : (C.tree.label x).val ≠ 0 := fun h => hz (Fin.ext h)
  change 1 ≤ (C.tree.label x).val
  omega

theorem two_le_nonroot (C : RootedClass) (hones : C.ones = 0) (x : Address C.size)
    (hx : x ∈ C.tree.nodes) (hne : x ≠ Address.root C.size) : (2 : Fin 3) ≤ C.tree.label x := by
  have h1 := C.one_le_nonroot x hx hne
  have hn1 : C.tree.label x ≠ 1 := C.tree.label_ne_of_count_zero hones hx
  have hv1 : (C.tree.label x).val ≠ 1 := fun h => hn1 (Fin.ext h)
  change 1 ≤ (C.tree.label x).val at h1
  change 2 ≤ (C.tree.label x).val
  omega

end RootedClass

/-- Independently counted two-label component trees. -/
abbrev FullTreeClass := Σ a : ℕ, Σ b : ℕ, WeakTree a b

namespace FullTreeClass

noncomputable def toRooted (T : FullTreeClass) : RootedClass :=
  ⟨T.1 + T.2.1 + 1, T.2.2.val, T.2.2.property.1⟩

@[simp] theorem toRooted_ones (T : FullTreeClass) : T.toRooted.ones = T.1 := T.2.2.property.2.1
@[simp] theorem toRooted_twos (T : FullTreeClass) : T.toRooted.twos = T.2.1 := T.2.2.property.2.2
@[simp] theorem toRooted_ee (T : FullTreeClass) : T.toRooted.ee = T.2.2.val.ee := rfl
@[simp] theorem toRooted_oe (T : FullTreeClass) : T.toRooted.oe = T.2.2.val.oe := rfl

theorem toRooted_injective : Function.Injective toRooted := by
  rintro ⟨a, b, T⟩ ⟨c, d, U⟩ he
  have ha : a = c := by simpa only [toRooted_ones] using congrArg RootedClass.ones he
  have hb : b = d := by simpa only [toRooted_twos] using congrArg RootedClass.twos he
  subst c
  subst d
  have ht : T = U := Subtype.ext (eq_of_heq (RootedClass.tree_heq_of_eq he))
  cases ht
  rfl

theorem toRooted_surjective : Function.Surjective toRooted := by
  intro C
  let T := C.tree.reindex C.size_eq.symm
  have hz : T.labelCount 0 = 1 := by simpa only [T, Tree.reindex_labelCount] using C.zero
  have ho : T.labelCount 1 = C.ones := by simp only [T, Tree.reindex_labelCount, RootedClass.ones]
  have ht : T.labelCount 2 = C.twos := by simp only [T, Tree.reindex_labelCount, RootedClass.twos]
  refine ⟨⟨C.ones, C.twos, ⟨T, hz, ho, ht⟩⟩, ?_⟩
  exact RootedClass.eq_of_parts _ C C.size_eq (C.tree.reindex_heq C.size_eq.symm)

end FullTreeClass

/-- Classification uses the actual label partition; its inverse is not an assumption. -/
noncomputable def fullTreeClassEquiv : FullTreeClass ≃ RootedClass :=
  Equiv.ofBijective FullTreeClass.toRooted
    ⟨FullTreeClass.toRooted_injective, FullTreeClass.toRooted_surjective⟩

/-- Root-reset monochromatic label-2 components. -/
abbrev PureClass := {C : RootedClass // C.ones = 0}

/-- Pure label-2 components indexed by their actual nonroot label count. -/
abbrev PureTreeClass := Σ b : ℕ, WeakTree 0 b

namespace PureTreeClass

noncomputable def toPure (T : PureTreeClass) : PureClass :=
  ⟨FullTreeClass.toRooted ⟨0, T.1, T.2⟩, FullTreeClass.toRooted_ones _⟩

theorem toPure_injective : Function.Injective toPure := by
  intro T U he
  have hr : FullTreeClass.toRooted ⟨0, T.1, T.2⟩ = FullTreeClass.toRooted ⟨0, U.1, U.2⟩ :=
    congrArg Subtype.val he
  have hf := FullTreeClass.toRooted_injective hr
  have hb : T.1 = U.1 := congrArg (fun X : FullTreeClass => X.2.1) hf
  rcases T with ⟨b, T⟩
  rcases U with ⟨c, U⟩
  dsimp at hb
  subst c
  have ht : T = U := Subtype.ext (eq_of_heq (RootedClass.tree_heq_of_eq hr))
  cases ht
  rfl

theorem toPure_surjective : Function.Surjective toPure := by
  intro C
  obtain ⟨⟨a, b, T⟩, hT⟩ := FullTreeClass.toRooted_surjective C.val
  have ha : a = 0 := by
    have h := congrArg RootedClass.ones hT
    simpa only [FullTreeClass.toRooted_ones, C.property] using h
  subst a
  exact ⟨⟨b, T⟩, Subtype.ext hT⟩

end PureTreeClass

noncomputable def pureTreeClassEquiv : PureTreeClass ≃ PureClass :=
  Equiv.ofBijective PureTreeClass.toPure
    ⟨PureTreeClass.toPure_injective, PureTreeClass.toPure_surjective⟩

/-- Actual marked component with precisely the conditions inherited from root deletion. -/
def ComponentClass :=
  {C : MarkedTree // (C.2.1 = 1 ∨ C.2.1 = 2) ∧ C.2.2.labelCount 0 = 1 ∧
    ∀ x : Address C.1, x ∈ C.2.2.nodes → x ≠ Address.root C.1 → C.2.1 ≤ C.2.2.label x}

namespace ComponentClass

noncomputable def rooted (C : ComponentClass) : RootedClass :=
  ⟨C.val.1, C.val.2.2, C.property.2.1⟩

noncomputable def ofOne (C : RootedClass) : ComponentClass :=
  ⟨⟨C.size, 1, C.tree⟩, Or.inl rfl, C.zero, C.one_le_nonroot⟩

noncomputable def ofTwo (C : PureClass) : ComponentClass :=
  ⟨⟨C.val.size, 2, C.val.tree⟩, Or.inr rfl, C.val.zero, C.val.two_le_nonroot C.property⟩

theorem rooted_ones_zero_of_flag_two (C : ComponentClass) (hflag : C.val.2.1 = 2) :
    C.rooted.ones = 0 := by
  unfold RootedClass.ones
  apply Finset.card_eq_zero.mpr
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro x hx
  have hv := Finset.mem_filter.mp hx
  have hne : x ≠ Address.root C.val.1 := by
    intro he
    have hl : C.val.2.2.label x = 0 := he ▸ C.val.2.2.root_label
    have hh : (1 : Fin 3) = 0 := hv.2.symm.trans hl
    exact (by decide : (1 : Fin 3) ≠ 0) hh
  have hle := C.property.2.2 x hv.1 hne
  have hv1 : C.val.2.2.label x = 1 := hv.2
  rw [hflag, hv1] at hle
  change (2 : ℕ) ≤ 1 at hle
  omega

noncomputable def split (C : ComponentClass) : RootedClass ⊕ PureClass :=
  if h : C.val.2.1 = 1 then Sum.inl C.rooted else
    Sum.inr ⟨C.rooted, C.rooted_ones_zero_of_flag_two (C.property.1.resolve_left h)⟩

noncomputable def join : RootedClass ⊕ PureClass → ComponentClass
  | Sum.inl C => ofOne C
  | Sum.inr C => ofTwo C

theorem split_join (C : RootedClass ⊕ PureClass) : (join C).split = C := by
  cases C with
  | inl C =>
    simp only [join, split, ofOne, dite_eq_left (rfl : (1 : Fin 3) = 1)]
    rfl
  | inr C =>
    simp only [join, split, ofTwo, dite_eq_right (by decide : (2 : Fin 3) ≠ 1)]
    rfl

theorem join_split (C : ComponentClass) : join C.split = C := by
  unfold split
  split_ifs with h
  · apply Subtype.ext
    change (⟨C.val.1, (1 : Fin 3), C.val.2.2⟩ : MarkedTree) = C.val
    exact MarkedTree.eq_of_parts _ C.val rfl h.symm (HEq.refl _)
  · have ht := C.property.1.resolve_left h
    apply Subtype.ext
    change (⟨C.val.1, (2 : Fin 3), C.val.2.2⟩ : MarkedTree) = C.val
    exact MarkedTree.eq_of_parts _ C.val rfl ht.symm (HEq.refl _)

/-- Restored-label counts and the two parity statistics used by the original tree weights. -/
noncomputable def ones (C : ComponentClass) : ℕ :=
  C.val.2.2.labelCount 1 + if C.val.2.1 = 1 then 1 else 0
noncomputable def twos (C : ComponentClass) : ℕ :=
  C.val.2.2.labelCount 2 + if C.val.2.1 = 2 then 1 else 0
noncomputable def ee (C : ComponentClass) : ℕ := C.val.2.2.ee
noncomputable def oe (C : ComponentClass) : ℕ := C.val.2.2.oe

@[simp] theorem ofOne_ones (C : RootedClass) : (ofOne C).ones = C.ones + 1 := by
  simp [ones, ofOne, RootedClass.ones]
@[simp] theorem ofOne_twos (C : RootedClass) : (ofOne C).twos = C.twos := by
  simp [twos, ofOne, RootedClass.twos]
@[simp] theorem ofTwo_ones (C : PureClass) : (ofTwo C).ones = 0 := by
  simpa [ones, ofTwo, RootedClass.ones] using C.property
@[simp] theorem ofTwo_twos (C : PureClass) : (ofTwo C).twos = C.val.twos + 1 := by
  simp [twos, ofTwo, RootedClass.twos]
@[simp] theorem ofOne_ee (C : RootedClass) : (ofOne C).ee = C.ee := rfl
@[simp] theorem ofOne_oe (C : RootedClass) : (ofOne C).oe = C.oe := rfl
@[simp] theorem ofTwo_ee (C : PureClass) : (ofTwo C).ee = C.val.ee := rfl
@[simp] theorem ofTwo_oe (C : PureClass) : (ofTwo C).oe = C.val.oe := rfl

end ComponentClass

noncomputable def componentRootedEquiv : RootedClass ⊕ PureClass ≃ ComponentClass where
  toFun := ComponentClass.join
  invFun := ComponentClass.split
  left_inv := ComponentClass.split_join
  right_inv := ComponentClass.join_split

/-- Flag-1 components are exactly independent WeakTree a b objects; flag-2 components have a=0. -/
noncomputable def componentClassEquiv : FullTreeClass ⊕ PureTreeClass ≃ ComponentClass :=
  (Equiv.sumCongr fullTreeClassEquiv pureTreeClassEquiv).trans componentRootedEquiv

namespace TwoBlock

variable {A B : Type*}

def tag : A ⊕ B → Fin 3
  | Sum.inl _ => 1
  | Sum.inr _ => 2

def leftPart : List (A ⊕ B) → List A
  | [] => []
  | Sum.inl a :: L => a :: leftPart L
  | Sum.inr _ :: L => leftPart L

def rightPart : List (A ⊕ B) → List B
  | [] => []
  | Sum.inl _ :: L => rightPart L
  | Sum.inr b :: L => b :: rightPart L

def join (P : List A × List B) : List (A ⊕ B) := P.1.map Sum.inl ++ P.2.map Sum.inr

theorem leftPart_append (L K : List (A ⊕ B)) : leftPart (L ++ K) = leftPart L ++ leftPart K := by
  induction L with
  | nil => rfl
  | cons x L ih => cases x <;> simp only [List.cons_append, leftPart, ih, List.cons_append]

theorem rightPart_append (L K : List (A ⊕ B)) : rightPart (L ++ K) = rightPart L ++ rightPart K := by
  induction L with
  | nil => rfl
  | cons x L ih => cases x <;> simp only [List.cons_append, rightPart, ih, List.cons_append]

@[simp] theorem leftPart_map_inl (L : List A) : leftPart (L.map (Sum.inl : A → A ⊕ B)) = L := by
  induction L <;> simp_all [leftPart]
@[simp] theorem leftPart_map_inr (L : List B) : leftPart (L.map (Sum.inr : B → A ⊕ B)) = [] := by
  induction L <;> simp_all [leftPart]
@[simp] theorem rightPart_map_inl (L : List A) : rightPart (L.map (Sum.inl : A → A ⊕ B)) = [] := by
  induction L <;> simp_all [rightPart]
@[simp] theorem rightPart_map_inr (L : List B) : rightPart (L.map (Sum.inr : B → A ⊕ B)) = L := by
  induction L <;> simp_all [rightPart]

@[simp] theorem leftPart_join (P : List A × List B) : leftPart (join P) = P.1 := by
  simp [join, leftPart_append]
@[simp] theorem rightPart_join (P : List A × List B) : rightPart (join P) = P.2 := by
  simp [join, rightPart_append]

theorem leftPart_eq_nil (L : List (A ⊕ B)) (h : ∀ a : A, Sum.inl a ∉ L) : leftPart L = [] := by
  induction L with
  | nil => rfl
  | cons x L ih =>
    cases x with
    | inl a => exact False.elim (h a (by simp))
    | inr b =>
      exact ih (fun a ha => h a (by simp [ha]))

theorem join_sorted (P : List A × List B) : (join P).Pairwise (fun x y => tag x ≤ tag y) := by
  simp only [join, List.pairwise_append, List.pairwise_map, tag]
  refine ⟨?_, ?_, ?_⟩
  · exact List.pairwise_of_forall (fun _ _ => le_rfl)
  · exact List.pairwise_of_forall (fun _ _ => le_rfl)
  · intro x hx y hy
    obtain ⟨a, _, rfl⟩ := List.mem_map.mp hx
    obtain ⟨b, _, rfl⟩ := List.mem_map.mp hy
    change (1 : Fin 3) ≤ 2
    decide

/-- Sorting by a two-valued marker is exactly a left block followed by a right block. -/
theorem join_parts {L : List (A ⊕ B)} (h : L.Pairwise (fun x y => tag x ≤ tag y)) :
    join (leftPart L, rightPart L) = L := by
  induction L with
  | nil => rfl
  | cons x L ih =>
    have hhead := (List.pairwise_cons.mp h).1
    have htail := (List.pairwise_cons.mp h).2
    have hi := ih htail
    cases x with
    | inl a =>
      simpa only [join, leftPart, rightPart, List.map_cons, List.cons_append] using congrArg (List.cons (Sum.inl a)) hi
    | inr b =>
      have hl : leftPart L = [] := leftPart_eq_nil L (fun a ha => by
        have hh := hhead (Sum.inl a) ha
        exact (by decide : ¬ (2 : Fin 3) ≤ 1) hh)
      simp only [join, hl, List.map_nil, List.nil_append] at hi
      simp only [join, leftPart, rightPart, hl, List.map_nil, List.nil_append, List.map_cons, hi]

abbrev Sorted (A B : Type*) := {L : List (A ⊕ B) // L.Pairwise (fun x y => tag x ≤ tag y)}

def equiv (A B : Type*) : Sorted A B ≃ List A × List B where
  toFun L := (leftPart L.val, rightPart L.val)
  invFun P := ⟨join P, join_sorted P⟩
  left_inv L := Subtype.ext (join_parts L.property)
  right_inv P := Prod.ext (leftPart_join P) (rightPart_join P)

end TwoBlock

namespace ComponentClass

@[simp] theorem join_flag (C : RootedClass ⊕ PureClass) : (join C).val.2.1 = TwoBlock.tag C := by
  cases C <;> rfl

@[simp] theorem split_flag (C : ComponentClass) : TwoBlock.tag C.split = C.val.2.1 := by
  have h := congrArg (fun D : ComponentClass => D.val.2.1) (join_split C)
  simpa only [join_flag] using h

end ComponentClass

/-- The actual sorted marked tuple, represented as a finite ordered list. -/
abbrev SortedComponentList :=
  {L : List ComponentClass // L.Pairwise (fun C D => C.val.2.1 ≤ D.val.2.1)}

noncomputable def componentListSplitEquiv : SortedComponentList ≃ TwoBlock.Sorted RootedClass PureClass where
  toFun L := ⟨L.val.map ComponentClass.split, by
    simpa only [List.pairwise_map, ComponentClass.split_flag] using L.property⟩
  invFun L := ⟨L.val.map ComponentClass.join, by
    simpa only [List.pairwise_map, ComponentClass.join_flag] using L.property⟩
  left_inv L := by
    apply Subtype.ext
    simp [List.map_map, Function.comp_def, ComponentClass.join_split]
  right_inv L := by
    apply Subtype.ext
    simp [List.map_map, Function.comp_def, ComponentClass.split_join]

/-- Exact product decomposition of the monotone marker list, before choosing local label counts. -/
noncomputable def componentBlocksEquiv : SortedComponentList ≃ List RootedClass × List PureClass :=
  componentListSplitEquiv.trans (TwoBlock.equiv RootedClass PureClass)

/-- Lift an actual equivalence through ordered finite sequences. -/
def listMapEquiv {A B : Type*} (e : A ≃ B) : List A ≃ List B where
  toFun := List.map e
  invFun := List.map e.symm
  left_inv L := by simp [List.map_map, Function.comp_def]
  right_inv L := by simp [List.map_map, Function.comp_def]

/-- Independent blocks indexed by their exact local label multisets. -/
noncomputable def normalizedComponentBlocksEquiv :
    SortedComponentList ≃ List FullTreeClass × List PureTreeClass :=
  componentBlocksEquiv.trans (Equiv.prodCongr
    (listMapEquiv fullTreeClassEquiv.symm) (listMapEquiv pureTreeClassEquiv.symm))

theorem componentBlocksEquiv_symm_list (P : List RootedClass × List PureClass) :
    (componentBlocksEquiv.symm P).val =
      P.1.map ComponentClass.ofOne ++ P.2.map ComponentClass.ofTwo := by
  simp [componentBlocksEquiv, componentListSplitEquiv, TwoBlock.equiv, TwoBlock.join,
    List.map_append, List.map_map, Function.comp_def, ComponentClass.join]

/-- Every additive component weight, in particular labels and both parity statistics, splits exactly. -/
theorem componentBlocksEquiv_sum {M : Type*} [AddMonoid M]
    (P : List RootedClass × List PureClass) (w : ComponentClass → M) :
    ((componentBlocksEquiv.symm P).val.map w).sum =
      (P.1.map (fun C => w (ComponentClass.ofOne C))).sum +
      (P.2.map (fun C => w (ComponentClass.ofTwo C))).sum := by
  rw [componentBlocksEquiv_symm_list]
  simp [List.map_append, List.map_map, Function.comp_def, List.sum_append]

namespace ComponentClass

theorem size_eq (C : ComponentClass) : C.ones + C.twos = C.val.1 := by
  have h := C.rooted.size_eq
  change C.val.2.2.labelCount 1 + C.val.2.2.labelCount 2 + 1 = C.val.1 at h
  rcases C.property.1 with h1 | h2
  · simpa [ones, twos, h1, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using h
  · simpa [ones, twos, h2, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using h

end ComponentClass

namespace SortedComponentList

noncomputable def toOrdered (L : SortedComponentList) : OrderedForest L.val.length where
  component i := (L.val.get i).val
  flags_mono := by
    intro i j hij
    rcases lt_or_eq_of_le hij with hlt | he
    · exact L.property.rel_get_of_lt hlt
    · rw [he]
  root_compatible i := (L.val.get i).property.2.2

theorem sum_get {M : Type*} [AddCommMonoid M] (L : SortedComponentList) (w : ComponentClass → M) :
    (∑ i : Fin L.val.length, w (L.val.get i)) = (L.val.map w).sum := by
  rw [← List.sum_ofFn]
  change (List.ofFn (w ∘ L.val.get)).sum = _
  rw [← List.map_ofFn, List.ofFn_get]

theorem toOrdered_totalSize (L : SortedComponentList) :
    L.toOrdered.totalSize = (L.val.map ComponentClass.ones).sum +
      (L.val.map ComponentClass.twos).sum + 1 := by
  unfold OrderedForest.totalSize
  change (∑ i : Fin L.val.length, (L.val.get i).val.1) + 1 = _
  have hs : (∑ i : Fin L.val.length, (L.val.get i).val.1) =
      (L.val.map ComponentClass.ones).sum + (L.val.map ComponentClass.twos).sum := by
    calc
      _ = ∑ i : Fin L.val.length, ((L.val.get i).ones + (L.val.get i).twos) := by
        apply Finset.sum_congr rfl
        intro i _
        exact (L.val.get i).size_eq.symm
      _ = _ := by rw [Finset.sum_add_distrib, L.sum_get, L.sum_get]
  rw [hs]

end SortedComponentList

/-- Sorted actual component lists with prescribed restored label counts. -/
def ComponentForest (a b : ℕ) := {L : SortedComponentList //
  (L.val.map ComponentClass.ones).sum = a ∧ (L.val.map ComponentClass.twos).sum = b}

namespace WeakForest

noncomputable def componentAt {a b : ℕ} (F : WeakForest a b) (i : Fin F.val.val.1) : ComponentClass :=
  ⟨F.val.val.2.component i, F.property.1 i, F.property.2.1 i, F.val.val.2.root_compatible i⟩

noncomputable def components {a b : ℕ} (F : WeakForest a b) : SortedComponentList :=
  ⟨List.ofFn F.componentAt, by
    apply List.pairwise_ofFn.mpr
    intro i j hij
    exact F.val.val.2.flags_mono hij.le⟩

@[simp] theorem components_length {a b : ℕ} (F : WeakForest a b) :
    F.components.val.length = F.val.val.1 := List.length_ofFn

theorem components_sum {a b : ℕ} {M : Type*} [AddCommMonoid M]
    (F : WeakForest a b) (w : ComponentClass → M) :
    (F.components.val.map w).sum = ∑ i : Fin F.val.val.1, w (F.componentAt i) := by
  change ((List.ofFn F.componentAt).map w).sum = _
  rw [List.map_ofFn, List.sum_ofFn]
  rfl

noncomputable def toComponentForest {a b : ℕ} (F : WeakForest a b) : ComponentForest a b :=
  ⟨F.components, by
    rw [F.components_sum ComponentClass.ones, F.components_sum ComponentClass.twos]
    exact ⟨F.property.2.2.1, F.property.2.2.2⟩⟩

end WeakForest

namespace ComponentForest

noncomputable def toWeakForest {a b : ℕ} (L : ComponentForest a b) : WeakForest a b := by
  have hs : L.val.toOrdered.totalSize = a + b + 1 := by
    rw [L.val.toOrdered_totalSize, L.property.1, L.property.2]
  refine ⟨⟨⟨L.val.val.length, L.val.toOrdered⟩, hs⟩, ?_, ?_, ?_, ?_⟩
  · intro i
    exact (L.val.val.get i).property.1
  · intro i
    exact (L.val.val.get i).property.2.1
  · change (∑ i : Fin L.val.val.length, (L.val.val.get i).ones) = a
    rw [L.val.sum_get]
    exact L.property.1
  · change (∑ i : Fin L.val.val.length, (L.val.val.get i).twos) = b
    rw [L.val.sum_get]
    exact L.property.2

@[simp] theorem toComponentForest_toWeakForest {a b : ℕ} (L : ComponentForest a b) :
    L.toWeakForest.toComponentForest = L := by
  apply Subtype.ext
  apply Subtype.ext
  change List.ofFn (fun i : Fin L.val.val.length =>
    (⟨(L.val.val.get i).val, (L.val.val.get i).property⟩ : ComponentClass)) = L.val.val
  exact List.ofFn_get L.val.val

@[simp] theorem toWeakForest_toComponentForest {a b : ℕ} (F : WeakForest a b) :
    F.toComponentForest.toWeakForest = F := by
  apply Subtype.ext
  apply Subtype.ext
  apply Sigma.ext F.components_length
  apply OrderedForest.heq_of_components _ _ F.components_length
  intro j i hji
  change (F.components.val.get j).val = F.val.val.2.component i
  change ((List.ofFn F.componentAt).get j).val = _
  rw [List.get_ofFn]
  have hj : Fin.cast (by simp) j = i := Fin.ext hji
  rw [hj]
  rfl

end ComponentForest

/-- The original finite WeakForest representation and actual sorted component lists coincide. -/
noncomputable def weakForestComponentEquiv (a b : ℕ) : WeakForest a b ≃ ComponentForest a b where
  toFun := WeakForest.toComponentForest
  invFun := ComponentForest.toWeakForest
  left_inv := ComponentForest.toWeakForest_toComponentForest
  right_inv := ComponentForest.toComponentForest_toWeakForest

/-- Restored label counts of the two independent ordered blocks. -/
noncomputable def blockOnes (P : List RootedClass × List PureClass) : ℕ :=
  (P.1.map fun C => C.ones + 1).sum
noncomputable def blockTwos (P : List RootedClass × List PureClass) : ℕ :=
  (P.1.map RootedClass.twos).sum + (P.2.map fun C => C.val.twos + 1).sum
noncomputable def blockEE (P : List RootedClass × List PureClass) : ℕ :=
  (P.1.map RootedClass.ee).sum + (P.2.map fun C => C.val.ee).sum
noncomputable def blockOE (P : List RootedClass × List PureClass) : ℕ :=
  (P.1.map RootedClass.oe).sum + (P.2.map fun C => C.val.oe).sum

theorem componentBlocks_ones (P : List RootedClass × List PureClass) :
    ((componentBlocksEquiv.symm P).val.map ComponentClass.ones).sum = blockOnes P := by
  simpa [blockOnes] using componentBlocksEquiv_sum P ComponentClass.ones

theorem componentBlocks_twos (P : List RootedClass × List PureClass) :
    ((componentBlocksEquiv.symm P).val.map ComponentClass.twos).sum = blockTwos P := by
  simpa [blockTwos] using componentBlocksEquiv_sum P ComponentClass.twos

theorem componentBlocks_ee (P : List RootedClass × List PureClass) :
    ((componentBlocksEquiv.symm P).val.map ComponentClass.ee).sum = blockEE P := by
  simpa [blockEE] using componentBlocksEquiv_sum P ComponentClass.ee

theorem componentBlocks_oe (P : List RootedClass × List PureClass) :
    ((componentBlocksEquiv.symm P).val.map ComponentClass.oe).sum = blockOE P := by
  simpa [blockOE] using componentBlocksEquiv_sum P ComponentClass.oe

theorem componentBlocks_length (P : List RootedClass × List PureClass) :
    (componentBlocksEquiv.symm P).val.length = P.1.length + P.2.length := by
  rw [componentBlocksEquiv_symm_list]
  simp only [List.length_append, List.length_map]

/-- Independent label-1 and label-2 child blocks with exact original label counts. -/
def BlockForest (a b : ℕ) := {P : List RootedClass × List PureClass // blockOnes P = a ∧ blockTwos P = b}

noncomputable def componentForestBlocksEquiv (a b : ℕ) : ComponentForest a b ≃ BlockForest a b where
  toFun L := ⟨componentBlocksEquiv L.val, by
    have h1 : (((componentBlocksEquiv.symm (componentBlocksEquiv L.val)).val).map ComponentClass.ones).sum = a := by
      rw [componentBlocksEquiv.symm_apply_apply]
      exact L.property.1
    have h2 : (((componentBlocksEquiv.symm (componentBlocksEquiv L.val)).val).map ComponentClass.twos).sum = b := by
      rw [componentBlocksEquiv.symm_apply_apply]
      exact L.property.2
    rw [componentBlocks_ones] at h1
    rw [componentBlocks_twos] at h2
    exact ⟨h1, h2⟩⟩
  invFun P := ⟨componentBlocksEquiv.symm P.val, by
    rw [componentBlocks_ones, componentBlocks_twos]
    exact P.property⟩
  left_inv L := Subtype.ext (componentBlocksEquiv.symm_apply_apply L.val)
  right_inv P := Subtype.ext (componentBlocksEquiv.apply_symm_apply P.val)

/-- The original tree class is exactly the product of the two independent sorted child blocks. -/
noncomputable def weakTreeBlockEquiv (a b : ℕ) : WeakTree a b ≃ BlockForest a b :=
  (weakTreeForestEquiv a b).trans ((weakForestComponentEquiv a b).trans (componentForestBlocksEquiv a b))

instance (a b : ℕ) : Finite (BlockForest a b) := Finite.of_equiv (WeakTree a b) (weakTreeBlockEquiv a b)
noncomputable instance (a b : ℕ) : Fintype (BlockForest a b) := Fintype.ofFinite _
noncomputable instance (a b : ℕ) : DecidableEq (BlockForest a b) := Classical.decEq _

namespace ComponentForest

theorem graft_ee {a b : ℕ} (L : ComponentForest a b) :
    L.toWeakForest.graft.val.ee = (L.val.val.map ComponentClass.oe).sum +
      if Even L.val.val.length then 1 else 0 := by
  rw [WeakForest.graft_ee]
  change (∑ i : Fin L.val.val.length, (L.val.val.get i).oe) + _ = _
  rw [L.val.sum_get]
  rfl

theorem graft_oe {a b : ℕ} (L : ComponentForest a b) :
    L.toWeakForest.graft.val.oe = (L.val.val.map ComponentClass.ee).sum := by
  rw [WeakForest.graft_oe]
  change (∑ i : Fin L.val.val.length, (L.val.val.get i).ee) = _
  rw [L.val.sum_get]

end ComponentForest

namespace BlockForest

noncomputable def graft {a b : ℕ} (P : BlockForest a b) : WeakTree a b :=
  ((componentForestBlocksEquiv a b).symm P).toWeakForest.graft

noncomputable def ee {a b : ℕ} (P : BlockForest a b) : ℕ :=
  blockOE P.val + if Even (P.val.1.length + P.val.2.length) then 1 else 0
noncomputable def oe {a b : ℕ} (P : BlockForest a b) : ℕ := blockEE P.val

@[simp] theorem graft_ee {a b : ℕ} (P : BlockForest a b) : P.graft.val.ee = P.ee := by
  rw [graft, ComponentForest.graft_ee]
  change ((componentBlocksEquiv.symm P.val).val.map ComponentClass.oe).sum +
    (if Even (componentBlocksEquiv.symm P.val).val.length then 1 else 0) = _
  rw [componentBlocks_oe, componentBlocks_length]
  rfl

@[simp] theorem graft_oe {a b : ℕ} (P : BlockForest a b) : P.graft.val.oe = P.oe := by
  rw [graft, ComponentForest.graft_oe]
  change ((componentBlocksEquiv.symm P.val).val.map ComponentClass.ee).sum = _
  rw [componentBlocks_ee]
  rfl

/-- No counting assumption enters the weighted product-class transport. -/
theorem sum_graft {a b : ℕ} {M : Type*} [AddCommMonoid M] (w : WeakTree a b → M) :
    (∑ P : BlockForest a b, w P.graft) = ∑ T : WeakTree a b, w T :=
  (weakTreeBlockEquiv a b).symm.sum_comp w

end BlockForest

/-- Original QNat as an exact finite sum over the independent two-block product class. -/
theorem QNat_eq_block_sum (a b i : ℕ) :
    QNat a b i = ∑ P : BlockForest a b,
      if P.ee / 2 = i then Polynomial.monomial (P.oe / 2) 1 else 0 := by
  have hQ : QNat a b i = ∑ T : WeakTree a b,
      if T.val.sliceIndex = i then Polynomial.monomial T.val.tpower 1 else 0 := by
    simp only [QNat, sliceTrees, Finset.sum_filter]
  rw [hQ, ← BlockForest.sum_graft (fun T : WeakTree a b =>
    if T.val.sliceIndex = i then Polynomial.monomial T.val.tpower 1 else 0)]
  apply Finset.sum_congr rfl
  intro P _
  simp only [Tree.sliceIndex, Tree.tpower, P.graft_ee, P.graft_oe]

end Schett
