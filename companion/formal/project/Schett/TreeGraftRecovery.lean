import Schett.TreeGraft

/-!
Recovery and exact statistics for grafting actual finite trees. The recovery
statements are proved from canonical address operations, without assuming a
forest bijection or any generating-function identity.
-/
namespace Schett

attribute [local instance] Classical.propDecidable
set_option backward.isDefEq.respectTransparency false

namespace OrderedForest

noncomputable def graftRoot {k : ℕ} (F : OrderedForest k) (n : ℕ)
    (hn : F.totalSize = n) (i : Fin k) : Address n :=
  F.graftAddress n hn i (Address.root (F.component i).1)

@[simp] theorem graftRoot_depth {k : ℕ} (F : OrderedForest k) (n : ℕ)
    (hn : F.totalSize = n) (i : Fin k) : (F.graftRoot n hn i).1.val = 1 := rfl

theorem graftRoot_mem {k : ℕ} (F : OrderedForest k) (n : ℕ)
    (hn : F.totalSize = n) (i : Fin k) : F.graftRoot n hn i ∈ (F.graft n hn).nodes :=
  F.graftAddress_mem n hn i _ (F.component i).2.2.root_mem

theorem graftRoot_child {k : ℕ} (F : OrderedForest k) (n : ℕ)
    (hn : F.totalSize = n) (i : Fin k) : Address.IsChild (Address.root n) (F.graftRoot n hn i) :=
  (F.isChild_root_graftAddress_iff n hn i _).mpr rfl

theorem graftRoot_injective {k : ℕ} (F : OrderedForest k) (n : ℕ)
    (hn : F.totalSize = n) : Function.Injective (F.graftRoot n hn) := by
  intro i j he
  exact F.graftAddress_index_eq_of_eq n hn i j _ _ he

@[simp] theorem graftRoot_index {k : ℕ} (F : OrderedForest k) (n : ℕ)
    (hn : F.totalSize = n) (i : Fin k) : Address.childIndex (F.graftRoot n hn i) = i.val := by
  rw [Address.childIndex_eq_last _ (by rw [F.graftRoot_depth n hn i]; omega)]
  exact F.graftAddress_root_last n hn i

theorem graft_rootChildren {k : ℕ} (F : OrderedForest k) (n : ℕ) (hn : F.totalSize = n) :
    (F.graft n hn).rootChildren = Finset.univ.image (F.graftRoot n hn) := by
  ext x
  rw [Tree.mem_rootChildren]
  constructor
  · rintro ⟨hx, hc⟩
    have hne : x ≠ Address.root n := by
      intro he
      have hd := Address.child_depth_pos hc
      rw [he, Address.root_depth] at hd
      omega
    obtain ⟨⟨i, y, hy⟩, rfl⟩ := ((F.mem_graftNodes n hn x).mp hx).resolve_left hne
    have hr := (F.isChild_root_graftAddress_iff n hn i y).mp hc
    exact Finset.mem_image.mpr ⟨i, Finset.mem_univ i, by subst y; rfl⟩
  · intro hx
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
    exact ⟨F.graftRoot_mem n hn i, F.graftRoot_child n hn i⟩

@[simp] theorem graft_rootChildren_card {k : ℕ} (F : OrderedForest k) (n : ℕ)
    (hn : F.totalSize = n) : (F.graft n hn).rootChildren.card = k := by
  rw [F.graft_rootChildren n hn,
    Finset.card_image_of_injective _ (F.graftRoot_injective n hn), Finset.card_univ, Fintype.card_fin]

/-- A component block is determined exactly by its leading child position. -/
theorem graftRoot_isPrefix_iff {k : ℕ} (F : OrderedForest k) (n : ℕ)
    (hn : F.totalSize = n) (i j : Fin k) (y : Address (F.component j).1) :
    Address.IsPrefix (F.graftRoot n hn i) (F.graftAddress n hn j y) ↔ i = j := by
  constructor
  · intro h
    apply Fin.ext
    have he := congrArg Fin.val (h.2 ⟨0, by rw [F.graftRoot_depth n hn i]; omega⟩)
    change ((F.graftAddress n hn j y).2 ⟨0, _⟩).val =
      ((F.graftAddress n hn i (Address.root _)).2 ⟨0, _⟩).val at he
    simpa only [F.graftAddress_head n hn] using he.symm
  · intro he
    subst j
    refine ⟨by simp only [graftRoot_depth, graftAddress_depth]; omega, ?_⟩
    intro t
    have ht : t.val = 0 := by have hh : t.val < 1 := t.isLt; omega
    apply Fin.ext
    have hleft : ((F.graftAddress n hn i y).2 ⟨t.val, by
        change t.val < y.1.val + 1
        omega⟩).val = i.val := by
      have he : (⟨t.val, by
          change t.val < y.1.val + 1
          omega⟩ : Fin (F.graftAddress n hn i y).1.val) = ⟨0, by
          change 0 < y.1.val + 1
          omega⟩ := Fin.ext ht
      rw [he]
      exact F.graftAddress_head n hn i y
    have hright : ((F.graftRoot n hn i).2 t).val = i.val := by
      have he : t = ⟨0, by rw [F.graftRoot_depth n hn i]; omega⟩ := Fin.ext ht
      rw [he]
      exact F.graftAddress_head n hn i (Address.root _)
    exact hleft.trans hright.symm

/-- The entire descendant set is exactly the image of one original component. -/
theorem graft_subtreeNodes {k : ℕ} (F : OrderedForest k) (n : ℕ)
    (hn : F.totalSize = n) (i : Fin k) :
    (F.graft n hn).subtreeNodes (F.graftRoot n hn i) =
      (F.component i).2.2.nodes.image (F.graftAddress n hn i) := by
  ext x
  rw [Tree.mem_subtreeNodes]
  constructor
  · rintro ⟨hx, hprefix⟩
    rcases (F.mem_graftNodes n hn x).mp hx with rfl | ⟨⟨j, y, hy⟩, rfl⟩
    · have hh := hprefix.1
      rw [F.graftRoot_depth n hn i, Address.root_depth] at hh
      omega
    · have hij := (F.graftRoot_isPrefix_iff n hn i j y).mp hprefix
      subst j
      exact Finset.mem_image.mpr ⟨y, hy, rfl⟩
  · intro hx
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx
    exact ⟨F.graftAddress_mem n hn i y hy, (F.graftRoot_isPrefix_iff n hn i i y).mpr rfl⟩

@[simp] theorem graft_subtreeNodes_card {k : ℕ} (F : OrderedForest k) (n : ℕ)
    (hn : F.totalSize = n) (i : Fin k) :
    ((F.graft n hn).subtreeNodes (F.graftRoot n hn i)).card = (F.component i).1 := by
  rw [F.graft_subtreeNodes n hn i,
    Finset.card_image_of_injective _ (F.graftAddress_injective n hn i), (F.component i).2.2.card_nodes]

/-- Each occupied component vertex retains its exact number of children after grafting. -/
theorem graft_outdegree {k : ℕ} (F : OrderedForest k) (n : ℕ)
    (hn : F.totalSize = n) (i : Fin k) (x : Address (F.component i).1)
    (hx : x ∈ (F.component i).2.2.nodes) :
    (F.graft n hn).outdegree (F.graftAddress n hn i x) = (F.component i).2.2.outdegree x := by
  have hsets : (F.graft n hn).nodes.filter (Address.IsChild (F.graftAddress n hn i x)) =
      ((F.component i).2.2.nodes.filter (Address.IsChild x)).image (F.graftAddress n hn i) := by
    ext y
    simp only [Finset.mem_filter, Finset.mem_image]
    constructor
    · rintro ⟨hy, hxy⟩
      have hyne : y ≠ Address.root n := by
        intro he
        have hh := Address.child_depth_pos hxy
        rw [he, Address.root_depth] at hh
        omega
      obtain ⟨⟨j, z, hz⟩, rfl⟩ := ((F.mem_graftNodes n hn y).mp hy).resolve_left hyne
      have hij := F.graftAddress_index_eq_of_child n hn i j x z hxy
      subst j
      exact ⟨z, ⟨hz, (F.graftAddress_isChild_iff n hn i x z).mp hxy⟩, rfl⟩
    · rintro ⟨z, ⟨hz, hxz⟩, rfl⟩
      exact ⟨F.graftAddress_mem n hn i z hz, (F.graftAddress_isChild_iff n hn i x z).mpr hxz⟩
  unfold Tree.outdegree
  rw [hsets, Finset.card_image_of_injective _ (F.graftAddress_injective n hn i)]

@[simp] theorem graft_root_outdegree {k : ℕ} (F : OrderedForest k) (n : ℕ)
    (hn : F.totalSize = n) : (F.graft n hn).outdegree (Address.root n) = k :=
  F.graft_rootChildren_card n hn

end OrderedForest
namespace Address

/-- Equality of canonical coordinates across two finite ambient bounds. -/
def CoordinateEq {m n : ℕ} (x : Address m) (y : Address n) : Prop :=
  x.1.val = y.1.val ∧ ∀ (i : Fin x.1.val) (j : Fin y.1.val), i.val = j.val →
    (x.2 i).val = (y.2 j).val

theorem CoordinateEq.refl {m : ℕ} (x : Address m) : CoordinateEq x x := by
  refine ⟨rfl, ?_⟩
  intro i j hij
  have he : i = j := Fin.ext hij
  rw [he]

theorem CoordinateEq.symm {m n : ℕ} {x : Address m} {y : Address n}
    (h : CoordinateEq x y) : CoordinateEq y x :=
  ⟨h.1.symm, fun i j hij => (h.2 j i hij.symm).symm⟩

theorem CoordinateEq.trans {l m n : ℕ} {x : Address l} {y : Address m} {z : Address n}
    (hxy : CoordinateEq x y) (hyz : CoordinateEq y z) : CoordinateEq x z := by
  refine ⟨hxy.1.trans hyz.1, ?_⟩
  intro i k hik
  let j : Fin y.1.val := ⟨i.val, by have hi := i.isLt; have hd := hxy.1; omega⟩
  exact (hxy.2 i j rfl).trans (hyz.2 j k hik)

theorem CoordinateEq.eq {m : ℕ} {x y : Address m} (h : CoordinateEq x y) : x = y :=
  ext_coordinates h.1 h.2

end Address

namespace Tree

/-- Coordinate matching proves heterogeneous equality once the actual node counts agree. -/
theorem heq_of_coordinateEq {m n : ℕ} (T : Tree m) (U : Tree n) (hsize : m = n)
    (hnodes : ∀ x : Address m, x ∈ T.nodes ↔
      ∃ y ∈ U.nodes, Address.CoordinateEq x y)
    (hlabels : ∀ x ∈ T.nodes, ∀ y ∈ U.nodes,
      Address.CoordinateEq x y → T.label x = U.label y) : HEq T U := by
  cases hsize
  apply heq_of_eq
  apply Tree.ext
  · ext x
    rw [hnodes x]
    constructor
    · rintro ⟨y, hy, he⟩
      exact he.eq.symm ▸ hy
    · intro hx
      exact ⟨x, hx, Address.CoordinateEq.refl x⟩
  · intro x hx
    have hux : x ∈ U.nodes := by
      obtain ⟨y, hy, he⟩ := (hnodes x).mp hx
      exact he.eq.symm ▸ hy
    exact hlabels x hx x hux (Address.CoordinateEq.refl x)

end Tree

namespace MarkedTree

theorem eq_of_parts (A B : MarkedTree) (hsize : A.1 = B.1)
    (hflag : A.2.1 = B.2.1) (htree : HEq A.2.2 B.2.2) : A = B := by
  rcases A with ⟨m, a, T⟩
  rcases B with ⟨n, b, U⟩
  dsimp at hsize hflag htree
  cases hsize
  cases hflag
  have he : T = U := eq_of_heq htree
  cases he
  rfl

end MarkedTree

namespace OrderedForest

noncomputable def graftSubtreeNode {k : ℕ} (F : OrderedForest k) (n : ℕ)
    (hn : F.totalSize = n) (i : Fin k) (x : ↥(F.component i).2.2.nodes) :
    ↥((F.graft n hn).subtreeNodes (F.graftRoot n hn i)) :=
  ⟨F.graftAddress n hn i x.val, by
    rw [F.graft_subtreeNodes n hn i]
    exact Finset.mem_image.mpr ⟨x.val, x.property, rfl⟩⟩

theorem graft_subtreeAddress_coordinateEq {k : ℕ} (F : OrderedForest k) (n : ℕ)
    (hn : F.totalSize = n) (i : Fin k) (x : ↥(F.component i).2.2.nodes) :
    Address.CoordinateEq
      ((F.graft n hn).subtreeAddress (F.graftRoot n hn i) (F.graftSubtreeNode n hn i x)) x.val := by
  refine ⟨?_, ?_⟩
  · change (x.val.1.val + 1) - 1 = x.val.1.val
    omega
  · intro s t hst
    let G := F.graft n hn
    let p := F.graftRoot n hn i
    let v := F.graftSubtreeNode n hn i x
    have htp : p.1.val ≤ t.val + 1 := by change 1 ≤ t.val + 1; omega
    have htbound : t.val + 1 < v.val.1.val := by
      change t.val + 1 < x.val.1.val + 1
      exact Nat.add_lt_add_right t.isLt 1
    have hstrip := G.subtreeAddress_coordinate p v ⟨t.val + 1, htbound⟩ htp
    have hsEq : s = ⟨(t.val + 1) - p.1.val, by
        change (t.val + 1) - 1 < (x.val.1.val + 1) - 1
        have ht := t.isLt
        omega⟩ := Fin.ext (by change s.val = (t.val + 1) - 1; omega)
    rw [hsEq]
    exact hstrip.trans (F.graftAddress_tail n hn i x.val t)

theorem graft_extract_label {k : ℕ} (F : OrderedForest k) (n : ℕ)
    (hn : F.totalSize = n) (i : Fin k) (x : ↥(F.component i).2.2.nodes) :
    ((F.graft n hn).extractSubtree (F.graftRoot n hn i) (F.graftRoot_mem n hn i)).label
      ((F.graft n hn).subtreeAddress _ (F.graftSubtreeNode n hn i x)) =
        (F.component i).2.2.label x.val := by
  by_cases hxroot : x.val = Address.root (F.component i).1
  · have hvroot : (F.graftSubtreeNode n hn i x).val = F.graftRoot n hn i :=
      congrArg (F.graftAddress n hn i) hxroot
    rw [((F.graft n hn).subtreeAddress_eq_root_iff _ (F.graftRoot_mem n hn i) _).mpr hvroot]
    rw [Tree.root_label, hxroot, Tree.root_label]
  · have hvnr : (F.graftSubtreeNode n hn i x).val ≠ F.graftRoot n hn i :=
      fun he => hxroot (F.graftAddress_injective n hn i he)
    rw [(F.graft n hn).extractSubtree_label_nonroot _ (F.graftRoot_mem n hn i) _ hvnr]
    change F.graftLabel n hn (F.nodeAddress n hn ⟨i, x⟩) = _
    rw [F.graftLabel_node n hn ⟨i, x⟩, F.restoredLabel_nonroot i x.val hxroot]

/-- Actual extracted component at a known root-child position, retaining its original flag. -/
noncomputable def recoveredComponent {k : ℕ} (F : OrderedForest k) (n : ℕ)
    (hn : F.totalSize = n) (i : Fin k) : MarkedTree :=
  ⟨((F.graft n hn).subtreeNodes (F.graftRoot n hn i)).card,
    (F.graft n hn).extractSubtreeMarked (F.graftRoot n hn i) (F.graftRoot_mem n hn i)⟩

/-- Grafting followed by actual subtree extraction restores each marked component exactly. -/
theorem recoveredComponent_eq {k : ℕ} (F : OrderedForest k) (n : ℕ)
    (hn : F.totalSize = n) (i : Fin k) : F.recoveredComponent n hn i = F.component i := by
  apply MarkedTree.eq_of_parts _ _ (F.graft_subtreeNodes_card n hn i)
  · change F.graftLabel n hn (F.nodeAddress n hn
      ⟨i, ⟨Address.root _, (F.component i).2.2.root_mem⟩⟩) = (F.component i).2.1
    rw [F.graftLabel_node, F.restoredLabel_root]
  · apply Tree.heq_of_coordinateEq _ _ (F.graft_subtreeNodes_card n hn i)
    · intro y
      change y ∈ (F.graft n hn).subtreeImageNodes (F.graftRoot n hn i) ↔ _
      constructor
      · intro hy
        obtain ⟨⟨v, hv⟩, rfl⟩ := ((F.graft n hn).mem_subtreeImageNodes _ y).mp hy
        rw [F.graft_subtreeNodes n hn i] at hv
        obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hv
        exact ⟨x, hx, F.graft_subtreeAddress_coordinateEq n hn i ⟨x, hx⟩⟩
      · rintro ⟨x, hx, he⟩
        have hsame := (F.graft_subtreeAddress_coordinateEq n hn i ⟨x, hx⟩).trans he.symm
        have hyeq := hsame.eq
        exact hyeq ▸ ((F.graft n hn).mem_subtreeImageNodes _ _).mpr
          ⟨F.graftSubtreeNode n hn i ⟨x, hx⟩, rfl⟩
    · intro y hy x hx he
      change y ∈ (F.graft n hn).subtreeImageNodes (F.graftRoot n hn i) at hy
      obtain ⟨⟨v, hv⟩, rfl⟩ := ((F.graft n hn).mem_subtreeImageNodes _ y).mp hy
      rw [F.graft_subtreeNodes n hn i] at hv
      obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hv
      have hzx := ((F.graft_subtreeAddress_coordinateEq n hn i ⟨z, hz⟩).symm.trans he).eq
      change ((F.graft n hn).extractSubtree (F.graftRoot n hn i) (F.graftRoot_mem n hn i)).label
        ((F.graft n hn).subtreeAddress _ (F.graftSubtreeNode n hn i ⟨z, hz⟩)) = _
      rw [F.graft_extract_label n hn i ⟨z, hz⟩, hzx]

end OrderedForest

namespace OrderedForest

/-- Canonical root-child order in the graft is exactly the input component order. -/
theorem rootChildAt_graft {k : ℕ} (F : OrderedForest k) (n : ℕ)
    (hn : F.totalSize = n) (i : Fin k) :
    ((F.graft n hn).rootChildAt ⟨i.val, by rw [F.graft_rootChildren_card n hn]; exact i.isLt⟩).val =
      F.graftRoot n hn i := by
  let j : Fin (F.graft n hn).rootChildren.card :=
    ⟨i.val, by rw [F.graft_rootChildren_card n hn]; exact i.isLt⟩
  have hp : F.graftRoot n hn i ∈ (F.graft n hn).rootChildren :=
    ((F.graft n hn).mem_rootChildren _).mpr ⟨F.graftRoot_mem n hn i, F.graftRoot_child n hn i⟩
  have he : (F.graft n hn).rootChildAt j = ⟨F.graftRoot n hn i, hp⟩ := by
    apply (F.graft n hn).rootChild_index_injective
    change Address.childIndex ((F.graft n hn).rootChildAt j).val = Address.childIndex (F.graftRoot n hn i)
    rw [(F.graft n hn).rootChildAt_index j, F.graftRoot_index n hn i]
  exact congrArg Subtype.val he

/-- The actual canonical root-deletion tuple of a graft is the original tuple. -/
theorem rootForest_graft {k : ℕ} (F : OrderedForest k) (n : ℕ)
    (hn : F.totalSize = n) (i : Fin k) :
    (F.graft n hn).rootForest ⟨i.val, by rw [F.graft_rootChildren_card n hn]; exact i.isLt⟩ =
      F.component i := by
  have hp := F.rootChildAt_graft n hn i
  let G := F.graft n hn
  let j : Fin G.rootChildren.card := ⟨i.val, by rw [F.graft_rootChildren_card n hn]; exact i.isLt⟩
  have he : (⟨(G.rootChildAt j).val, ((G.mem_rootChildren _).mp (G.rootChildAt j).property).1⟩ : ↥G.nodes) =
      ⟨F.graftRoot n hn i, F.graftRoot_mem n hn i⟩ := Subtype.ext hp
  have hmarked := congrArg (fun p : ↥G.nodes =>
    (⟨(G.subtreeNodes p.val).card, G.extractSubtreeMarked p.val p.property⟩ : MarkedTree)) he
  exact hmarked.trans (F.recoveredComponent_eq n hn i)

theorem heq_of_components {k l : ℕ} (F : OrderedForest k) (G : OrderedForest l)
    (hsize : k = l)
    (hcomp : ∀ (i : Fin k) (j : Fin l), i.val = j.val → F.component i = G.component j) : HEq F G := by
  cases hsize
  have hc : F.component = G.component := funext fun i => hcomp i i rfl
  cases F
  cases G
  dsimp at hc
  cases hc
  rfl

/-- Both the arity and every marked component are recovered, as an equality of dependent tuples. -/
theorem rootDeletionForest_graft {k : ℕ} (F : OrderedForest k) (n : ℕ)
    (hn : F.totalSize = n) :
    (⟨(F.graft n hn).rootChildren.card, (F.graft n hn).rootDeletionForest⟩ : Σ l, OrderedForest l) =
      ⟨k, F⟩ := by
  apply Sigma.ext (F.graft_rootChildren_card n hn)
  apply heq_of_components _ _ (F.graft_rootChildren_card n hn)
  intro j i hji
  change (F.graft n hn).rootForest j = F.component i
  have hj : j = ⟨i.val, by rw [F.graft_rootChildren_card n hn]; exact i.isLt⟩ := Fin.ext hji
  rw [hj, F.rootForest_graft n hn i]

/-- Exact transport of every sum over the canonical recovered component tuple. -/
theorem sum_rootForest_graft {k : ℕ} (F : OrderedForest k) (n : ℕ)
    (hn : F.totalSize = n) (f : MarkedTree → ℕ) :
    (∑ j : Fin (F.graft n hn).rootChildren.card, f ((F.graft n hn).rootForest j)) =
      ∑ i : Fin k, f (F.component i) := by
  let e : Fin k ≃ Fin (F.graft n hn).rootChildren.card :=
    finCongr (F.graft_rootChildren_card n hn).symm
  rw [← e.sum_comp (fun j => f ((F.graft n hn).rootForest j))]
  apply Finset.sum_congr rfl
  intro i _
  have he : e i = ⟨i.val, by rw [F.graft_rootChildren_card n hn]; exact i.isLt⟩ := Fin.ext rfl
  rw [he, F.rootForest_graft n hn i]

/-- Odd-depth/even-outdegree vertices become even-depth/even-outdegree vertices in components. -/
theorem graft_oe {k : ℕ} (F : OrderedForest k) (n : ℕ) (hn : F.totalSize = n) :
    (F.graft n hn).oe = ∑ i : Fin k, (F.component i).2.2.ee := by
  rw [(F.graft n hn).oe_eq_rootForest_ee_sum,
    F.sum_rootForest_graft n hn (fun C => C.2.2.ee)]

/-- The fresh root contributes precisely its even-arity indicator. -/
theorem graft_ee {k : ℕ} (F : OrderedForest k) (n : ℕ) (hn : F.totalSize = n) :
    (F.graft n hn).ee = (∑ i : Fin k, (F.component i).2.2.oe) + if Even k then 1 else 0 := by
  rw [(F.graft n hn).ee_eq_rootForest_oe_sum,
    F.sum_rootForest_graft n hn (fun C => C.2.2.oe), F.graft_root_outdegree n hn]

/-- Restoring each marked root gives the exact nonzero-label count. -/
theorem graft_labelCount {k : ℕ} (F : OrderedForest k) (n : ℕ) (hn : F.totalSize = n)
    (a : Fin 3) (ha : a ≠ 0) :
    (F.graft n hn).labelCount a = ∑ i : Fin k,
      ((F.component i).2.2.labelCount a + if (F.component i).2.1 = a then 1 else 0) := by
  rw [(F.graft n hn).labelCount_eq_rootForest_sum a ha,
    F.sum_rootForest_graft n hn (fun C => C.2.2.labelCount a + if C.2.1 = a then 1 else 0)]

end OrderedForest

/-- All genuinely compatible marked ordered forests with a fixed total tree size. -/
abbrev ForestOfSize (n : ℕ) := {F : Σ k, OrderedForest k // F.2.totalSize = n}

namespace Tree

noncomputable def deleteRoot {n : ℕ} (T : Tree n) : ForestOfSize n :=
  ⟨⟨T.rootChildren.card, T.rootDeletionForest⟩, T.rootDeletionForest_totalSize⟩

end Tree

namespace ForestOfSize

noncomputable def graft {n : ℕ} (F : ForestOfSize n) : Tree n :=
  F.val.2.graft n F.property

@[simp] theorem graft_deleteRoot {n : ℕ} (T : Tree n) : T.deleteRoot.graft = T :=
  T.graft_rootDeletionForest

@[simp] theorem deleteRoot_graft {n : ℕ} (F : ForestOfSize n) : F.graft.deleteRoot = F := by
  apply Subtype.ext
  exact F.val.2.rootDeletionForest_graft n F.property

end ForestOfSize

/-- A proved bijection between actual finite plane trees and their compatible marked root forests. -/
noncomputable def treeForestEquiv (n : ℕ) : Tree n ≃ ForestOfSize n where
  toFun := Tree.deleteRoot
  invFun := ForestOfSize.graft
  left_inv := ForestOfSize.graft_deleteRoot
  right_inv := ForestOfSize.deleteRoot_graft

namespace Tree

/-- Resetting one root in each component accounts exactly for every zero label. -/
theorem labelCount_zero_rootForest_shift {n : ℕ} (T : Tree n) :
    T.labelCount 0 + T.rootChildren.card =
      (∑ j : Fin T.rootChildren.card,
        ((T.rootForest j).2.2.labelCount 0 + if (T.rootForest j).2.1 = 0 then 1 else 0)) + 1 := by
  have hcard := T.filter_nodes_card_eq_rootForest (fun v => T.label v = 0)
  have hleft : T.labelCount 0 = (T.nodes.filter fun v => T.label v = 0).card := by
    unfold labelCount
    apply congrArg Finset.card
    ext v
    simp only [Finset.mem_filter]
  rw [← hleft] at hcard
  have hroot : (if T.label (Address.root n) = 0 then 1 else 0 : ℕ) = 1 := by
    simp [T.root_label]
  rw [hroot] at hcard
  have hsum : (∑ j : Fin T.rootChildren.card,
      ((T.rootForest j).2.2.labelCount 0 + if (T.rootForest j).2.1 = 0 then 1 else 0)) =
      (∑ j : Fin T.rootChildren.card,
        ((T.subtreeNodes (T.rootChildAt j).val).filter fun v => T.label v = 0).card) +
          T.rootChildren.card := by
    calc
      _ = ∑ j : Fin T.rootChildren.card,
          (((T.subtreeNodes (T.rootChildAt j).val).filter fun v => T.label v = 0).card + 1) := by
        apply Finset.sum_congr rfl
        intro j _
        have h := T.extractSubtree_labelCount_shift (T.rootChildAt j).val
          ((T.mem_rootChildren _).mp (T.rootChildAt j).property).1 0
        change (T.extractSubtree _ ((T.mem_rootChildren _).mp (T.rootChildAt j).property).1).labelCount 0 +
          (if T.label (T.rootChildAt j).val = 0 then 1 else 0) = _
        simpa [subtreeLabelCount] using h
      _ = _ := by simp [Finset.sum_add_distrib]
  omega

end Tree

namespace OrderedForest

theorem graft_labelCount_zero_shift {k : ℕ} (F : OrderedForest k) (n : ℕ)
    (hn : F.totalSize = n) :
    (F.graft n hn).labelCount 0 + k =
      (∑ i : Fin k,
        ((F.component i).2.2.labelCount 0 + if (F.component i).2.1 = 0 then 1 else 0)) + 1 := by
  have h := (F.graft n hn).labelCount_zero_rootForest_shift
  rw [F.sum_rootForest_graft n hn (fun C => C.2.2.labelCount 0 + if C.2.1 = 0 then 1 else 0)] at h
  rw [F.graft_rootChildren_card n hn] at h
  exact h

end OrderedForest

end Schett
