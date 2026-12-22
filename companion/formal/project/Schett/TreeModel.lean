import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Powerset
import Mathlib.Algebra.Ring.Parity
import Lean.Elab.Tactic.Omega

/-!
# The original finite ordered-tree model
A vertex is its canonical child address. The root is empty, and the
children at every vertex are numbered from zero with no gaps. The
bounded address type is finite. Labels off the node set are fixed to
zero: they introduce no extra copies. This is a structural ordered-tree
representation, with no factorial weight or automorphism factor.
-/
namespace Schett

/-- A bounded canonical child address. -/
abbrev Address (n : ℕ) := Σ depth : Fin (n + 1), Fin depth.val → Fin n

namespace Address

def root (n : ℕ) : Address n := ⟨⟨0, by omega⟩, Fin.elim0⟩

/-- Immediate descent retaining the complete ordered prefix. -/
def IsChild {n : ℕ} (p c : Address n) : Prop :=
  ∃ h : c.1.val = p.1.val + 1,
    ∀ i : Fin p.1.val, c.2 ⟨i.val, by omega⟩ = p.2 i

def last {n : ℕ} (c : Address n) (h : 0 < c.1.val) : Fin n :=
  c.2 ⟨c.1.val - 1, by omega⟩

def SiblingLE {n : ℕ} (p c d : Address n) : Prop :=
  IsChild p c ∧ IsChild p d ∧
    ∀ (hc : 0 < c.1.val) (hd : 0 < d.1.val), last c hc ≤ last d hd

@[simp] theorem root_depth (n : ℕ) : (root n).1.val = 0 := rfl

theorem eq_root_of_depth_zero {n : ℕ} (v : Address n) (h : v.1.val = 0) :
    v = root n := by
  rcases v with ⟨⟨k, hk⟩, f⟩
  dsimp at h
  subst k
  congr
  exact Subsingleton.elim _ _

theorem child_depth_pos {n : ℕ} {p c : Address n} (h : IsChild p c) :
    0 < c.1.val := by
  rcases h with ⟨h, _⟩
  omega

/-- A prefix and a final position determine a child uniquely. -/
theorem child_unique {n : ℕ} {p c d : Address n}
    (hc : IsChild p c) (hd : IsChild p d)
    (he : last c (child_depth_pos hc) = last d (child_depth_pos hd)) : c = d := by
  rcases c with ⟨kc, fc⟩
  rcases d with ⟨kd, fd⟩
  have hdepth : kd = kc := Fin.ext (hd.1.trans hc.1.symm)
  cases hdepth
  have hf : fc = fd := by
    funext j
    by_cases hj : j.val < p.1.val
    · exact (hc.2 ⟨j.val, hj⟩).trans (hd.2 ⟨j.val, hj⟩).symm
    · have hjlast : j.val = kc.val - 1 := by
        have hk : kc.val = p.1.val + 1 := hc.1
        omega
      have hjEq : j = ⟨kc.val - 1, by have hk : kc.val = p.1.val + 1 := hc.1; omega⟩ := Fin.ext hjlast
      rw [hjEq]
      exact he
  cases hf
  rfl

end Address

/-- A finite plane tree, weak on edges and among siblings. -/
structure Tree (n : ℕ) where
  nodes : Finset (Address n)
  label : Address n → Fin 3
  root_mem : Address.root n ∈ nodes
  root_label : label (Address.root n) = 0
  inactive_zero : ∀ v, v ∉ nodes → label v = 0
  card_nodes : nodes.card = n
  prefix_closed : ∀ c ∈ nodes, 0 < c.1.val → ∃ p ∈ nodes, Address.IsChild p c
  siblings_no_gaps : ∀ p ∈ nodes, ∀ c ∈ nodes, ∀ hc : Address.IsChild p c,
    ∀ j : Fin n, j < Address.last c (Address.child_depth_pos hc) →
      ∃ d ∈ nodes, ∃ hd : Address.IsChild p d,
        Address.last d (Address.child_depth_pos hd) = j
  weak_edges : ∀ p ∈ nodes, ∀ c ∈ nodes, Address.IsChild p c → label p ≤ label c
  weak_siblings : ∀ p ∈ nodes, ∀ c ∈ nodes, ∀ d ∈ nodes,
    Address.SiblingLE p c d → label c ≤ label d

namespace Tree

@[ext] theorem ext {n : ℕ} {T U : Tree n}
    (hn : T.nodes = U.nodes) (hl : ∀ v ∈ T.nodes, T.label v = U.label v) : T = U := by
  have he : T.label = U.label := by
    funext v
    by_cases hv : v ∈ T.nodes
    · exact hl v hv
    · rw [T.inactive_zero v hv, U.inactive_zero v (by simpa [← hn] using hv)]
  cases T
  cases U
  cases hn
  cases he
  rfl

def code {n : ℕ} (T : Tree n) : Finset (Address n) × (Address n → Fin 3) :=
  (T.nodes, T.label)

/-- Structural equality prevents enumeration multiplicity. -/
theorem code_injective (n : ℕ) : Function.Injective (@code n) := by
  intro T U h
  apply ext (congrArg Prod.fst h)
  intro v _
  exact congrFun (congrArg Prod.snd h) v

instance (n : ℕ) : Finite (Tree n) := Finite.of_injective code (code_injective n)
noncomputable instance (n : ℕ) : Fintype (Tree n) := Fintype.ofFinite _
noncomputable instance (n : ℕ) : DecidableEq (Tree n) := Classical.decEq _

/-- An isomorphism preserves the root, labels, edges and ordered child positions. -/
structure OrderedIso {n : ℕ} (T U : Tree n) where
  equiv : T.nodes ≃ U.nodes
  root_eq : (equiv ⟨Address.root n, T.root_mem⟩).val = Address.root n
  child : ∀ p c : T.nodes, Address.IsChild p.val c.val →
    Address.IsChild (equiv p).val (equiv c).val
  child_position : ∀ (p c : T.nodes) (h : Address.IsChild p.val c.val),
    Address.last (equiv c).val (Address.child_depth_pos (child p c h)) =
      Address.last c.val (Address.child_depth_pos h)
  labels : ∀ v : T.nodes, U.label (equiv v).val = T.label v.val

/-- Ordered isomorphisms fix every canonical address. -/
theorem OrderedIso.address_eq {n : ℕ} {T U : Tree n} (f : OrderedIso T U)
    (v : T.nodes) : (f.equiv v).val = v.val := by
  have hgeneral : ∀ d, ∀ v : T.nodes, v.val.1.val = d →
      (f.equiv v).val = v.val := by
    intro d
    induction d using Nat.strong_induction_on with
    | h d ih =>
      intro v hv
      by_cases hz : v.val.1.val = 0
      · have hr : v.val = Address.root n := Address.eq_root_of_depth_zero v.val hz
        have hvroot : v = ⟨Address.root n, T.root_mem⟩ := Subtype.ext hr
        rw [hvroot, f.root_eq]
      · obtain ⟨p, hp, hpc⟩ := T.prefix_closed v.val v.property (by omega)
        let pv : T.nodes := ⟨p, hp⟩
        have hpd : p.1.val < d := by have hh := hpc.1; omega
        have hfix : (f.equiv pv).val = p := ih p.1.val hpd pv rfl
        have hfc : Address.IsChild p (f.equiv v).val := by
          simpa [hfix] using f.child pv v hpc
        exact Address.child_unique hfc hpc (f.child_position pv v hpc)
  exact hgeneral v.val.1.val v rfl

/-- Isomorphic ordered labelled trees are equal, so no automorphism quotient is needed. -/
theorem eq_of_orderedIso {n : ℕ} {T U : Tree n} (f : OrderedIso T U) : T = U := by
  have hn : T.nodes = U.nodes := by
    apply Finset.ext
    intro v
    constructor
    · intro hv
      have hm := (f.equiv ⟨v, hv⟩).property
      simpa [f.address_eq ⟨v, hv⟩] using hm
    · intro hv
      obtain ⟨w, hw⟩ := f.equiv.surjective ⟨v, hv⟩
      have he : w.val = v := by
        calc
          w.val = (f.equiv w).val := (f.address_eq w).symm
          _ = v := congrArg Subtype.val hw
      simpa [he] using w.property
  apply ext hn
  intro v hv
  have hl := f.labels ⟨v, hv⟩
  rw [f.address_eq ⟨v, hv⟩] at hl
  exact hl.symm

/-- Leaves have outdegree zero and are therefore included by `Even`. -/
noncomputable def outdegree {n : ℕ} (T : Tree n) (v : Address n) : ℕ := by
  classical
  exact (T.nodes.filter (Address.IsChild v)).card

/-- Outdegree zero is exactly the usual leaf condition. -/
theorem outdegree_eq_zero_iff {n : ℕ} (T : Tree n) (v : Address n) :
    T.outdegree v = 0 ↔ ∀ c ∈ T.nodes, ¬ Address.IsChild v c := by
  classical
  simp [outdegree, Finset.filter_eq_empty_iff]

/-- Leaves satisfy the even-outdegree condition in both depth classes. -/
theorem even_outdegree_of_leaf {n : ℕ} (T : Tree n) (v : Address n)
    (h : ∀ c ∈ T.nodes, ¬ Address.IsChild v c) : Even (T.outdegree v) := by
  rw [(T.outdegree_eq_zero_iff v).mpr h]
  exact ⟨0, rfl⟩

noncomputable def ee {n : ℕ} (T : Tree n) : ℕ := by
  classical
  exact (T.nodes.filter fun v => Even v.1.val ∧ Even (T.outdegree v)).card

noncomputable def oe {n : ℕ} (T : Tree n) : ℕ := by
  classical
  exact (T.nodes.filter fun v => Odd v.1.val ∧ Even (T.outdegree v)).card

noncomputable def labelCount {n : ℕ} (T : Tree n) (k : Fin 3) : ℕ := by
  classical
  exact (T.nodes.filter fun v => T.label v = k).card

noncomputable def sliceIndex {n : ℕ} (T : Tree n) : ℕ := T.ee / 2
noncomputable def tpower {n : ℕ} (T : Tree n) : ℕ := T.oe / 2

theorem ee_le {n : ℕ} (T : Tree n) : T.ee ≤ n := by
  classical
  exact (Finset.card_filter_le _ _).trans_eq T.card_nodes

theorem oe_le {n : ℕ} (T : Tree n) : T.oe ≤ n := by
  classical
  exact (Finset.card_filter_le _ _).trans_eq T.card_nodes

/-- The two parity classes of even-outdegree vertices are disjoint. -/
theorem ee_add_oe_le {n : ℕ} (T : Tree n) : T.ee + T.oe ≤ n := by
  classical
  let E := T.nodes.filter fun v => Even v.1.val ∧ Even (T.outdegree v)
  let O := T.nodes.filter fun v => Odd v.1.val ∧ Even (T.outdegree v)
  have hd : Disjoint E O := by
    apply Finset.disjoint_left.mpr
    intro v hvE hvO
    exact (Nat.not_odd_iff_even.mpr (Finset.mem_filter.mp hvE).2.1)
      (Finset.mem_filter.mp hvO).2.1
  change E.card + O.card ≤ n
  rw [← Finset.card_union_of_disjoint hd]
  apply (Finset.card_le_card (show E ∪ O ⊆ T.nodes from ?_)).trans_eq T.card_nodes
  intro v hv
  rcases Finset.mem_union.mp hv with hv | hv
  · exact (Finset.mem_filter.mp hv).1
  · exact (Finset.mem_filter.mp hv).1

theorem sliceIndex_add_tpower_le {n : ℕ} (T : Tree n) :
    T.sliceIndex + T.tpower ≤ n / 2 := by
  have h := T.ee_add_oe_le
  unfold sliceIndex tpower
  omega

theorem sliceIndex_le {n : ℕ} (T : Tree n) : T.sliceIndex ≤ n / 2 :=
  Nat.div_le_div_right T.ee_le

theorem tpower_le {n : ℕ} (T : Tree n) : T.tpower ≤ n / 2 :=
  Nat.div_le_div_right T.oe_le

end Tree

/-- Exactly the multiset `{0,1^a,2^b}`. -/
def WeakTree (a b : ℕ) :=
  {T : Tree (a + b + 1) // T.labelCount 0 = 1 ∧ T.labelCount 1 = a ∧ T.labelCount 2 = b}

instance (a b : ℕ) : Finite (WeakTree a b) := by
  unfold WeakTree
  infer_instance

noncomputable instance (a b : ℕ) : Fintype (WeakTree a b) := Fintype.ofFinite _
noncomputable instance (a b : ℕ) : DecidableEq (WeakTree a b) := Classical.decEq _

end Schett
