import Schett.TreeGraftRecovery
import Schett.TreePolynomial

/-!
Restriction of the proved tree/forest bijection to the original label multiset
{0,1^a,2^b}. Conditions refer to actual marked component trees and exact finite
label counts. No generating-function identity is assumed.
-/
namespace Schett

attribute [local instance] Classical.propDecidable
set_option backward.isDefEq.respectTransparency false

/-- Actual compatible ordered root forests for the original two-label class. -/
def WeakForest (a b : ℕ) :=
  {F : ForestOfSize (a + b + 1) //
    (∀ i : Fin F.val.1, (F.val.2.component i).2.1 = 1 ∨ (F.val.2.component i).2.1 = 2) ∧
    (∀ i : Fin F.val.1, (F.val.2.component i).2.2.labelCount 0 = 1) ∧
    (∑ i : Fin F.val.1,
      ((F.val.2.component i).2.2.labelCount 1 + if (F.val.2.component i).2.1 = 1 then 1 else 0)) = a ∧
    (∑ i : Fin F.val.1,
      ((F.val.2.component i).2.2.labelCount 2 + if (F.val.2.component i).2.1 = 2 then 1 else 0)) = b}

namespace WeakTree

noncomputable def deleteRoot {a b : ℕ} (T : WeakTree a b) : WeakForest a b := by
  refine ⟨T.val.deleteRoot, ?_, ?_, ?_, ?_⟩
  · intro i
    exact T.rootForest_flag_one_or_two i
  · intro i
    exact T.extractSubtree_labelCount_zero_rootChild (T.val.rootChildAt i).property
  · change (∑ i : Fin T.val.rootChildren.card,
      ((T.val.rootForest i).2.2.labelCount 1 + if (T.val.rootForest i).2.1 = 1 then 1 else 0)) = a
    rw [← T.val.labelCount_eq_rootForest_sum 1 (by decide)]
    exact T.property.2.1
  · change (∑ i : Fin T.val.rootChildren.card,
      ((T.val.rootForest i).2.2.labelCount 2 + if (T.val.rootForest i).2.1 = 2 then 1 else 0)) = b
    rw [← T.val.labelCount_eq_rootForest_sum 2 (by decide)]
    exact T.property.2.2

end WeakTree

namespace WeakForest

/-- Grafting respects the original multiset, including the unique zero root. -/
noncomputable def graft {a b : ℕ} (F : WeakForest a b) : WeakTree a b := by
  refine ⟨F.val.graft, ?_, ?_, ?_⟩
  · have hz := F.val.val.2.graft_labelCount_zero_shift (a + b + 1) F.val.property
    have hsum : (∑ i : Fin F.val.val.1,
        ((F.val.val.2.component i).2.2.labelCount 0 + if (F.val.val.2.component i).2.1 = 0 then 1 else 0)) =
          F.val.val.1 := by
      calc
        _ = ∑ _i : Fin F.val.val.1, (1 : ℕ) := by
          apply Finset.sum_congr rfl
          intro i _
          rw [F.property.2.1 i]
          rcases F.property.1 i with h1 | h2
          · simp [h1]
          · simp [h2]
        _ = _ := by simp
    rw [hsum] at hz
    change (F.val.val.2.graft (a + b + 1) F.val.property).labelCount 0 = 1
    omega
  · change (F.val.val.2.graft (a + b + 1) F.val.property).labelCount 1 = a
    rw [F.val.val.2.graft_labelCount _ _ 1 (by decide)]
    exact F.property.2.2.1
  · change (F.val.val.2.graft (a + b + 1) F.val.property).labelCount 2 = b
    rw [F.val.val.2.graft_labelCount _ _ 2 (by decide)]
    exact F.property.2.2.2

@[simp] theorem graft_deleteRoot {a b : ℕ} (T : WeakTree a b) : T.deleteRoot.graft = T := by
  apply Subtype.ext
  exact T.val.graft_rootDeletionForest

@[simp] theorem deleteRoot_graft {a b : ℕ} (F : WeakForest a b) : F.graft.deleteRoot = F := by
  apply Subtype.ext
  exact ForestOfSize.deleteRoot_graft F.val

end WeakForest

/-- The original finite tree class is genuinely bijective with its compatible ordered forest class. -/
noncomputable def weakTreeForestEquiv (a b : ℕ) : WeakTree a b ≃ WeakForest a b where
  toFun := WeakTree.deleteRoot
  invFun := WeakForest.graft
  left_inv := WeakForest.graft_deleteRoot
  right_inv := WeakForest.deleteRoot_graft

instance (a b : ℕ) : Finite (WeakForest a b) :=
  Finite.of_equiv (WeakTree a b) (weakTreeForestEquiv a b)

noncomputable instance (a b : ℕ) : Fintype (WeakForest a b) := Fintype.ofFinite _
noncomputable instance (a b : ℕ) : DecidableEq (WeakForest a b) := Classical.decEq _

namespace WeakForest

/-- Exact vertex-statistic transport, including the new root's arity contribution. -/
theorem graft_ee {a b : ℕ} (F : WeakForest a b) :
    F.graft.val.ee = (∑ i : Fin F.val.val.1, (F.val.val.2.component i).2.2.oe) +
      if Even F.val.val.1 then 1 else 0 :=
  F.val.val.2.graft_ee (a + b + 1) F.val.property

theorem graft_oe {a b : ℕ} (F : WeakForest a b) :
    F.graft.val.oe = ∑ i : Fin F.val.val.1, (F.val.val.2.component i).2.2.ee :=
  F.val.val.2.graft_oe (a + b + 1) F.val.property

/-- In a flag-2 component, restoring the original root forces every original label to be 2. -/
theorem flag_two_label_nonroot {a b : ℕ} (F : WeakForest a b) (i : Fin F.val.val.1)
    (hflag : (F.val.val.2.component i).2.1 = 2)
    (x : Address (F.val.val.2.component i).1)
    (hx : x ∈ (F.val.val.2.component i).2.2.nodes)
    (hne : x ≠ Address.root (F.val.val.2.component i).1) :
    (F.val.val.2.component i).2.2.label x = 2 := by
  have hle := F.val.val.2.root_compatible i x hx hne
  rw [hflag] at hle
  apply Fin.ext
  have hlt := ((F.val.val.2.component i).2.2.label x).isLt
  change 2 ≤ ((F.val.val.2.component i).2.2.label x).val at hle
  change ((F.val.val.2.component i).2.2.label x).val = 2
  omega

end WeakForest
namespace WeakForest

noncomputable def ee {a b : ℕ} (F : WeakForest a b) : ℕ :=
  (∑ i : Fin F.val.val.1, (F.val.val.2.component i).2.2.oe) +
    if Even F.val.val.1 then 1 else 0

noncomputable def oe {a b : ℕ} (F : WeakForest a b) : ℕ :=
  ∑ i : Fin F.val.val.1, (F.val.val.2.component i).2.2.ee

theorem graft_sliceIndex {a b : ℕ} (F : WeakForest a b) :
    F.graft.val.sliceIndex = F.ee / 2 := by
  unfold Tree.sliceIndex
  rw [F.graft_ee]
  rfl

theorem graft_tpower {a b : ℕ} (F : WeakForest a b) :
    F.graft.val.tpower = F.oe / 2 := by
  unfold Tree.tpower
  rw [F.graft_oe]
  rfl

/-- The proved finite equivalence transports arbitrary additive weights exactly. -/
theorem sum_graft {a b : ℕ} {M : Type*} [AddCommMonoid M] (f : WeakTree a b → M) :
    (∑ F : WeakForest a b, f F.graft) = ∑ T : WeakTree a b, f T :=
  (weakTreeForestEquiv a b).symm.sum_comp f

end WeakForest

/-- Original tree enumeration rewritten through the actual forest bijection and exact statistics. -/
theorem QNat_eq_forest_sum (a b i : ℕ) :
    QNat a b i = ∑ F : WeakForest a b,
      if F.ee / 2 = i then Polynomial.monomial (F.oe / 2) 1 else 0 := by
  have hQ : QNat a b i = ∑ T : WeakTree a b,
      if T.val.sliceIndex = i then Polynomial.monomial T.val.tpower 1 else 0 := by
    simp only [QNat, sliceTrees, Finset.sum_filter]
  rw [hQ, ← WeakForest.sum_graft (fun T : WeakTree a b =>
    if T.val.sliceIndex = i then Polynomial.monomial T.val.tpower 1 else 0)]
  apply Finset.sum_congr rfl
  intro F _
  rw [F.graft_sliceIndex, F.graft_tpower]

/-- Equal finite class cardinalities are a consequence of the constructed equivalence. -/
theorem weakTree_card_eq_weakForest (a b : ℕ) :
    Fintype.card (WeakTree a b) = Fintype.card (WeakForest a b) :=
  Fintype.card_congr (weakTreeForestEquiv a b)

end Schett
