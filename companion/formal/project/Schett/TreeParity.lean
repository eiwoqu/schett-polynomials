import Schett.TreeModel
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

/-! Exact rooted-tree edge count and the sharp support bound. -/
namespace Schett

attribute [local instance] Classical.propDecidable

namespace Address

theorem parent_unique {n : ℕ} {p q c : Address n}
    (hp : IsChild p c) (hq : IsChild q c) : p = q := by
  rcases p with ⟨kp, fp⟩
  rcases q with ⟨kq, fq⟩
  have hdepth : kq = kp := Fin.ext (by
    have h1 : c.1.val = kp.val + 1 := hp.1
    have h2 : c.1.val = kq.val + 1 := hq.1
    omega)
  cases hdepth
  have hf : fp = fq := by
    funext j
    exact (hp.2 j).symm.trans (hq.2 j)
  cases hf
  rfl

end Address

namespace Tree

/-- Each nonroot vertex has exactly one parent, and the root has none. -/
theorem parent_count {n : ℕ} (T : Tree n) (c : Address n) (hc : c ∈ T.nodes) :
    (T.nodes.filter fun p => Address.IsChild p c).card =
      if c.1.val = 0 then 0 else 1 := by
  classical
  split_ifs with hz
  · apply Finset.card_eq_zero.mpr
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro p hp
    have hpos := Address.child_depth_pos (Finset.mem_filter.mp hp).2
    omega
  · apply Finset.card_eq_one_iff_existsUnique.mpr
    obtain ⟨p, hp, hpc⟩ := T.prefix_closed c hc (by omega)
    refine ⟨p, Finset.mem_filter.mpr ⟨hp, hpc⟩, ?_⟩
    intro q hq
    exact Address.parent_unique (Finset.mem_filter.mp hq).2 hpc

/-- The sum of all outdegrees equals the number of nonroot vertices. -/
theorem sum_outdegree {n : ℕ} (T : Tree n) :
    (∑ v ∈ T.nodes, T.outdegree v) = n - 1 := by
  classical
  calc
    (∑ v ∈ T.nodes, T.outdegree v) =
        ∑ p ∈ T.nodes, ∑ c ∈ T.nodes, if Address.IsChild p c then 1 else 0 := by
      simp [outdegree, Finset.sum_boole]
    _ = ∑ c ∈ T.nodes, ∑ p ∈ T.nodes, if Address.IsChild p c then 1 else 0 :=
      Finset.sum_comm
    _ = ∑ c ∈ T.nodes, if c.1.val = 0 then 0 else 1 := by
      apply Finset.sum_congr rfl
      intro c hc
      rw [Finset.sum_boole]
      exact T.parent_count c hc
    _ = (T.nodes.filter fun c => c.1.val ≠ 0).card := by
      simpa only [ite_not, Nat.cast_id] using
        (Finset.sum_boole (R := ℕ) (fun c : Address n => c.1.val ≠ 0) T.nodes)
    _ = (T.nodes.erase (Address.root n)).card := by
      congr 1
      ext c
      simp only [Finset.mem_filter, Finset.mem_erase]
      constructor
      · rintro ⟨hc, hne⟩
        exact ⟨fun hr => hne (by simp [hr]), hc⟩
      · rintro ⟨hne, hc⟩
        exact ⟨hc, fun hz => hne (Address.eq_root_of_depth_zero c hz)⟩
    _ = n - 1 := by rw [Finset.card_erase_of_mem T.root_mem, T.card_nodes]

/-- The even-outdegree vertices partition into the two depth classes. -/
theorem ee_add_oe_eq_even_card {n : ℕ} (T : Tree n) :
    T.ee + T.oe = (T.nodes.filter fun v => Even (T.outdegree v)).card := by
  classical
  have h := Finset.card_filter_add_card_filter_not
    (s := T.nodes.filter fun v => Even (T.outdegree v))
    (fun v => Even v.1.val)
  simpa [ee, oe, Finset.filter_filter, Nat.not_even_iff_odd,
    and_comm, and_left_comm, and_assoc] using h

/-- The number of even-outdegree vertices of a finite rooted tree is odd. -/
theorem odd_ee_add_oe {n : ℕ} (T : Tree n) : Odd (T.ee + T.oe) := by
  classical
  let E := T.nodes.filter fun v => Even (T.outdegree v)
  let O := T.nodes.filter fun v => Odd (T.outdegree v)
  have hpart : E.card + O.card = n := by
    simpa [E, O, Nat.not_even_iff_odd, T.card_nodes] using
      (Finset.card_filter_add_card_filter_not (s := T.nodes) (fun v => Even (T.outdegree v)))
  have hsum : (∑ v ∈ T.nodes, T.outdegree v % 2) = O.card := by
    calc
      (∑ v ∈ T.nodes, T.outdegree v % 2) =
          ∑ v ∈ T.nodes, if Odd (T.outdegree v) then 1 else 0 := by
        apply Finset.sum_congr rfl
        intro v hv
        split_ifs with hodd
        · exact Nat.odd_iff.mp hodd
        · exact Nat.not_odd_iff.mp hodd
      _ = O.card := by
        simpa only [O, Nat.cast_id] using
          (Finset.sum_boole (R := ℕ) (fun v => Odd (T.outdegree v)) T.nodes)
  have hmod : (n - 1) % 2 = O.card % 2 := by
    rw [← T.sum_outdegree, Finset.sum_nat_mod, hsum]
  have hn : 0 < n := by
    have hcard : 0 < T.nodes.card := Finset.card_pos.mpr ⟨_, T.root_mem⟩
    have heq := T.card_nodes
    omega
  rw [T.ee_add_oe_eq_even_card, Nat.odd_iff]
  change E.card % 2 = 1
  omega

/-- The precise floor support uses the nonroot vertex count. -/
theorem sliceIndex_add_tpower_le_sharp {n : ℕ} (T : Tree n) :
    T.sliceIndex + T.tpower ≤ (n - 1) / 2 := by
  have hbound := T.ee_add_oe_le
  have hodd : (T.ee + T.oe) % 2 = 1 := Nat.odd_iff.mp T.odd_ee_add_oe
  unfold sliceIndex tpower
  omega

end Tree
end Schett
