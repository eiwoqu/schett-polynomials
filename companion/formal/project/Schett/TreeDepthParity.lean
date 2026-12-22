import Schett.TreeParity

/-! Individual depth-class parity from actual parent edges. -/
namespace Schett

namespace Address

theorem even_parent_iff_odd_child {n : ℕ} {p c : Address n} (h : IsChild p c) :
    Even p.1.val ↔ Odd c.1.val := by
  rw [Nat.even_iff,Nat.odd_iff]
  have hd := h.1
  omega

end Address

namespace Tree

theorem sum_even_depth_outdegree {n : ℕ} (T : Tree n) :
    (∑p ∈ T.nodes.filter (fun p=>Even p.1.val),T.outdegree p)=
      (T.nodes.filter (fun c=>Odd c.1.val)).card := by
  classical
  calc
    _ = ∑p∈T.nodes, if Even p.1.val then
        ∑c∈T.nodes, if Address.IsChild p c then 1 else 0 else 0 := by
      simp [outdegree,Finset.sum_boole,Finset.sum_filter]
    _ = ∑p∈T.nodes,∑c∈T.nodes,
        if Odd c.1.val then if Address.IsChild p c then 1 else 0 else 0 := by
      apply Finset.sum_congr rfl
      intro p hp
      by_cases he : Even p.1.val
      · simp only [ite_eq_left he]
        apply Finset.sum_congr rfl
        intro c hc
        by_cases hed : Address.IsChild p c
        · have ho := (Address.even_parent_iff_odd_child hed).mp he
          simp [ho,hed]
        · simp [hed]
      · simp only [ite_eq_right he]
        symm
        apply Finset.sum_eq_zero
        intro c hc
        by_cases hed : Address.IsChild p c
        · have ho : ¬Odd c.1.val := fun h=>he ((Address.even_parent_iff_odd_child hed).mpr h)
          simp [ho]
        · simp [hed]
    _ = ∑c∈T.nodes,∑p∈T.nodes,
        if Odd c.1.val then if Address.IsChild p c then 1 else 0 else 0 := Finset.sum_comm
    _ = ∑c∈T.nodes, if Odd c.1.val then 1 else 0 := by
      apply Finset.sum_congr rfl
      intro c hc
      by_cases ho : Odd c.1.val
      · simp only [ite_eq_left ho]
        rw [Finset.sum_boole,T.parent_count c hc]
        have hn : c.1.val≠0 := by intro h; simpa [h] using ho
        simp [hn]
      · simp [ho]
    _ = _ := by simp [Finset.sum_boole]

theorem ee_mod_two {n : ℕ} (T : Tree n) : T.ee%2=n%2 := by
  classical
  let E := T.nodes.filter (fun p=>Even p.1.val)
  let O := T.nodes.filter (fun p=>Odd p.1.val)
  let I := E.filter (fun p=>Odd (T.outdegree p))
  have hpart : E.card+O.card=n := by
    simpa only [E,O,Nat.not_even_iff_odd,T.card_nodes] using
      Finset.card_filter_add_card_filter_not (s:=T.nodes) (fun p:Address n=>Even p.1.val)
  have hee : T.ee+I.card=E.card := by
    have h := Finset.card_filter_add_card_filter_not (s:=E) (fun p:Address n=>Even (T.outdegree p))
    simpa [E,I,ee,Nat.not_even_iff_odd,Finset.filter_filter] using h
  have hsum : (∑p∈E,T.outdegree p%2)=I.card := by
    calc
      _ = ∑p∈E,if Odd (T.outdegree p) then 1 else 0 := by
        apply Finset.sum_congr rfl
        intro p hp
        by_cases h : Odd (T.outdegree p)
        · simp only [ite_eq_left h,Nat.odd_iff.mp h]
        · simp only [ite_eq_right h,Nat.not_odd_iff.mp h]
      _ = _ := by simp [I,Finset.sum_boole]
  have hmod : O.card%2=I.card%2 := by
    rw [← T.sum_even_depth_outdegree,Finset.sum_nat_mod]
    change (∑p∈E,T.outdegree p%2)%2=I.card%2
    rw [hsum]
  omega

theorem oe_mod_two {n : ℕ} (T : Tree n) : T.oe%2=(n-1)%2 := by
  have he := T.ee_mod_two
  have hs := Nat.odd_iff.mp T.odd_ee_add_oe
  have hn : 0<n := by
    have hcard := Finset.card_pos.mpr ⟨_,T.root_mem⟩
    rw [T.card_nodes] at hcard
    exact hcard
  omega

theorem ee_exact_index {n : ℕ} (T : Tree n) : T.ee=2*T.sliceIndex+n%2 := by
  have h := T.ee_mod_two
  unfold sliceIndex
  omega

theorem oe_exact_index {n : ℕ} (T : Tree n) : T.oe=2*T.tpower+(n-1)%2 := by
  have h := T.oe_mod_two
  unfold tpower
  omega

end Tree
end Schett
