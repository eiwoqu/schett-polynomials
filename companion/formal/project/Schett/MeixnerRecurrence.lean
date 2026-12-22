import RealRooted.Favard
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Lean.Elab.Tactic.Omega

/-!
The real monic recurrence shared by the Meixner and angular arguments.
The root statements below concern this recurrence itself; generating-function
correspondence and spectral enclosures are not asserted here.

Warning: the vendor predicate StrictInterl uses weak comparisons. We therefore
also prove a separate explicit root-list theorem with strict comparisons.
-/
namespace Schett.MeixnerRecurrence

open Polynomial RealRooted

/-- The recurrence P0=1, P1=X, P(n+2)=X P(n+1)-(n+1)(n+q) Pn. -/
noncomputable def P (q : ℝ) : Nat → ℝ[X]
  | 0 => 1
  | 1 => X
  | n+2 => X*P q (n+1)-Polynomial.C (((n+1 : Nat) : ℝ)*((n : ℝ)+q))*P q n

@[simp] theorem P_zero (q : ℝ) : P q 0=1 := rfl
@[simp] theorem P_one (q : ℝ) : P q 1=X := rfl

theorem P_add_two (q : ℝ) (n : Nat) :
    P q (n+2)=X*P q (n+1)-Polynomial.C (((n+1 : Nat) : ℝ)*((n : ℝ)+q))*P q n := rfl

/-- The Favard subdiagonal coefficient at its natural library index. -/
noncomputable def beta (q : ℝ) (k : Nat) : ℝ := (k : ℝ)*((k : ℝ)+q-1)

@[simp] theorem beta_succ (q : ℝ) (n : Nat) :
    beta q (n+1)=((n+1 : Nat) : ℝ)*((n : ℝ)+q) := by
  dsimp [beta]
  push_cast
  ring

/-- This is a proved recurrence certificate for the defined polynomials. -/
theorem satisfiesFavard (q : ℝ) :
    RealRooted.SatisfiesFavardRecurrence (P q) (fun _ => 0) (beta q) := by
  refine ⟨P_zero q, ?_, ?_⟩
  · simp only [P_one, Polynomial.C_0, sub_zero]
  · intro n
    rw [P_add_two]
    simp only [Polynomial.C_0, sub_zero, beta_succ]

/-- Monicity holds for every real parameter, without a root hypothesis. -/
theorem monic (q : ℝ) (n : Nat) : (P q n).Monic := (satisfiesFavard q).monic n

theorem natDegree (q : ℝ) (n : Nat) : (P q n).natDegree=n :=
  (satisfiesFavard q).natDegree_eq n

theorem degree (q : ℝ) (n : Nat) : (P q n).degree=n :=
  (satisfiesFavard q).degree_eq n

theorem ne_zero (q : ℝ) (n : Nat) : P q n≠0 := (monic q n).ne_zero

/-- Every subdiagonal entry used by a positive-q Favard step is positive. -/
theorem beta_pos (q : ℝ) (hq : 0<q) (n : Nat) : 0<beta q (n+1) := by
  rw [beta_succ]
  have hn : (0 : ℝ)≤(n : ℝ) := Nat.cast_nonneg n
  have hsucc : (0 : ℝ)<((n+1 : Nat) : ℝ) := by exact_mod_cast Nat.succ_pos n
  exact mul_pos hsucc (by linarith)

/-- The library's oriented, weak interlacing predicate. -/
theorem weak_interlacing (q : ℝ) (hq : 0<q) (n : Nat) :
    RealRooted.StrictInterl (P q n) (P q (n+1)) :=
  RealRooted.favardInterlacing (satisfiesFavard q) (beta_pos q hq) n

theorem splits_of_pos (q : ℝ) (hq : 0<q) (n : Nat) : (P q n).Splits :=
  (RealRooted.isRealRooted_of_favard (satisfiesFavard q) (beta_pos q hq) n).2

/-- The additional disjointness needed to turn weak into genuine strict
root interlacing. This is not inferred from the name StrictInterl. -/
theorem no_common_root_of_pos (q : ℝ) (hq : 0<q) (n : Nat) (r : ℝ)
    (hr : (P q n).IsRoot r) : ¬(P q (n+1)).IsRoot r :=
  RealRooted.noCommonRoot_succ_of_favard (satisfiesFavard q) (beta_pos q hq) n r hr

theorem rootMultiplicity_eq_one_of_pos (q : ℝ) (hq : 0<q) (n : Nat) {r : ℝ}
    (hr : (P q n).IsRoot r) : (P q n).rootMultiplicity r=1 :=
  RealRooted.rootMultiplicity_eq_one_of_favard (satisfiesFavard q) (beta_pos q hq) n hr

theorem roots_nodup_of_pos (q : ℝ) (hq : 0<q) (n : Nat) : (P q n).roots.Nodup :=
  RealRooted.roots_nodup_of_favard (satisfiesFavard q) (beta_pos q hq) n

/-- Strict differ-by-one root inequalities, rather than the vendor's weak
predicate with Strict in its name. -/
def StrictListInterlaces : List ℝ → List ℝ → Prop
  | [], [] => True
  | [], [_] => True
  | s::ss, r1::r2::rs => r1<s ∧ s<r2 ∧ StrictListInterlaces ss (r2::rs)
  | _, _ => False

/-- Weak comparisons become strict when the two root lists are disjoint. -/
theorem strictListInterlaces_of_weak :
    ∀ {ss rs : List ℝ}, RealRooted.ListInterlaces ss rs →
      (∀ r, r∈ss → r∉rs) → StrictListInterlaces ss rs
  | [], [], _, _ => True.intro
  | [], [_], _, _ => True.intro
  | [], _::_::_, h, _ => False.elim h
  | _::_, [], h, _ => False.elim h
  | _::_, [_], h, _ => False.elim h
  | s::ss, r1::r2::rs, h, hdisj => by
      obtain ⟨h1, h2, htail⟩ := h
      have hn1 : r1≠s := by
        intro heq
        exact hdisj s (by simp) (by simp [heq])
      have hn2 : s≠r2 := by
        intro heq
        exact hdisj s (by simp) (by simp [heq])
      refine ⟨lt_of_le_of_ne h1 hn1, lt_of_le_of_ne h2 hn2, ?_⟩
      apply strictListInterlaces_of_weak htail
      intro r hr hrr
      exact hdisj r (by simp [hr]) (by simp [hrr])

/-- Actual strictly interlacing sorted root lists, with the exact n,n+1
lengths. In particular every displayed comparison is '<'. -/
theorem strict_interlacing_roots (q : ℝ) (hq : 0<q) (n : Nat) :
    ∃ ss rs : List ℝ,
      (↑ss : Multiset ℝ)=(P q n).roots ∧
      (↑rs : Multiset ℝ)=(P q (n+1)).roots ∧
      ss.Pairwise (·≤·) ∧ rs.Pairwise (·≤·) ∧
      ss.length=n ∧ rs.length=n+1 ∧ StrictListInterlaces ss rs := by
  have hgap : (P q n).natDegree+1=(P q (n+1)).natDegree := by rw [natDegree, natDegree]
  have hinter := (weak_interlacing q hq n).toInterlaces hgap
  obtain ⟨_, _, _, rs, ss, hrs, hss, hrootsr, hrootss, hweak⟩ := hinter
  have hdisj : ∀ r, r∈ss → r∉rs := by
    intro r hr hrr
    have hp : r∈(P q n).roots := by rw [← hrootss]; simpa using hr
    have hpnext : r∈(P q (n+1)).roots := by rw [← hrootsr]; simpa using hrr
    exact no_common_root_of_pos q hq n r (Polynomial.isRoot_of_mem_roots hp)
      (Polynomial.isRoot_of_mem_roots hpnext)
  have hlen_s := congrArg Multiset.card hrootss
  have hlen_r := congrArg Multiset.card hrootsr
  have hcard_s := (splits_of_pos q hq n).natDegree_eq_card_roots
  have hcard_r := (splits_of_pos q hq (n+1)).natDegree_eq_card_roots
  simp only [Multiset.coe_card, ← hcard_s, natDegree] at hlen_s
  simp only [Multiset.coe_card, ← hcard_r, natDegree] at hlen_r
  exact ⟨ss, rs, hrootss, hrootsr, hss, hrs, hlen_s, hlen_r,
    strictListInterlaces_of_weak hweak hdisj⟩

/-- The exact q=0 boundary identity, valid for every natural n. -/
theorem zero_parameter_factor (n : Nat) : P 0 (n+1)=X*P 2 n := by
  induction n using Nat.twoStepInduction with
  | zero => simp
  | one => simp [P_add_two]
  | more n ih ih_succ =>
      rw [show (n+2)+1=(n+1)+2 by omega, P_add_two 0 (n+1), P_add_two 2 n, ih_succ, ih]
      simp only [Nat.cast_add, Nat.cast_one, add_zero]
      have hc : ((n : ℝ)+1+1)*((n : ℝ)+1)=((n : ℝ)+1)*((n : ℝ)+2) := by ring
      rw [hc]
      ring

/-- At q=0 we assert only real-rootedness, with the exact common X factor.
For example P(0,2)=X², so an all-roots-simple assertion would be false. -/
theorem splits_zero_parameter (n : Nat) : (P 0 n).Splits := by
  cases n with
  | zero => simp
  | succ n =>
      rw [zero_parameter_factor]
      exact Polynomial.Splits.mul Polynomial.Splits.X (splits_of_pos 2 (by norm_num) n)

/-- Weak real-rootedness covers the full q≥0 parameter boundary. -/
theorem splits_of_nonneg (q : ℝ) (hq : 0≤q) (n : Nat) : (P q n).Splits := by
  rcases eq_or_lt_of_le hq with hzero | hpos
  · rw [← hzero]
    exact splits_zero_parameter n
  · exact splits_of_pos q hpos n

/-- Nonzero real-rootedness, with the degenerate q=0 case included honestly. -/
theorem isRealRooted_of_nonneg (q : ℝ) (hq : 0≤q) (n : Nat) :
    P q n≠0 ∧ (P q n).Splits :=
  ⟨ne_zero q n, splits_of_nonneg q hq n⟩

end Schett.MeixnerRecurrence
