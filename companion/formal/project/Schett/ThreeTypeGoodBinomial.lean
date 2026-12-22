import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic

/-!
The exact three-type Good determinant coefficient as an integer binomial
expression. Negative shifted indices are represented by explicit zero guards.
The coefficient formula will be proved by its finite forest recurrences.
-/
namespace Schett.ThreeTypeGood

/-- The coefficient of t^r in t(1+t)^(N-1), with negative upper/lower indices zero. -/
def markedChoose (N r : ℕ) : ℤ :=
  if 0 < N ∧ 0 < r then ((N - 1).choose (r - 1) : ℤ) else 0

@[simp] theorem markedChoose_zero_upper (r : ℕ) : markedChoose 0 r = 0 := by simp [markedChoose]
@[simp] theorem markedChoose_zero_lower (N : ℕ) : markedChoose N 0 = 0 := by simp [markedChoose]
@[simp] theorem markedChoose_succ_succ (N r : ℕ) :
    markedChoose (N + 1) (r + 1) = (N.choose r : ℤ) := by simp [markedChoose]

theorem cast_choose_pascal (N r : ℕ) :
    ((N + 1).choose r : ℤ) = (N.choose r : ℤ) + if 0 < r then (N.choose (r - 1) : ℤ) else 0 := by
  cases r with
  | zero => simp
  | succ r => simp [Nat.choose_succ_succ, Nat.cast_add, add_comm]

theorem markedChoose_pascal (N r : ℕ) (hN : 0 < N) :
    markedChoose (N + 1) r = markedChoose N r +
      if 0 < r then markedChoose N (r - 1) else 0 := by
  cases N with
  | zero => omega
  | succ N =>
    cases r with
    | zero => simp
    | succ r =>
      cases r with
      | zero => simp [markedChoose]
      | succ r => simp [markedChoose, Nat.choose_succ_succ, Nat.cast_add, add_comm]

/-- This identity also includes N=0 and r=0, without any denominator. -/
theorem markedChoose_mul (N r : ℕ) :
    (N : ℤ) * markedChoose N r = (r : ℤ) * (N.choose r : ℤ) := by
  cases N with
  | zero => cases r <;> simp
  | succ N =>
    cases r with
    | zero => simp
    | succ r =>
      rw [markedChoose_succ_succ]
      exact_mod_cast (by simpa only [Nat.mul_comm] using Nat.add_one_mul_choose_eq N r)

/-- The Good Jacobian correction: three pair terms and the doubled triple term. -/
def determinant {S : Type*} [CommRing S] (b0 b1 b2 q0 q1 q2 : S) : S :=
  b0 * b1 * b2 - q0 * q1 * b2 - q0 * q2 * b1 - q1 * q2 * b0 - 2 * q0 * q1 * q2

def raw (N0 N1 N2 r0 r1 r2 : ℕ) : ℤ :=
  determinant (N0.choose r0 : ℤ) (N1.choose r1 : ℤ) (N2.choose r2 : ℤ)
    (markedChoose N0 r0) (markedChoose N1 r1) (markedChoose N2 r2)

/-- N_i=l_i+sum_(j!=i)r_j; hence no truncated subtraction enters the upper index. -/
def count (l0 l1 l2 r0 r1 r2 : ℕ) : ℤ :=
  raw (l0 + r1 + r2) (l1 + r0 + r2) (l2 + r0 + r1) r0 r1 r2

theorem raw_pascal (N0 N1 N2 r0 r1 r2 : ℕ) (hN : 0 < N0) :
    raw (N0 + 1) N1 N2 r0 r1 r2 = raw N0 N1 N2 r0 r1 r2 +
      if 0 < r0 then raw N0 N1 N2 (r0 - 1) r1 r2 else 0 := by
  cases r0 with
  | zero => simp [raw, determinant]
  | succ r0 =>
    simp only [Nat.succ_pos, ite_true, Nat.add_one_sub_one]
    unfold raw determinant
    rw [cast_choose_pascal N0 (r0 + 1), markedChoose_pascal N0 (r0 + 1) hN]
    simp only [Nat.succ_pos, ite_true, Nat.add_one_sub_one]
    ring

theorem determinant_clear {S : Type*} [CommRing S]
    (N0 N1 N2 r0 r1 r2 b0 b1 b2 q0 q1 q2 : S)
    (h0 : N0 * q0 = r0 * b0) (h1 : N1 * q1 = r1 * b1) (h2 : N2 * q2 = r2 * b2) :
    (N0 * N1 * N2) * determinant b0 b1 b2 q0 q1 q2 =
      (N0 * N1 * N2 - r0 * r1 * N2 - r0 * r2 * N1 - r1 * r2 * N0 - 2 * r0 * r1 * r2) *
        (b0 * b1 * b2) := by
  calc
    _ = (N0 * N1 * N2) * (b0 * b1 * b2) -
        (N0 * q0) * (N1 * q1) * (N2 * b2) -
        (N0 * q0) * (N1 * b1) * (N2 * q2) -
        (N0 * b0) * (N1 * q1) * (N2 * q2) -
        2 * (N0 * q0) * (N1 * q1) * (N2 * q2) := by unfold determinant; ring
    _ = _ := by rw [h0, h1, h2]; ring

theorem raw_clear (N0 N1 N2 r0 r1 r2 : ℕ) :
    ((N0 : ℤ) * N1 * N2) * raw N0 N1 N2 r0 r1 r2 =
      ((N0 : ℤ) * N1 * N2 - (r0 : ℤ) * r1 * N2 - (r0 : ℤ) * r2 * N1 -
        (r1 : ℤ) * r2 * N0 - 2 * (r0 : ℤ) * r1 * r2) *
          ((N0.choose r0 : ℤ) * (N1.choose r1 : ℤ) * (N2.choose r2 : ℤ)) :=
  determinant_clear _ _ _ _ _ _ _ _ _ _ _ _
    (markedChoose_mul N0 r0) (markedChoose_mul N1 r1) (markedChoose_mul N2 r2)

theorem markedChoose_eq_zero_of_lt {N r : ℕ} (h : N < r) : markedChoose N r = 0 := by
  unfold markedChoose
  split_ifs with hp
  · exact_mod_cast Nat.choose_eq_zero_of_lt (by omega : N - 1 < r - 1)
  · rfl

theorem raw_zero_of_first_lt {N0 N1 N2 r0 r1 r2 : ℕ} (h : N0 < r0) :
    raw N0 N1 N2 r0 r1 r2 = 0 := by
  simp [raw, determinant, Nat.choose_eq_zero_of_lt h, markedChoose_eq_zero_of_lt h]

theorem raw_zero_of_second_lt {N0 N1 N2 r0 r1 r2 : ℕ} (h : N1 < r1) :
    raw N0 N1 N2 r0 r1 r2 = 0 := by
  simp [raw, determinant, Nat.choose_eq_zero_of_lt h, markedChoose_eq_zero_of_lt h]

theorem raw_zero_of_third_lt {N0 N1 N2 r0 r1 r2 : ℕ} (h : N2 < r2) :
    raw N0 N1 N2 r0 r1 r2 = 0 := by
  simp [raw, determinant, Nat.choose_eq_zero_of_lt h, markedChoose_eq_zero_of_lt h]

/-- Empty initial forest: all nonzero internal counts cancel, including zero-denominator boundaries. -/
theorem count_empty (r0 r1 r2 : ℕ) :
    count 0 0 0 r0 r1 r2 = if r0 + r1 + r2 = 0 then 1 else 0 := by
  by_cases hn : r0 + r1 + r2 = 0
  · have h0 : r0 = 0 := by omega
    have h1 : r1 = 0 := by omega
    have h2 : r2 = 0 := by omega
    simp [h0, h1, h2, count, raw, determinant]
  · rw [ite_eq_right hn]
    by_cases h0 : r1 + r2 = 0
    · have h1 : r1 = 0 := by omega
      have h2 : r2 = 0 := by omega
      have hp : 0 < r0 := by omega
      simp [count, raw, determinant, h1, h2, Nat.choose_eq_zero_of_lt hp]
    · by_cases h1 : r0 + r2 = 0
      · have hh0 : r0 = 0 := by omega
        have hh2 : r2 = 0 := by omega
        have hp : 0 < r1 := by omega
        simp [count, raw, determinant, hh0, hh2, Nat.choose_eq_zero_of_lt hp]
      · by_cases h2 : r0 + r1 = 0
        · have hh0 : r0 = 0 := by omega
          have hh1 : r1 = 0 := by omega
          have hp : 0 < r2 := by omega
          simp [count, raw, determinant, hh0, hh1, Nat.choose_eq_zero_of_lt hp]
        · have hc := raw_clear (r1 + r2) (r0 + r2) (r0 + r1) r0 r1 r2
          push_cast at hc
          have hd : (((r1 : ℤ) + r2) * (r0 + r2) * (r0 + r1) -
              (r0 : ℤ) * r1 * (r0 + r1) - (r0 : ℤ) * r2 * (r0 + r2) -
              (r1 : ℤ) * r2 * (r1 + r2) - 2 * (r0 : ℤ) * r1 * r2) = 0 := by ring
          rw [hd, zero_mul] at hc
          have hp : ((r1 : ℤ) + r2) * (r0 + r2) * (r0 + r1) ≠ 0 := by
            exact mul_ne_zero (mul_ne_zero (by exact_mod_cast h0) (by exact_mod_cast h1)) (by exact_mod_cast h2)
          have hz := (mul_eq_zero.mp hc).resolve_left hp
          simpa only [count, Nat.zero_add] using hz

/-- No inserted internal vertices: every existing root remains its original leaf. -/
@[simp] theorem count_zero_internal (l0 l1 l2 : ℕ) : count l0 l1 l2 0 0 0 = 1 := by
  simp [count, raw, determinant]

/-- The first coordinate's actual forest leaf expansion, with all exceptional indices retained. -/
theorem count_leaf_first (l0 l1 l2 r0 r1 r2 : ℕ) (hl : 0 < l0) :
    count l0 l1 l2 r0 r1 r2 = count (l0 - 1) l1 l2 r0 r1 r2 +
      if 0 < r0 then count (l0 - 1) (l1 + 1) (l2 + 1) (r0 - 1) r1 r2 else 0 := by
  by_cases hr : r0 = 0
  · subst r0
    simp [count, raw, determinant]
  · have hrpos : 0 < r0 := by omega
    rw [ite_eq_left hrpos]
    by_cases hN : l0 + r1 + r2 = 1
    · have hl1 : l0 = 1 := by omega
      have hr1 : r1 = 0 := by omega
      have hr2 : r2 = 0 := by omega
      subst l0
      subst r1
      subst r2
      simp only [count, Nat.add_zero, Nat.zero_add, Nat.sub_self, Nat.add_sub_cancel,
        raw, markedChoose_zero_lower, markedChoose_zero_upper, determinant,
        Nat.choose_zero_right, Int.natCast_zero, Int.natCast_one, zero_mul, mul_zero,
        sub_zero, mul_one, zero_add]
      simpa only [ite_eq_left hrpos] using cast_choose_pascal 0 r0
    · have hpos : 0 < (l0 - 1) + r1 + r2 := by omega
      have hupper : l0 + r1 + r2 = ((l0 - 1) + r1 + r2) + 1 := by omega
      have h1 : l1 + 1 + (r0 - 1) + r2 = l1 + r0 + r2 := by omega
      have h2 : l2 + 1 + (r0 - 1) + r1 = l2 + r0 + r1 := by omega
      unfold count
      rw [hupper, raw_pascal _ _ _ _ _ _ hpos, ite_eq_left hrpos, h1, h2]

/-- Cyclic invariance keeps the same Good determinant on every type. -/
theorem count_cycle (l0 l1 l2 r0 r1 r2 : ℕ) :
    count l0 l1 l2 r0 r1 r2 = count l1 l2 l0 r1 r2 r0 := by
  have h0 : l1 + r2 + r0 = l1 + r0 + r2 := by omega
  have h1 : l2 + r1 + r0 = l2 + r0 + r1 := by omega
  have h2 : l0 + r2 + r1 = l0 + r1 + r2 := by omega
  unfold count raw
  rw [h0, h1]
  unfold determinant
  ring

theorem count_leaf_second (l0 l1 l2 r0 r1 r2 : ℕ) (hl : 0 < l1) :
    count l0 l1 l2 r0 r1 r2 = count l0 (l1 - 1) l2 r0 r1 r2 +
      if 0 < r1 then count (l0 + 1) (l1 - 1) (l2 + 1) r0 (r1 - 1) r2 else 0 := by
  rw [count_cycle l0 l1 l2 r0 r1 r2, count_leaf_first l1 l2 l0 r1 r2 r0 hl]
  rw [← count_cycle l0 (l1 - 1) l2 r0 r1 r2,
    ← count_cycle (l0 + 1) (l1 - 1) (l2 + 1) r0 (r1 - 1) r2]

theorem count_cycle_two (l0 l1 l2 r0 r1 r2 : ℕ) :
    count l0 l1 l2 r0 r1 r2 = count l2 l0 l1 r2 r0 r1 :=
  (count_cycle l0 l1 l2 r0 r1 r2).trans (count_cycle l1 l2 l0 r1 r2 r0)

theorem count_leaf_third (l0 l1 l2 r0 r1 r2 : ℕ) (hl : 0 < l2) :
    count l0 l1 l2 r0 r1 r2 = count l0 l1 (l2 - 1) r0 r1 r2 +
      if 0 < r2 then count (l0 + 1) (l1 + 1) (l2 - 1) r0 r1 (r2 - 1) else 0 := by
  rw [count_cycle_two l0 l1 l2 r0 r1 r2, count_leaf_first l2 l0 l1 r2 r0 r1 hl]
  rw [← count_cycle_two l0 l1 (l2 - 1) r0 r1 r2,
    ← count_cycle_two (l0 + 1) (l1 + 1) (l2 - 1) r0 r1 (r2 - 1)]

end Schett.ThreeTypeGood
