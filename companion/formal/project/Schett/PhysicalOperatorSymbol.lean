import Schett.PhysicalFlow

/-! Literal marked coefficient symbols with every auxiliary parameter retained. -/
namespace Schett.PhysicalOperatorSymbol

open Polynomial Finset
open Schett.FiniteCoefficientFunctional

/-- The manuscript's negative-index convention, retaining the literal
coefficient functional for every nonnegative index. -/
noncomputable def L {S : Type*} [CommRing S] (p : ℕ) (n : ℤ) (f : S[X]) : S :=
  match n with
  | .ofNat k=>apply p k f
  | .negSucc _=>0

@[simp] theorem L_nat {S : Type*} [CommRing S] (p n : ℕ) (f : S[X]) :
    L p (n : ℤ) f=apply p n f := rfl

theorem L_neg {S : Type*} [CommRing S] (p : ℕ) (n : ℤ) (hn : n<0) (f : S[X]) :
    L p n f=0 := by
  cases n with
  | ofNat k => simp only [Int.ofNat_eq_natCast] at hn; omega
  | negSucc k => rfl

theorem L_nat_sub {S : Type*} [CommRing S] (p c k : ℕ) (hk : k≤c) (f : S[X]) :
    L p ((c : ℤ)-(k : ℤ)) f=apply p (c-k) f := by
  rw [show (c : ℤ)-(k : ℤ)=((c-k : ℕ) : ℤ) by omega, L_nat]

@[simp] theorem L_zero {S : Type*} [CommRing S] (p : ℕ) (n : ℤ) :
    L p n (0 : S[X])=0 := by cases n <;> simp [L, apply]

theorem L_add {S : Type*} [CommRing S] (p : ℕ) (n : ℤ) (f g : S[X]) :
    L p n (f+g)=L p n f+L p n g := by
  cases n with
  | ofNat k => simpa only [Int.ofNat_eq_natCast, L_nat, phaseApply_one] using phaseApply_add p k (1 : S) f g
  | negSucc k => simp [L]

theorem L_C_mul {S : Type*} [CommRing S] (p : ℕ) (n : ℤ) (a : S) (f : S[X]) :
    L p n (C a*f)=a*L p n f := by
  cases n with
  | ofNat k => simpa only [Int.ofNat_eq_natCast, L_nat, phaseApply_one] using phaseApply_C_mul p k (1 : S) a f
  | negSucc k => simp [L]

theorem L_sum {S ι : Type*} [CommRing S] (p : ℕ) (n : ℤ)
    (s : Finset ι) (f : ι→S[X]) : L p n (∑ i∈s, f i)=∑ i∈s, L p n (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih => simp [hi, L_add, ih]

theorem apply_X_mul_succ {S : Type*} [CommRing S] (p n : ℕ) (f : S[X]) :
    apply p (n+1) (X*f)=apply p n f := by
  unfold apply
  rw [Finset.sum_range_succ']
  simp only [Polynomial.coeff_X_mul, Polynomial.coeff_X_mul_zero, mul_zero, add_zero]
  apply Finset.sum_congr rfl
  intro k hk
  have hw : weight p (n+1) (k+1)=weight p n k := by
    simp only [weight, Nat.add_le_add_iff_right, Nat.add_sub_add_right]
  rw [hw]

theorem L_X_mul {S : Type*} [CommRing S] (p : ℕ) (n : ℤ) (f : S[X]) :
    L p n (X*f)=L p (n-1) f := by
  cases n with
  | ofNat k =>
    simp only [Int.ofNat_eq_natCast]
    cases k with
    | zero =>
      change apply p 0 (X*f)=L p (-1) f
      rw [L_neg p (-1) (by decide)]
      simp [apply]
    | succ k =>
      rw [show (((k+1 : ℕ) : ℤ)-1)=(k : ℤ) by omega, L_nat, L_nat]
      exact apply_X_mul_succ p k f
  | negSucc k =>
    rw [show Int.negSucc k-1=Int.negSucc (k+1) by omega]
    rfl

noncomputable def seed (p : ℕ) (V : ℂ) : ℂ[X] := (1+C V*X)^p

noncomputable def T {σ : Type*} [Fintype σ] (t : σ→ℂ) : ℂ[X] :=
  ∏ i, (1+C (t i)*X)

noncomputable def Ti {σ : Type*} [Fintype σ] (t : σ→ℂ) (i : σ) : ℂ[X] := by
  classical
  exact ∏ j∈Finset.univ.erase i, (1+C (t j)*X)

noncomputable def H0 {σ : Type*} [Fintype σ] (p : ℕ) (V : ℂ) (t : σ→ℂ) : ℂ[X] :=
  seed p V*T t

noncomputable def Hi {σ : Type*} [Fintype σ] (p : ℕ) (V : ℂ) (t : σ→ℂ) (i : σ) : ℂ[X] :=
  seed p V*Ti t i

noncomputable def theta (f : ℂ[X]) : ℂ[X] := X*f.derivative

/-- The original Euler form of the full unmarked symbol. -/
noncomputable def P0 {σ : Type*} [Fintype σ]
    (p c : ℕ) (a0 V : ℂ) (t : σ→ℂ) : ℂ :=
  a0*L p (c : ℤ) (H0 p V t)+2*L p (c : ℤ) (seed p V*theta (T t))+
    2*((Fintype.card σ+1 : ℕ) : ℂ)*L (p+1) ((c : ℤ)-2) (H0 p V t)-
    2*L (p+1) ((c : ℤ)-2) (seed p V*theta (T t))

noncomputable def P1 {σ : Type*} [Fintype σ]
    (p c : ℕ) (V : ℂ) (t : σ→ℂ) : ℂ :=
  L (p+1) ((c : ℤ)-1) (H0 p V t)

theorem T_factor {σ : Type*} [Fintype σ] (t : σ→ℂ) (i : σ) :
    T t=(1+C (t i)*X)*Ti t i := by
  classical
  exact (Finset.mul_prod_erase Finset.univ (fun j=>1+C (t j)*X) (Finset.mem_univ i)).symm

theorem H0_split {σ : Type*} [Fintype σ] (p : ℕ) (V : ℂ) (t : σ→ℂ) (i : σ) :
    H0 p V t=Hi p V t i+C (t i)*(X*Hi p V t i) := by
  unfold H0 Hi
  rw [T_factor t i]
  ring

theorem theta_T {σ : Type*} [Fintype σ] (t : σ→ℂ) :
    theta (T t)=∑ i, C (t i)*X*Ti t i := by
  classical
  unfold theta T
  rw [Polynomial.derivative_prod_finset, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  simp only [Polynomial.derivative_add, Polynomial.derivative_one,
    Polynomial.derivative_mul, Polynomial.derivative_C, Polynomial.derivative_X,
    zero_mul, zero_add, mul_one]
  unfold Ti
  ring

theorem T_card_succ {σ : Type*} [Fintype σ] (t : σ→ℂ) :
    C ((Fintype.card σ+1 : ℕ) : ℂ)*T t=T t+theta (T t)+∑ i, Ti t i := by
  classical
  calc
    _ = T t+∑ i : σ, T t := by
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      push_cast
      simp only [map_add, map_one, Polynomial.C_eq_natCast]
      ring
    _ = T t+∑ i : σ, (Ti t i+C (t i)*X*Ti t i) := by
      congr 1
      apply Finset.sum_congr rfl
      intro i hi
      rw [T_factor t i]
      ring
    _ = _ := by rw [Finset.sum_add_distrib, ← theta_T]; ring

theorem L_seed_theta {σ : Type*} [Fintype σ] (p : ℕ) (n : ℤ)
    (S : ℂ[X]) (t : σ→ℂ) :
    L p n (S*theta (T t))=∑ i, t i*L p (n-1) (S*Ti t i) := by
  classical
  rw [theta_T, Finset.mul_sum, L_sum]
  apply Finset.sum_congr rfl
  intro i hi
  rw [show S*(C (t i)*X*Ti t i)=C (t i)*(X*(S*Ti t i)) by ring, L_C_mul, L_X_mul]

theorem L_card_succ {σ : Type*} [Fintype σ] (p : ℕ) (n : ℤ)
    (S : ℂ[X]) (t : σ→ℂ) :
    ((Fintype.card σ+1 : ℕ) : ℂ)*L p n (S*T t)-L p n (S*theta (T t))=
      L p n (S*T t)+∑ i, L p n (S*Ti t i) := by
  classical
  have hpoly : C ((Fintype.card σ+1 : ℕ) : ℂ)*(S*T t)=
      S*T t+S*theta (T t)+∑ i, S*Ti t i := by
    calc
      _ = S*(C ((Fintype.card σ+1 : ℕ) : ℂ)*T t) := by ring
      _ = S*(T t+theta (T t)+∑ i, Ti t i) := by rw [T_card_succ]
      _ = _ := by rw [mul_add, mul_add, Finset.mul_sum]
  have h := congrArg (L p n) hpoly
  rw [L_C_mul, L_add, L_add, L_sum] at h
  linear_combination h

/-- Exact displayed (4.1), derived from the original Euler definition of P0. -/
theorem P0_expansion {σ : Type*} [Fintype σ] (p c : ℕ) (a0 V : ℂ) (t : σ→ℂ) :
    P0 p c a0 V t=a0*L p (c : ℤ) (H0 p V t)+2*L (p+1) ((c : ℤ)-2) (H0 p V t)+
      2*∑ i, (t i*L p ((c : ℤ)-1) (Hi p V t i)+L (p+1) ((c : ℤ)-2) (Hi p V t i)) := by
  classical
  unfold P0
  rw [L_seed_theta, Finset.sum_add_distrib]
  have h := L_card_succ (p+1) ((c : ℤ)-2) (seed p V) t
  change ((Fintype.card σ+1 : ℕ) : ℂ)*L (p+1) ((c : ℤ)-2) (H0 p V t)-
      L (p+1) ((c : ℤ)-2) (seed p V*theta (T t))=
      L (p+1) ((c : ℤ)-2) (H0 p V t)+∑ i, L (p+1) ((c : ℤ)-2) (Hi p V t i) at h
  simp only [Hi] at h ⊢
  linear_combination 2*h

/-- Exact marked split, with no nonexistent negative-index term inserted. -/
theorem P1_expansion {σ : Type*} [Fintype σ] (p c : ℕ) (V : ℂ) (t : σ→ℂ) (i : σ) :
    P1 p c V t=L (p+1) ((c : ℤ)-1) (Hi p V t i)+
      t i*L (p+1) ((c : ℤ)-2) (Hi p V t i) := by
  unfold P1
  rw [H0_split p V t i, L_add, L_C_mul, L_X_mul]
  rw [show (c : ℤ)-1-1=(c : ℤ)-2 by omega]

end Schett.PhysicalOperatorSymbol
