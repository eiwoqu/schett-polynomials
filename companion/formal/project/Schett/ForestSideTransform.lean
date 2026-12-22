import Schett.ThreeTypeGoodBinomial
import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.RingTheory.PowerSeries.Derivative
import Mathlib.RingTheory.PowerSeries.Inverse

/-! The finite Fibonacci side kernels of the actual forest determinant,
with exact Binet identities before discarding any high-order branch. -/
namespace Schett.ForestSideTransform

open Polynomial Schett.ThreeTypeGood

noncomputable section
variable {R : Type*} [CommRing R]

/-- Ordinary binomial side kernel as a finite polynomial in the activity. -/
def sideB (v : R) : ℕ→R[X]
  | 0 => 1
  | 1 => C v
  | n+2 => C v*sideB v (n+1)+X*sideB v n

/-- Marked side kernel; its two small-index cases are genuinely zero. -/
def sideD (v : R) : ℕ→R[X]
  | 0 => 0
  | 1 => 0
  | n+2 => X*sideB v n

@[simp] theorem sideB_zero (v : R) : sideB v 0=1 := rfl
@[simp] theorem sideB_one (v : R) : sideB v 1=C v := rfl
@[simp] theorem sideB_step (v : R) (n : ℕ) : sideB v (n+2)=C v*sideB v (n+1)+X*sideB v n := rfl
@[simp] theorem sideD_zero (v : R) : sideD v 0=0 := rfl
@[simp] theorem sideD_one (v : R) : sideD v 1=0 := rfl
@[simp] theorem sideD_step (v : R) (n : ℕ) : sideD v (n+2)=X*sideB v n := rfl

theorem sideB_coeff (v : R) (N q : ℕ) :
    (sideB v N).coeff q=(N-q).choose q*v^(N-2*q) := by
  induction N using Nat.twoStepInduction generalizing q with
  | zero =>
    cases q with
    | zero => simp
    | succ q => simp [Polynomial.coeff_one]
  | one => cases q with
    | zero => simp
    | succ q => simp [Nat.choose_eq_zero_of_lt (by omega : 1-(q+1)<q+1)]
  | more N ih ih1 =>
    cases q with
    | zero => simp [ih,ih1,pow_succ]; ring
    | succ q =>
      rw [sideB_step,coeff_add,coeff_C_mul,coeff_X_mul,ih,ih1]
      by_cases h : 2*q≤N
      · have hu : N+2-(q+1)=(N-q)+1 := by omega
        rw [hu,Nat.choose_succ_succ,Nat.cast_add,add_mul]
        have he : N+2-2*(q+1)=N-2*q := by omega
        rw [he]
        by_cases hp : 2*q+1≤N
        · have he' : N+1-2*(q+1)+1=N-2*q := by omega
          rw [show N+1-(q+1)=N-q by omega]
          calc
            _ = ((N-q).choose (q+1) : R)*(v*v^(N+1-2*(q+1)))+
                ((N-q).choose q : R)*v^(N-2*q) := by ring
            _ = _ := by rw [← pow_succ',he']; ring
        · have hn : N=2*q := by omega
          subst N
          have hz : (2*q-q).choose (q+1)=0 := Nat.choose_eq_zero_of_lt (by omega)
          simp [hz]
      · have h0 : N-q<q := by omega
        have h1 : N+1-(q+1)<q+1 := by omega
        have h2 : N+2-2*(q+1)=0 := by omega
        have h3 : N+2-(q+1)<q+1 := by omega
        have hz1 : (N-q).choose (q+1)=0 := Nat.choose_eq_zero_of_lt (by omega)
        have hz2 : (N+1-q).choose (q+1)=0 := Nat.choose_eq_zero_of_lt (by omega)
        simp [Nat.choose_eq_zero_of_lt h0,hz1,hz2]

/-- Guarded marked binomial coefficient: no negative-upper extension is made. -/
theorem sideD_coeff (v : R) (N q : ℕ) :
    (sideD v N).coeff q=(markedChoose (N-q) q : R)*v^(N-2*q) := by
  cases N with
  | zero => simp
  | succ N =>
    cases N with
    | zero =>
      cases q with
      | zero => simp
      | succ q => simp [show 1-(q+1)=0 by omega]
    | succ N =>
      cases q with
      | zero => simp [show N+1+1=N+2 by omega]
      | succ q =>
        rw [show N+1+1=N+2 by omega,sideD_step,coeff_X_mul,sideB_coeff]
        by_cases h : q+1<N+2
        · rw [markedChoose,if_pos ⟨by omega,by omega⟩]
          rw [show N+2-(q+1)-1=N-q by omega,show q+1-1=q by omega,
            show N+2-2*(q+1)=N-2*q by omega]
          simp
        · have hn : N-q=0 := by omega
          have hq : 0<q := by omega
          have hu : N+2-(q+1)=0 := by omega
          simp [hu,hn,Nat.choose_eq_zero_of_lt hq]

/-- Exact Binet formula in any commutative ring. No root or division choices. -/
theorem sideB_binet (v x lam mu : R) (hs : lam+mu=v) (hp : lam*mu= -x) (N : ℕ) :
    (lam-mu)*(sideB v N).eval x=lam^(N+1)-mu^(N+1) := by
  induction N using Nat.twoStepInduction with
  | zero => simp
  | one => simp [← hs]; ring
  | more N ih ih1 =>
    rw [sideB_step,eval_add,eval_mul,eval_C,eval_mul,eval_X]
    calc
      _ = v*((lam-mu)*(sideB v (N+1)).eval x)+x*((lam-mu)*(sideB v N).eval x) := by ring
      _ = v*(lam^(N+1+1)-mu^(N+1+1))+x*(lam^(N+1)-mu^(N+1)) := by rw [ih,ih1]
      _ = _ := by rw [← hs,show x= -(lam*mu) by rw [hp]; ring]; simp only [pow_succ]; ring

/-- The marked Binet remainder starts at N, one order earlier than the ordinary side. -/
theorem sideD_binet (v x lam mu : R) (hs : lam+mu=v) (hp : lam*mu= -x) (N : ℕ) :
    (lam-mu)*(sideD v (N+2)).eval x=x*(lam^(N+1)-mu^(N+1)) := by
  rw [sideD_step,eval_mul,eval_X]
  calc
    _ = x*((lam-mu)*(sideB v N).eval x) := by ring
    _ = _ := by rw [sideB_binet v x lam mu hs hp N]

/-- A zero-constant series has every power divisible by the corresponding X power. -/
theorem power_remainder_dvd (mu : PowerSeries R)
    (hmu : PowerSeries.constantCoeff mu=0) (N : ℕ) :
    (PowerSeries.X : PowerSeries R)^N ∣ mu^N := by
  rcases PowerSeries.X_dvd_iff.mpr hmu with ⟨q,hq⟩
  refine ⟨q^N, ?_⟩
  rw [hq,mul_pow]

/-- Ordinary Binet branch omission has an exact X^(N+1) remainder. -/
theorem sideB_remainder (v x lam mu : PowerSeries R) (hs : lam+mu=v)
    (hp : lam*mu= -x) (hmu : PowerSeries.constantCoeff mu=0) (N : ℕ) :
    (PowerSeries.X : PowerSeries R)^(N+1) ∣
      (lam-mu)*(sideB v N).eval x-lam^(N+1) := by
  have he := sideB_binet v x lam mu hs hp N
  rw [he,sub_sub_cancel_left]
  exact (power_remainder_dvd mu hmu (N+1)).neg_right

/-- Marked Binet omission starts one order earlier, with no negative
upper-index extension, including its N=1 boundary. -/
theorem sideD_remainder (v x lam mu : PowerSeries R) (hs : lam+mu=v)
    (hp : lam*mu= -x) (hmu : PowerSeries.constantCoeff mu=0)
    (N : ℕ) (hN : 0<N) :
    (PowerSeries.X : PowerSeries R)^N ∣
      (lam-mu)*(sideD v N).eval x-x*lam^(N-1) := by
  have hx : PowerSeries.constantCoeff x=0 := by
    have hc := congrArg PowerSeries.constantCoeff hp
    simpa [hmu] using hc.symm
  cases N with
  | zero => omega
  | succ N =>
    cases N with
    | zero =>
      simpa using (PowerSeries.X_dvd_iff.mpr hx).neg_right
    | succ N =>
      rw [show N+1+1=N+2 by omega,sideD_binet v x lam mu hs hp,
        show N+2-1=N+1 by omega,mul_sub,sub_sub_cancel_left]
      rcases PowerSeries.X_dvd_iff.mpr hx with ⟨q,hq⟩
      rcases power_remainder_dvd mu hmu (N+1) with ⟨z,hz⟩
      refine ⟨-(q*z), ?_⟩
      rw [hq,hz,pow_succ]
      ring

/-- Exact low-coefficient use of the ordinary principal branch. -/
theorem sideB_low_coeff (v x lam mu : PowerSeries R) (hs : lam+mu=v)
    (hp : lam*mu= -x) (hmu : PowerSeries.constantCoeff mu=0) (N q : ℕ) (hq : q≤N) :
    PowerSeries.coeff q ((lam-mu)*(sideB v N).eval x)=PowerSeries.coeff q (lam^(N+1)) := by
  have hd := PowerSeries.X_pow_dvd_iff.mp (sideB_remainder v x lam mu hs hp hmu N) q (by omega)
  simpa only [map_sub,sub_eq_zero] using hd

/-- Exact low-coefficient use of the marked principal branch; the strict
bound q<N is essential. -/
theorem sideD_low_coeff (v x lam mu : PowerSeries R) (hs : lam+mu=v)
    (hp : lam*mu= -x) (hmu : PowerSeries.constantCoeff mu=0)
    (N q : ℕ) (hN : 0<N) (hq : q<N) :
    PowerSeries.coeff q ((lam-mu)*(sideD v N).eval x)=PowerSeries.coeff q (x*lam^(N-1)) := by
  have hd := PowerSeries.X_pow_dvd_iff.mp (sideD_remainder v x lam mu hs hp hmu N hN) q hq
  simpa only [map_sub,sub_eq_zero] using hd

end
end Schett.ForestSideTransform
