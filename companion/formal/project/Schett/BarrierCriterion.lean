import Schett.BarrierAlgebra
import Schett.FirstZero
import Mathlib.Tactic.FieldSimp

/-!
Removal of the normalization used in the algebraic barrier.  The hypotheses
are explicit pointwise source identities/inequalities; the actual kernel
must establish them independently before this criterion can be applied.
-/

namespace Schett.BarrierAlgebra

theorem S_homogeneous (M L e h x a b c d s : ℝ) :
    S M L e h x (s*a) (s*b) (s*c) (s*d) = s^2*S M L e h x a b c d := by
  unfold S U V
  ring

theorem Q_homogeneous (M L e h x a b c d s : ℝ) :
    Q M L e h x (s*a) (s*b) (s*c) (s*d) = s^2*Q M L e h x a b c d := by
  unfold Q S energy U V
  ring

/-- At an actual null state, source order `b*c>0` justifies normalization,
including a negative value of `b`. All inequalities scale by its square. -/
theorem actual_derivative_pos (M L e h n x a b c da db dc : ℝ)
    (hM : 0 < M) (hL : 0 ≤ L) (he : 0 ≤ e) (hh : 2 ≤ h) (hn : 0 ≤ n)
    (hthreshold : M ≤ 2*h) (hparam : M = L+e) (hindex : h = n+e)
    (hx : 0 < x) (hnull : a*b+c^2 = 0) (hsource : 0 < b*c)
    (ha : x*da = M*b-(h+1)*a)
    (hb : x*(1+x^2)*db = -(h+1)*a+(M+(L-1)*x^2)*b+(L-1)*x*c)
    (hc : (1+x^2)*dc = -(h+1)*a+(e+1)*b+(L-1)*x*c)
    (hS : 0 ≤ S M L e h x a b c da)
    (hQ : 0 ≤ Q M L e h x a b c da) :
    0 < da*b+a*db+2*c*dc := by
  have hbne : b ≠ 0 := by
    intro h
    rw [h, zero_mul] at hsource
    exact (lt_irrefl 0) hsource
  let r := c/b
  have hr : 0 < r := by
    dsimp [r]
    apply div_pos_iff.mpr
    simpa [and_comm] using mul_pos_iff.mp hsource
  have har : a/b = -(r^2) := by
    dsimp [r]
    field_simp [hbne]
    nlinarith only [hnull]
  have hda : x*(da/b) = M+(h+1)*r^2 := by
    rw [← neg_eq_iff_eq_neg.mpr har]
    field_simp [hbne]
    nlinarith only [ha]
  have hdb : x*(1+x^2)*(db/b) =
      (h+1)*r^2+M+(L-1)*x^2+(L-1)*x*r := by
    rw [← neg_eq_iff_eq_neg.mpr har]
    dsimp [r]
    field_simp [hbne]
    nlinarith only [hb]
  have hdc : (1+x^2)*(dc/b) =
      (h+1)*r^2+(e+1)+(L-1)*x*r := by
    rw [← neg_eq_iff_eq_neg.mpr har]
    dsimp [r]
    field_simp [hbne]
    nlinarith only [hc]
  have hSn : 0 ≤ S M L e h x (-(r^2)) 1 r (da/b) := by
    have ht := mul_nonneg (sq_nonneg b⁻¹) hS
    rw [← S_homogeneous] at ht
    simpa [← div_eq_inv_mul, har, hbne, r] using ht
  have hQn : 0 ≤ Q M L e h x (-(r^2)) 1 r (da/b) := by
    have ht := mul_nonneg (sq_nonneg b⁻¹) hQ
    rw [← Q_homogeneous] at ht
    simpa [← div_eq_inv_mul, har, hbne, r] using ht
  have hdpos := normalized_actual_derivative_pos M L e h n x r (da/b) (db/b) (dc/b)
    hM hL he hh hn hthreshold hparam hindex hx hr hda hdb hdc hSn hQn
  have hid : b^2*(2*r*(dc/b)+da/b-r^2*(db/b)) = da*b+a*db+2*c*dc := by
    rw [← neg_eq_iff_eq_neg.mpr har]
    dsimp [r]
    field_simp [hbne]
    ring
  rw [← hid]
  exact mul_pos (sq_pos_of_ne_zero hbne) hdpos

end Schett.BarrierAlgebra
