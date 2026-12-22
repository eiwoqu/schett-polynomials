import Schett.KernelPairs
import RealRooted.HermiteBiehler.StablePencil
import RealRooted.Wronskian.Algebra

/-! The actual real rotations inherit stable pencils and their oriented
Wronskian inequalities from the finite complex kernels. -/

namespace Schett.KernelRealPencils

open Polynomial RealRooted Schett.KernelEuler Schett.KernelCoefficients
open Schett.KernelPairs Schett.FiniteKernelTransfer

@[simp] theorem complexify_a (p D n : ℕ) :
    complexify (a (R:=ℝ) p D n)=a (R:=ℂ) p D n := by
  ext d
  simp [complexify]

@[simp] theorem complexify_b (p D n : ℕ) :
    complexify (b (R:=ℝ) p D n)=b (R:=ℂ) p D n := by
  ext d
  simp [complexify]

@[simp] theorem complexify_c (p D n : ℕ) :
    complexify (c (R:=ℝ) p D n)=c (R:=ℂ) p D n := by
  ext d
  simp [complexify]

theorem c_rotation_same_phase (i : ℂ) (hi : i^2=-1) (p D n : ℕ)
    (hD : 1≤D) (z : ℂ) :
    i^(rotationDegree D n)*(c (R:=ℂ) p D n).eval z=
      i*(Ckernel p D n).eval (i*z) := by
  have h := congrArg (fun w : ℂ => i*w) (c_rotation_eval i hi p D n hD z)
  rw [pow_succ] at h
  have hs : i*(i^rotationDegree D n*i*(c (R:=ℂ) p D n).eval z)=
      -(i^rotationDegree D n*(c (R:=ℂ) p D n).eval z) := by
    calc
      _ = i^rotationDegree D n*i^2*(c (R:=ℂ) p D n).eval z := by ring
      _ = _ := by rw [hi]; ring
  rw [hs] at h
  linear_combination -h

theorem a_upper_stable (p D n : ℕ) (hD : 0<D) (hb : D≤2*p) :
    IsUpperHalfPlaneStable (complexify (a (R:=ℝ) p D n)) := by
  intro z hz
  rw [complexify_a]
  have hphase := a_rotation_eval (-Complex.I) (by norm_num) p D n z
  have hw : 0<(-Complex.I*z).re := by simpa [Complex.mul_re] using hz
  have hs := kernel_stable p D n hD hb (-Complex.I*z) hw
  rw [← hphase] at hs
  exact right_ne_zero_of_mul hs

theorem a_splits (p D n : ℕ) (hD : 0<D) (hb : D≤2*p) :
    (a (R:=ℝ) p D n).Splits :=
  (a_upper_stable p D n hD hb).splits_complexify

theorem ac_stable_pencil (p D k : ℕ) (hD : 0<D) (hb : D≤2*p) :
    IsUpperHalfPlaneStablePencil (a (R:=ℝ) p D (k+1)) (c p D (k+1)) := by
  intro z u hz hu
  simp only [complexify_a, complexify_c]
  have hi : (-Complex.I)^2=-1 := by norm_num
  have hw : 0<(-Complex.I*z).re := by simpa [Complex.mul_re] using hz
  have ht : 0≤(-Complex.I*u).re := by simpa [Complex.mul_re] using le_of_lt hu
  have hs := cross_weight_kernel_pencil p D k hD hb (-Complex.I*u) ht
    (-Complex.I*z) hw
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C] at hs
  have ha := a_rotation_eval (-Complex.I) hi p D (k+1) z
  have hc := c_rotation_same_phase (-Complex.I) hi p D (k+1) hD z
  intro hz0
  apply hs
  calc
    _ = (-Complex.I)^rotationDegree D (k+1)*
        ((a (R:=ℂ) p D (k+1)).eval z+u*(c p D (k+1)).eval z) := by
      rw [mul_add, ← ha]
      rw [show (-Complex.I)^rotationDegree D (k+1)*(u*(c (R:=ℂ) p D (k+1)).eval z)=
        u*((-Complex.I)^rotationDegree D (k+1)*(c p D (k+1)).eval z) by ring, hc]
      ring
    _ = 0 := by rw [hz0, mul_zero]

theorem bc_stable_pencil (p D k : ℕ) (hD : 0<D) (hb : D≤2*(p+1)) :
    IsUpperHalfPlaneStablePencil (b (R:=ℝ) p D (k+1)) (c p D (k+1)) := by
  intro z u hz hu
  simp only [complexify_b, complexify_c]
  have hi : (-Complex.I)^2=-1 := by norm_num
  have hw : 0<(-Complex.I*z).re := by simpa [Complex.mul_re] using hz
  have ht : 0≤(-Complex.I*u).re := by simpa [Complex.mul_re] using le_of_lt hu
  have hs := BC_kernel_pencil p D k hD hb (-Complex.I*u) ht (-Complex.I*z) hw
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C] at hs
  have ha := b_rotation_eval (-Complex.I) hi p D (k+1) z
  have hc := c_rotation_same_phase (-Complex.I) hi p D (k+1) hD z
  intro hz0
  apply hs
  calc
    _ = (-Complex.I)^rotationDegree D (k+1)*
        ((b (R:=ℂ) p D (k+1)).eval z+u*(c p D (k+1)).eval z) := by
      rw [mul_add, ← ha]
      rw [show (-Complex.I)^rotationDegree D (k+1)*(u*(c (R:=ℂ) p D (k+1)).eval z)=
        u*((-Complex.I)^rotationDegree D (k+1)*(c p D (k+1)).eval z) by ring, hc]
      ring
    _ = 0 := by rw [hz0, mul_zero]

theorem derivative_cross_nonneg {f g : ℝ[X]}
    (hp : IsUpperHalfPlaneStablePencil f g) (x : ℝ) :
    0≤f.derivative.eval x*g.eval x-f.eval x*g.derivative.eval x := by
  have h : IsUpperHalfPlaneStablePencil (-(-f)) g := by simpa using hp
  have hw := h.wronskian_nonpos x
  simpa [Polynomial.wronskian, sub_nonpos, sub_nonneg, mul_comm] using hw

theorem actual_wronskians_nonneg (p D k : ℕ) (hD : 0<D) (hb : D≤2*p) (x : ℝ) :
    0≤(a p D (k+1)).derivative.eval x*(c p D (k+1)).eval x-
       (a p D (k+1)).eval x*(c p D (k+1)).derivative.eval x ∧
    0≤(b p D (k+1)).derivative.eval x*(c p D (k+1)).eval x-
       (b p D (k+1)).eval x*(c p D (k+1)).derivative.eval x := by
  exact ⟨derivative_cross_nonneg (ac_stable_pencil p D k hD hb) x,
    derivative_cross_nonneg (bc_stable_pencil p D k hD (by omega)) x⟩

end Schett.KernelRealPencils
