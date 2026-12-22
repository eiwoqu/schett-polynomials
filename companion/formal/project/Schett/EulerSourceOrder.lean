import RealRooted.Wronskian.Algebra
import Schett.BarrierAlgebra
import Mathlib.Tactic.LinearCombination

/-! A source-order implication from an Euler relation and two oriented
Wronskians. No ordering or simplicity of the individual roots is assumed. -/

namespace Schett.EulerSourceOrder

open Polynomial RealRooted Schett.BarrierAlgebra

theorem bc_pos_of_euler (a b c : ℝ[X]) (M β x : ℝ)
    (hM : 0<M) (hβ : 0≤β) (hx : 0<x) (ha : a.Splits)
    (heuler : X*a.derivative=C M*b-C β*a)
    (hWac : 0≤a.derivative.eval x*c.eval x-a.eval x*c.derivative.eval x)
    (hWbc : 0≤b.derivative.eval x*c.eval x-b.eval x*c.derivative.eval x)
    (hab : a.eval x*b.eval x<0) (hc : c.eval x≠0) :
    0<b.eval x*c.eval x := by
  have hode := congrArg (fun P : ℝ[X] => P.eval x) heuler
  simp only [eval_mul, eval_X, eval_sub, eval_C] at hode
  have hdode := congrArg (fun P : ℝ[X] => P.derivative.eval x) heuler
  simp only [derivative_mul, derivative_X, derivative_sub, derivative_C,
    zero_mul, one_mul, zero_add, eval_add, eval_mul, eval_X,
    eval_sub, eval_C] at hdode
  have hLag := laguerre_form_nonneg ha x
  have haa : a.eval x*a.derivative.eval x<0 := by
    have he := congrArg (fun t : ℝ => a.eval x*t) hode
    have hm := mul_neg_of_pos_of_neg hM hab
    have hp := mul_nonneg hβ (sq_nonneg (a.eval x))
    have hmul : x*(a.eval x*a.derivative.eval x)<0 := by nlinarith only [he, hm, hp]
    by_contra hn
    have := mul_nonneg (le_of_lt hx) (le_of_not_gt hn)
    linarith
  have hWab : 0<a.derivative.eval x*b.eval x-a.eval x*b.derivative.eval x := by
    have h1 := congrArg (fun t : ℝ => a.derivative.eval x*t) hode
    have h2 := congrArg (fun t : ℝ => a.eval x*t) hdode
    have hLagx := mul_nonneg (le_of_lt hx) hLag
    have hmul : 0<M*(a.derivative.eval x*b.eval x-a.eval x*b.derivative.eval x) := by
      nlinarith only [h1,h2,hLagx,haa]
    exact (mul_pos_iff_of_pos_left hM).mp hmul
  have hleft := add_nonneg (mul_nonneg (sq_nonneg (b.eval x)) hWac)
    (mul_nonneg (le_of_lt (neg_pos.mpr hab)) hWbc)
  have hprod : 0≤(b.eval x*c.eval x)*
      (a.derivative.eval x*b.eval x-a.eval x*b.derivative.eval x) := by
    nlinarith only [hleft]
  have hbc : 0≤b.eval x*c.eval x := (mul_nonneg_iff_of_pos_right hWab).mp hprod
  have hb : b.eval x≠0 := by intro hz; simp [hz] at hab
  exact lt_of_le_of_ne hbc (Ne.symm (mul_ne_zero hb hc))

theorem c_ne_zero_at_null (M L e h x a b c d : ℝ)
    (hM : 0<M) (hL : 0<L) (he : 0≤e) (hh : 0≤h)
    (hode : x*d=M*b-(h+1)*a)
    (hS : 0≤S M L e h x a b c d) (hnull : a*b+c^2=0)
    (hnot : ¬(a=0 ∧ b=0 ∧ c=0)) : c≠0 := by
  intro hc
  subst c
  have hab : a*b=0 := by simpa using hnull
  rcases mul_eq_zero.mp hab with ha | hb
  · subst a
    have hode' : x*d=M*b := by simpa using hode
    rw [S_at_a_c_zero M L e h x b d hode'] at hS
    have hMb : M*b=0 := by nlinarith only [hS,sq_nonneg (M*b)]
    have hb : b=0 := (mul_eq_zero.mp hMb).resolve_left (ne_of_gt hM)
    exact hnot ⟨rfl,hb,rfl⟩
  · subst b
    have hcoef : 0<h*e+L*(h+1) :=
      add_pos_of_nonneg_of_pos (mul_nonneg hh he) (mul_pos hL (by linarith))
    have hkey := congrArg (fun t : ℝ => L*a*t) hode
    have hsform : S M L e h x a 0 0 d=-(h*e+L*(h+1))*a^2 := by
      dsimp [S,U,V]
      nlinarith only [hkey]
    rw [hsform] at hS
    have ha2 : a^2=0 := by
      apply le_antisymm _ (sq_nonneg a)
      by_contra hn
      have := mul_pos hcoef (lt_of_not_ge hn)
      linarith
    have ha : a=0 := sq_eq_zero_iff.mp ha2
    exact hnot ⟨ha,rfl,rfl⟩

end Schett.EulerSourceOrder
