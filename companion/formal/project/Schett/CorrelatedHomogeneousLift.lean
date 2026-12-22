import Schett.HomogeneousMobiusSource
import Schett.RightHalfPlaneLogDerivative
import RealRooted.Mathlib.RingTheory.MvPolynomial.EulerIdentity

/-! Actual correlated polar lift of a homogeneous three-variable source. -/
namespace Schett.CorrelatedHomogeneousLift

open MvPolynomial
open Schett.FiniteCoefficientFunctional Schett.RightHalfPlaneLogDerivative

abbrev Bivar := Option Unit
noncomputable def rho : MvPolynomial Bivar ℂ := X none
noncomputable def marker : MvPolynomial Bivar ℂ := X (some ())
noncomputable def coordinates : Fin 3→MvPolynomial Bivar ℂ := ![rho^2,1,C 2*marker*rho]
noncomputable def pullback (F : MvPolynomial (Fin 3) ℂ) : MvPolynomial Bivar ℂ := aeval coordinates F
noncomputable def h (κ : Nat) (F : MvPolynomial (Fin 3) ℂ) : MvPolynomial Bivar ℂ := rho^κ*pullback F
noncomputable def j (κ γ : Nat) (F : MvPolynomial (Fin 3) ℂ) : MvPolynomial Bivar ℂ :=
  C (γ : ℂ)*rho^(κ-1)*pullback F+C 2*marker*rho^κ*pullback (pderiv 2 F)
noncomputable def L (K κ γ : Nat) (F : MvPolynomial (Fin 3) ℂ) : MvPolynomial Bivar ℂ :=
  (1-rho^2)*pderiv none (h κ F)+C ((2*(K+κ) : Nat) : ℂ)*rho*h κ F-(rho^2+1)*j κ γ F

@[simp] theorem pderiv_rho_rho : pderiv none rho=1 := by simp [rho]
@[simp] theorem pderiv_rho_marker : pderiv none marker=0 := by simp [marker]
@[simp] theorem pderiv_marker_rho : pderiv (some ()) rho=0 := by simp [rho]
@[simp] theorem pderiv_marker_marker : pderiv (some ()) marker=1 := by simp [marker]

 theorem pderiv_aeval {σ τ : Type*} [Fintype σ]
    (g : σ→MvPolynomial τ ℂ) (P : MvPolynomial σ ℂ) (d : τ) :
    pderiv d (aeval g P)=∑i : σ, aeval g (pderiv i P)*pderiv d (g i) := by
  classical
  change pderiv d (bind₁ g P)=∑i : σ, bind₁ g (pderiv i P)*pderiv d (g i)
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add P Q hP hQ => simp [hP,hQ,add_mul,Finset.sum_add_distrib]
  | mul_X P i hP =>
      simp only [map_mul, pderiv_mul]
      rw [hP]
      simp [pderiv_X,Pi.single_apply,apply_ite,Finset.mul_sum,mul_assoc,mul_comm]
      have hsum : (∑x : σ, if i=x then
          (g i*bind₁ g (pderiv x P)+bind₁ g P)*pderiv d (g x)
        else g i*(bind₁ g (pderiv x P)*pderiv d (g x)))=
          (∑x : σ, g i*(bind₁ g (pderiv x P)*pderiv d (g x)))+
            bind₁ g P*pderiv d (g i) := by
        calc
          _ = ∑x : σ, (g i*(bind₁ g (pderiv x P)*pderiv d (g x))+
              if i=x then bind₁ g P*pderiv d (g x) else 0) := by
            apply Finset.sum_congr rfl
            intro x hx
            split_ifs <;> ring
          _ = _ := by rw [Finset.sum_add_distrib]; simp
      exact hsum.symm

 theorem pullback_rho_derivative (F : MvPolynomial (Fin 3) ℂ) :
    pderiv none (pullback F)=C 2*rho*pullback (pderiv 0 F)+C 2*marker*pullback (pderiv 2 F) := by
  have hh := pderiv_aeval coordinates F none
  simpa [pullback,coordinates,Fin.sum_univ_succ,pderiv_pow,map_ofNat,
    mul_assoc,mul_left_comm,mul_comm] using hh

 theorem pullback_marker_derivative (F : MvPolynomial (Fin 3) ℂ) :
    pderiv (some ()) (pullback F)=C 2*rho*pullback (pderiv 2 F) := by
  have hh := pderiv_aeval coordinates F (some ())
  simpa [pullback,coordinates,Fin.sum_univ_succ,pderiv_pow,map_ofNat,
    mul_assoc,mul_left_comm,mul_comm] using hh

 theorem h_marker_derivative (κ : Nat) (F : MvPolynomial (Fin 3) ℂ) :
    pderiv (some ()) (h κ F)=C 2*rho^(κ+1)*pullback (pderiv 2 F) := by
  simp only [h,pderiv_mul,pderiv_pow,pderiv_marker_rho,mul_zero,zero_mul,zero_add,
    pullback_marker_derivative]
  rw [pow_succ]
  ring

/-- The apparent division by rho in j is removable also when kappa=0. -/
theorem j_numerator_identity (κ γ α : Nat) (hκ : κ=γ+α)
    (F : MvPolynomial (Fin 3) ℂ) :
    rho*j κ γ F=C (γ : ℂ)*h κ F+marker*pderiv (some ()) (h κ F) := by
  rw [h_marker_derivative]
  cases κ with
  | zero =>
      have hγ : γ=0 := by omega
      simp only [j,hγ,Nat.cast_zero,map_zero,zero_mul,h,pow_zero]
      ring
  | succ κ =>
      simp only [j,Nat.succ_sub_one,h,pow_succ]
      ring

 theorem pullback_euler (K : Nat) (F : MvPolynomial (Fin 3) ℂ) (hF : F.IsHomogeneous K) :
    C (K : ℂ)*pullback F=rho^2*pullback (pderiv 0 F)+pullback (pderiv 1 F)+
      C 2*marker*rho*pullback (pderiv 2 F) := by
  have he := congrArg (fun P : MvPolynomial (Fin 3) ℂ => pullback P)
    hF.eulerOperator_eq_C_mul
  simpa [pullback,eulerOperator,coordinates,Fin.sum_univ_succ,mul_assoc,add_assoc] using he.symm

 theorem eval_pullback (F : MvPolynomial (Fin 3) ℂ) (r t : ℂ) :
    eval (fun i=>Option.elim i r (fun _=>t)) (pullback F)=eval ![r^2,1,2*t*r] F := by
  have he : (eval (fun i=>Option.elim i r (fun _=>t))).comp
      (aeval coordinates).toRingHom=eval ![r^2,1,2*t*r] := by
    apply MvPolynomial.ringHom_ext
    · intro c
      simp
    · intro i
      fin_cases i <;> simp [coordinates,rho,marker]
  exact congrArg (fun φ=>φ F) he

 theorem eval_h_homogeneous (K κ : Nat) (F : MvPolynomial (Fin 3) ℂ)
    (hF : F.IsHomogeneous K) (r t : ℂ) (hr : r≠0) :
    eval (fun i=>Option.elim i r (fun _=>t)) (h κ F)=
      r^(K+κ)*eval ![r,r⁻¹,2*t] F := by
  have hcoords : ![r^2,1,2*t*r]=(fun i=>r*(![r,r⁻¹,2*t] i)) := by
    funext i
    fin_cases i <;> dsimp <;> field_simp
  rw [h,map_mul,eval_pow,show eval (fun i=>Option.elim i r (fun _=>t)) rho=r by simp [rho],
    eval_pullback,hcoords,hF.eval_smul,pow_add]
  ring

/-- Joint stability of actual h follows from the proved homogeneous source F. -/
theorem h_right_stable (K κ : Nat) (F : MvPolynomial (Fin 3) ℂ)
    (hhom : F.IsHomogeneous K) (hF : MvRightHalfPlaneStable F) :
    MvRightHalfPlaneStable (h κ F) := by
  intro z hz
  have hr := hz none
  have ht := hz (some ())
  have hr0 : z none≠0 := by intro he; simp only [he,Complex.zero_re] at hr; linarith
  have he : z=(fun i=>Option.elim i (z none) (fun _=>z (some ()))) := by
    funext i
    cases i with
    | none => rfl
    | some u => cases u; rfl
  rw [he,eval_h_homogeneous K κ F hhom _ _ hr0]
  apply mul_ne_zero (pow_ne_zero _ hr0)
  apply hF
  intro i
  fin_cases i
  · exact hr
  · change 0 < ((z none)⁻¹).re
    rw [Complex.inv_re]
    exact div_pos hr (Complex.normSq_pos.mpr hr0)
  · change 0 < (2*z (some ())).re
    simpa [Complex.mul_re] using mul_pos (by norm_num : (0 : ℝ) < 2) ht

@[simp] theorem pullback_add (F G : MvPolynomial (Fin 3) ℂ) :
    pullback (F+G)=pullback F+pullback G := by simp only [pullback,map_add]

 theorem h_rho_derivative (κ : Nat) (F : MvPolynomial (Fin 3) ℂ) :
    pderiv none (h κ F)=C (κ : ℂ)*rho^(κ-1)*pullback F+
      rho^κ*(C 2*rho*pullback (pderiv 0 F)+C 2*marker*pullback (pderiv 2 F)) := by
  simp only [h,pderiv_mul,pderiv_pow,pderiv_rho_rho,mul_one,pullback_rho_derivative,map_natCast]

/-- Exact polynomial form of the correlated source operator. -/
theorem L_expansion (K κ γ α : Nat) (hκ : κ=γ+α)
    (F : MvPolynomial (Fin 3) ℂ) (hF : F.IsHomogeneous K) :
    L K κ γ F=C (α : ℂ)*(rho^(κ-1)+rho^(κ+1))*pullback F+
      C 2*rho^(κ+1)*pullback (pderiv 0 F+pderiv 1 F) := by
  have he := pullback_euler K F hF
  have hv : pullback (pderiv 1 F)=C (K : ℂ)*pullback F-
      rho^2*pullback (pderiv 0 F)-C 2*marker*rho*pullback (pderiv 2 F) := by
    linear_combination -he
  have hnum : (κ : MvPolynomial Bivar ℂ)=(γ : MvPolynomial Bivar ℂ)+(α : MvPolynomial Bivar ℂ) := by
    exact_mod_cast hκ
  cases κ with
  | zero =>
      have hγ : γ=0 := by omega
      have hα : α=0 := by omega
      unfold L
      rw [h_rho_derivative, pullback_add]
      simp only [j,h,hγ,hα,Nat.cast_zero,map_zero,zero_mul,pow_zero,Nat.zero_add]
      rw [hv]
      push_cast
      simp only [map_add,map_mul,map_natCast,map_ofNat,map_zero]
      ring
  | succ κ =>
      unfold L
      rw [h_rho_derivative, pullback_add]
      simp only [j,h,Nat.succ_sub_one,pow_succ]
      rw [hv]
      push_cast at hnum ⊢
      simp only [map_add,map_mul,map_natCast,map_ofNat,map_one]
      linear_combination (rho^κ+rho^κ*rho^2)*pullback F*hnum

theorem pderiv_zero_of_homogeneous_zero (F : MvPolynomial (Fin 3) ℂ)
    (hF : F.IsHomogeneous 0) (i : Fin 3) : pderiv i F=0 := by
  rw [← totalDegree_zero_iff_isHomogeneous,totalDegree_eq_zero_iff_eq_C] at hF
  rw [hF,pderiv_C]

theorem pderiv_eval_smul (K : Nat) (F : MvPolynomial (Fin 3) ℂ)
    (hF : F.IsHomogeneous K) (i : Fin 3) (r : ℂ) (z : Fin 3→ℂ) :
    r*eval (fun k=>r*z k) (pderiv i F)=r^K*eval z (pderiv i F) := by
  cases K with
  | zero => rw [pderiv_zero_of_homogeneous_zero F hF i]; simp
  | succ K =>
      have hp := hF.pderiv (i:=i)
      rw [hp.eval_smul]
      simp only [Nat.succ_sub_one,pow_succ]
      ring

noncomputable def point (r t : ℂ) : Fin 3→ℂ := ![r,r⁻¹,2*t]

theorem scaled_coordinates (r t : ℂ) (hr : r≠0) :
    ![r^2,1,2*t*r]=(fun i=>r*point r t i) := by
  funext i
  fin_cases i <;> dsimp [point] <;> field_simp

theorem eval_pullback_homogeneous (K : Nat) (F : MvPolynomial (Fin 3) ℂ)
    (hF : F.IsHomogeneous K) (r t : ℂ) (hr : r≠0) :
    eval (fun i=>Option.elim i r (fun _=>t)) (pullback F)=r^K*eval (point r t) F := by
  rw [eval_pullback,scaled_coordinates r t hr,hF.eval_smul]

theorem eval_partial_pullback (K : Nat) (F : MvPolynomial (Fin 3) ℂ)
    (hF : F.IsHomogeneous K) (i : Fin 3) (r t : ℂ) (hr : r≠0) :
    r*eval (fun k=>Option.elim k r (fun _=>t)) (pullback (pderiv i F))=
      r^K*eval (point r t) (pderiv i F) := by
  rw [eval_pullback,scaled_coordinates r t hr]
  exact pderiv_eval_smul K F hF i r (point r t)

theorem eval_L_numerator (K κ γ α : Nat) (hκ : κ=γ+α)
    (F : MvPolynomial (Fin 3) ℂ) (hF : F.IsHomogeneous K) (r t : ℂ) (hr : r≠0) :
    r*eval (fun i=>Option.elim i r (fun _=>t)) (L K κ γ F)=
      r^(K+κ)*((α : ℂ)*(1+r^2)*eval (point r t) F+
        2*r*(eval (point r t) (pderiv 0 F)+eval (point r t) (pderiv 1 F))) := by
  have hU := eval_partial_pullback K F hF 0 r t hr
  have hV := eval_partial_pullback K F hF 1 r t hr
  rw [L_expansion K κ γ α hκ F hF]
  simp only [map_add,map_mul,eval_C,eval_pow,pullback_add]
  simp only [rho,eval_X,Option.elim_none]
  rw [eval_pullback_homogeneous K F hF r t hr]
  cases κ with
  | zero =>
      have hα : α=0 := by omega
      simp only [hα,Nat.cast_zero,zero_mul,zero_add,Nat.add_zero,pow_one]
      linear_combination (2*r)*(hU+hV)
  | succ κ =>
      simp only [Nat.succ_sub_one,pow_succ,pow_add]
      linear_combination (2*r^κ*r^2)*(hU+hV)

theorem L_div_h (K κ γ α : Nat) (hκ : κ=γ+α)
    (F : MvPolynomial (Fin 3) ℂ) (hF : F.IsHomogeneous K) (r t : ℂ)
    (hr : r≠0) (hFpoint : eval (point r t) F≠0) :
    eval (fun i=>Option.elim i r (fun _=>t)) (L K κ γ F)/
      eval (fun i=>Option.elim i r (fun _=>t)) (h κ F)=
        (α : ℂ)*(r+r⁻¹)+2*(eval (point r t) (pderiv 0 F)+
          eval (point r t) (pderiv 1 F))/eval (point r t) F := by
  rw [eval_h_homogeneous K κ F hF r t hr]
  apply (div_eq_iff (mul_ne_zero (pow_ne_zero _ hr) hFpoint)).mpr
  apply mul_left_cancel₀ hr
  calc
    _ = _ := eval_L_numerator K κ γ α hκ F hF r t hr
    _ = _ := by field_simp; ring

 theorem point_right (r t : ℂ) (hr : 0 < r.re) (ht : 0 < t.re) :
    ∀i : Fin 3, 0 < (point r t i).re := by
  have hr0 : r≠0 := by intro hz; simp only [hz,Complex.zero_re] at hr; linarith
  intro i
  fin_cases i
  · exact hr
  · change 0 < r⁻¹.re
    rw [Complex.inv_re]
    exact div_pos hr (Complex.normSq_pos.mpr hr0)
  · change 0 < (2*t).re
    simpa [Complex.mul_re] using mul_pos (by norm_num : (0 : ℝ) < 2) ht

/-- The actual correlated pair is jointly RHP stable; its ratio sign is
proved from the actual source coordinate logarithmic derivatives. -/
theorem pencil_right_stable (K κ γ α : Nat) (hκ : κ=γ+α)
    (F : MvPolynomial (Fin 3) ℂ) (hhom : F.IsHomogeneous K)
    (hF : MvRightHalfPlaneStable F) :
    MvRightHalfPlaneStable (rename some (h κ F)+X none*rename some (L K κ γ F)) := by
  apply stable_pencil_of_ratio _ _ (h_right_stable K κ F hhom hF)
  intro z hz
  have hr := hz none
  have ht := hz (some ())
  have hr0 : z none≠0 := by intro he; simp only [he,Complex.zero_re] at hr; linarith
  have hv := point_right _ _ hr ht
  have hU := coordinate_log_derivative_re_nonneg hF 0 (point (z none) (z (some ()))) hv
  have hV := coordinate_log_derivative_re_nonneg hF 1 (point (z none) (z (some ()))) hv
  have hzeta : z=(fun i=>Option.elim i (z none) (fun _=>z (some ()))) := by
    funext i
    cases i with
    | none => rfl
    | some u => cases u; rfl
  rw [hzeta,L_div_h K κ γ α hκ F hhom _ _ hr0 (hF _ hv)]
  rw [mul_div_assoc,add_div]
  simp only [Complex.add_re,Complex.mul_re,Complex.natCast_re,Complex.natCast_im,
    zero_mul,sub_zero,Complex.inv_re]
  norm_num only [show (2 : ℂ).re=2 by rfl, show (2 : ℂ).im=0 by rfl,zero_mul,sub_zero]
  have hinv : 0 ≤ (z none).re/Complex.normSq (z none) :=
    (div_pos hr (Complex.normSq_pos.mpr hr0)).le
  have hα : (0 : ℝ) ≤ (α : ℝ) := Nat.cast_nonneg α
  have hprod := mul_nonneg hα (add_nonneg hr.le hinv)
  nlinarith

theorem coordinates_rho_degree (i : Fin 3) : (coordinates i).degreeOf none ≤ 2 := by
  fin_cases i
  · simp [coordinates,rho]
  · simp [coordinates]
  · change (C 2*marker*rho).degreeOf none ≤ 2
    have hc : (C (2 : ℂ)*marker).degreeOf none ≤ 0 := by
      simpa [marker,degreeOf_X] using degreeOf_C_mul_le marker none (2 : ℂ)
    have hm := degreeOf_mul_le none (C (2 : ℂ)*marker) rho
    have hr : rho.degreeOf none=1 := by simp [rho]
    omega

theorem pullback_rho_degree (K : Nat) (F : MvPolynomial (Fin 3) ℂ) (hF : F.IsHomogeneous K) :
    (pullback F).degreeOf none ≤ 2*K :=
  Schett.HomogeneousMobiusSource.aeval_homogeneous_degree_le K 2 F hF coordinates none coordinates_rho_degree

theorem h_rho_degree (K κ : Nat) (F : MvPolynomial (Fin 3) ℂ) (hF : F.IsHomogeneous K) :
    (h κ F).degreeOf none ≤ κ+2*K := by
  have hs := pullback_rho_degree K F hF
  have hp : (rho^κ).degreeOf none=κ := by simp [rho]
  exact (degreeOf_mul_le none _ _).trans (by rw [hp]; omega)

theorem pderiv_degree_nonincrease {σ : Type*} (F : MvPolynomial σ ℂ) (i d : σ) :
    (pderiv i F).degreeOf d ≤ F.degreeOf d := by
  classical
  rw [degreeOf_le_iff]
  intro m hm
  have hc := mem_support_iff.mp hm
  rw [coeff_pderiv] at hc
  have hcoef : F.coeff (m+Finsupp.single i 1)≠0 := left_ne_zero_of_mul hc
  have hb := monomial_le_degreeOf d (mem_support_iff.mpr hcoef)
  simp only [Finsupp.add_apply,Finsupp.single_apply] at hb
  split_ifs at hb <;> omega

theorem pderiv_self_degree (F : MvPolynomial (Fin 3) ℂ) (i : Fin 3) :
    (pderiv i F).degreeOf i ≤ F.degreeOf i-1 := by
  classical
  rw [degreeOf_le_iff]
  intro m hm
  have hc := mem_support_iff.mp hm
  rw [coeff_pderiv] at hc
  have hcoef : F.coeff (m+Finsupp.single i 1)≠0 := left_ne_zero_of_mul hc
  have hb := monomial_le_degreeOf i (mem_support_iff.mpr hcoef)
  simp only [Finsupp.add_apply,Finsupp.single_eq_same] at hb
  omega

theorem pderiv_eq_zero_of_degree_zero (F : MvPolynomial (Fin 3) ℂ) (i : Fin 3)
    (hi : F.degreeOf i=0) : pderiv i F=0 := by
  classical
  ext m
  rw [coeff_pderiv]
  have hcoef : F.coeff (m+Finsupp.single i 1)=0 := by
    apply notMem_support_iff.mp
    apply notMem_support_of_degreeOf_lt i
    simp only [hi,Finsupp.add_apply,Finsupp.single_eq_same]
    omega
  simp only [hcoef,zero_mul]
  rfl

theorem j_rho_degree (K κ γ α : Nat) (hκ : κ=γ+α) (hR : 1 ≤ K+κ)
    (F : MvPolynomial (Fin 3) ℂ) (hF : F.IsHomogeneous K) :
    (j κ γ F).degreeOf none ≤ 2*(K+κ)-2 := by
  have hS := pullback_rho_degree K F hF
  have hfirst : (C (γ : ℂ)*rho^(κ-1)*pullback F).degreeOf none ≤ 2*(K+κ)-2 := by
    by_cases hγ : γ=0
    · simp [hγ]
    · have hκpos : 1 ≤ κ := by omega
      have hp : (C (γ : ℂ)*rho^(κ-1)).degreeOf none ≤ κ-1 := by
        simpa [rho,degreeOf_X] using degreeOf_C_mul_le (rho^(κ-1)) none (γ : ℂ)
      exact (degreeOf_mul_le none _ _).trans (by omega)
  have hsecond : (C 2*marker*rho^κ*pullback (pderiv 2 F)).degreeOf none ≤ 2*(K+κ)-2 := by
    cases K with
    | zero =>
        rw [pderiv_zero_of_homogeneous_zero F hF 2]
        simp [pullback]
    | succ K =>
        have hpartial := pullback_rho_degree K (pderiv 2 F)
          (by simpa only [Nat.succ_sub_one] using hF.pderiv (i:=2))
        have hbase : (C (2 : ℂ)*marker*rho^κ).degreeOf none ≤ κ := by
          have hc : (C (2 : ℂ)*marker).degreeOf none ≤ 0 := by
            simpa [marker,degreeOf_X] using degreeOf_C_mul_le marker none (2 : ℂ)
          have hm := degreeOf_mul_le none (C (2 : ℂ)*marker) (rho^κ)
          have hp : (rho^κ).degreeOf none=κ := by simp [rho]
          omega
        exact (degreeOf_mul_le none _ _).trans (by omega)
  exact (degreeOf_add_le none _ _).trans (max_le hfirst hsecond)

theorem jointField_formula (p : Nat) (H : MvPolynomial Bivar ℂ) :
    Schett.JointDifferentialTransfer.jointField p H=
      (1-rho^2)*pderiv none H+C (p : ℂ)*rho*H := by
  apply (MvPolynomial.optionEquivLeft ℂ Unit).injective
  simp only [Schett.JointDifferentialTransfer.jointField,AlgEquiv.apply_symm_apply,
    Schett.JointDifferentialTransfer.fieldOver,map_add,map_sub,map_mul,map_pow,map_one,
    rho,MvPolynomial.optionEquivLeft_X_none,
    MvPolynomial.optionEquivLeft_pderiv_none,map_natCast]

theorem L_rho_degree (K κ γ α : Nat) (hκ : κ=γ+α) (hR : 1 ≤ K+κ)
    (F : MvPolynomial (Fin 3) ℂ) (hF : F.IsHomogeneous K) :
    (L K κ γ F).degreeOf none ≤ 2*(K+κ) := by
  have hh : (h κ F).degreeOf none ≤ 2*(K+κ) := (h_rho_degree K κ F hF).trans (by omega)
  have hf := Schett.JointDifferentialTransfer.jointField_degree (2*(K+κ)) (h κ F) hh
  rw [jointField_formula] at hf
  have hj := j_rho_degree K κ γ α hκ hR F hF
  have hbase : (rho^2+1).degreeOf none ≤ 2 := by
    have hp : (rho^2).degreeOf none=2 := by simp [rho]
    have hd := degreeOf_add_le none (rho^2) 1
    rw [hp,degreeOf_one] at hd
    exact hd.trans (by omega)
  have hsub : ((rho^2+1)*j κ γ F).degreeOf none ≤ 2*(K+κ) :=
    (degreeOf_mul_le none _ _).trans (by omega)
  exact (degreeOf_sub_le none _ _).trans (max_le hf hsub)

theorem aeval_one_coordinate_degree_le {σ τ : Type*} [DecidableEq σ]
    (F : MvPolynomial σ ℂ) (g : σ→MvPolynomial τ ℂ) (i : σ) (d : τ)
    (hg : ∀k, (g k).degreeOf d ≤ if k=i then 1 else 0) :
    (aeval g F).degreeOf d ≤ F.degreeOf i := by
  classical
  conv_lhs => rw [F.as_sum]
  simp only [map_sum,MvPolynomial.aeval_monomial]
  apply (degreeOf_sum_le d _ _).trans
  apply Finset.sup_le
  intro m hm
  apply (degreeOf_mul_le d _ _).trans
  simp only [algebraMap_eq,degreeOf_C,zero_add]
  change (∏k∈m.support, (g k)^(m k)).degreeOf d ≤ F.degreeOf i
  apply (degreeOf_prod_le d _ _).trans
  calc
    ∑k∈m.support, ((g k)^(m k)).degreeOf d ≤ ∑k∈m.support, m k*(if k=i then 1 else 0) := by
      apply Finset.sum_le_sum
      intro k hk
      exact (degreeOf_pow_le d (g k) (m k)).trans (Nat.mul_le_mul_left _ (hg k))
    _ ≤ m i := by
      simp only [mul_ite,mul_one,mul_zero,Finset.sum_ite_eq']
      split_ifs <;> omega
    _ ≤ F.degreeOf i := monomial_le_degreeOf i hm

theorem coordinates_marker_degree (i : Fin 3) :
    (coordinates i).degreeOf (some ()) ≤ if i=2 then 1 else 0 := by
  fin_cases i
  · simpa [coordinates,rho,degreeOf_X] using degreeOf_pow_le (some ()) rho 2
  · simp [coordinates]
  · change (C 2*marker*rho).degreeOf (some ()) ≤ 1
    have hc : (C (2 : ℂ)*marker).degreeOf (some ()) ≤ 1 := by
      simpa [marker,degreeOf_X] using degreeOf_C_mul_le marker (some ()) (2 : ℂ)
    have hm := degreeOf_mul_le (some ()) (C (2 : ℂ)*marker) rho
    have hr : rho.degreeOf (some ())=0 := by simp [rho,degreeOf_X]
    omega

theorem pullback_marker_degree (F : MvPolynomial (Fin 3) ℂ) :
    (pullback F).degreeOf (some ()) ≤ F.degreeOf 2 :=
  aeval_one_coordinate_degree_le F coordinates 2 (some ()) coordinates_marker_degree

theorem h_marker_degree (κ m : Nat) (F : MvPolynomial (Fin 3) ℂ) (hF : F.degreeOf 2 ≤ m) :
    (h κ F).degreeOf (some ()) ≤ m := by
  have hs := (pullback_marker_degree F).trans hF
  have hp : (rho^κ).degreeOf (some ())=0 := by
    exact Nat.eq_zero_of_le_zero (by simpa [rho,degreeOf_X] using degreeOf_pow_le (some ()) rho κ)
  exact (degreeOf_mul_le (some ()) _ _).trans (by rw [hp]; omega)

theorem j_marker_degree (κ γ m : Nat) (F : MvPolynomial (Fin 3) ℂ) (hF : F.degreeOf 2 ≤ m) :
    (j κ γ F).degreeOf (some ()) ≤ m := by
  have hs := (pullback_marker_degree F).trans hF
  have hfirst : (C (γ : ℂ)*rho^(κ-1)*pullback F).degreeOf (some ()) ≤ m := by
    have hbase : (C (γ : ℂ)*rho^(κ-1)).degreeOf (some ()) ≤ 0 := by
      have hp : (rho^(κ-1)).degreeOf (some ()) ≤ 0 := by
        simpa [rho,degreeOf_X] using degreeOf_pow_le (some ()) rho (κ-1)
      exact (degreeOf_C_mul_le _ _ _).trans hp
    exact (degreeOf_mul_le (some ()) _ _).trans (by omega)
  have hsecond : (C 2*marker*rho^κ*pullback (pderiv 2 F)).degreeOf (some ()) ≤ m := by
    by_cases hm : m=0
    · have hd : F.degreeOf 2=0 := by omega
      rw [pderiv_eq_zero_of_degree_zero F 2 hd]
      simp [pullback]
    · have hpartial := (pullback_marker_degree (pderiv 2 F)).trans
        ((pderiv_self_degree F 2).trans (Nat.sub_le_sub_right hF 1))
      have hbase : (C (2 : ℂ)*marker*rho^κ).degreeOf (some ()) ≤ 1 := by
        have hc : (C (2 : ℂ)*marker).degreeOf (some ()) ≤ 1 := by
          simpa [marker,degreeOf_X] using degreeOf_C_mul_le marker (some ()) (2 : ℂ)
        have hp : (rho^κ).degreeOf (some ()) ≤ 0 := by
          simpa [rho,degreeOf_X] using degreeOf_pow_le (some ()) rho κ
        exact (degreeOf_mul_le (some ()) _ _).trans (by omega)
      exact (degreeOf_mul_le (some ()) _ _).trans (by omega)
  exact (degreeOf_add_le (some ()) _ _).trans (max_le hfirst hsecond)

theorem L_marker_degree (K κ γ m : Nat) (F : MvPolynomial (Fin 3) ℂ) (hF : F.degreeOf 2 ≤ m) :
    (L K κ γ F).degreeOf (some ()) ≤ m := by
  have hh := h_marker_degree κ m F hF
  have hj := j_marker_degree κ γ m F hF
  have hp := (pderiv_degree_nonincrease (h κ F) none (some ())).trans hh
  have hr : rho.degreeOf (some ())=0 := by simp [rho,degreeOf_X]
  have hr2 : (rho^2).degreeOf (some ())=0 :=
    Nat.eq_zero_of_le_zero ((degreeOf_pow_le (some ()) rho 2).trans (by omega))
  have hminus : (1-rho^2).degreeOf (some ()) ≤ 0 :=
    (degreeOf_sub_le _ _ _).trans (by simp [hr2])
  have hplus : (rho^2+1).degreeOf (some ()) ≤ 0 :=
    (degreeOf_add_le _ _ _).trans (by simp [hr2])
  have hc : (C ((2*(K+κ) : Nat) : ℂ)*rho).degreeOf (some ()) ≤ 0 := by
    simpa [hr] using degreeOf_C_mul_le rho (some ()) ((2*(K+κ) : Nat) : ℂ)
  have h1 : ((1-rho^2)*pderiv none (h κ F)).degreeOf (some ()) ≤ m :=
    (degreeOf_mul_le _ _ _).trans (by omega)
  have h2 : (C ((2*(K+κ) : Nat) : ℂ)*rho*h κ F).degreeOf (some ()) ≤ m :=
    (degreeOf_mul_le _ _ _).trans (by omega)
  have h3 : ((rho^2+1)*j κ γ F).degreeOf (some ()) ≤ m :=
    (degreeOf_mul_le _ _ _).trans (by omega)
  exact (degreeOf_sub_le _ _ _).trans (max_le ((degreeOf_add_le _ _ _).trans (max_le h1 h2)) h3)

end Schett.CorrelatedHomogeneousLift
