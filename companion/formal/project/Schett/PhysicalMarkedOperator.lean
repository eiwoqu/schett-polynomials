import Schett.PhysicalOperatorSymbol
import Schett.PhysicalSymbolStability
import Schett.RHPFiniteSymbolTransfer

/-! The actual marked operator and its exact finite shifted-box action. -/
namespace Schett.PhysicalMarkedOperator

open Polynomial Finset
open Schett.FiniteSymbolTransfer Schett.PhysicalFlow Schett.PhysicalOperatorSymbol
open Schett.FiniteCoefficientFunctional

noncomputable def spectralM (q : ℝ) (n : ℤ) : ℂ[X] :=
  match n with
  | .ofNat k=>M q k
  | .negSucc _=>0

noncomputable def applyM (p : ℕ) (q : ℝ) (n : ℤ) (f : ℂ[X]) : ℂ[X] :=
  applySymbol p (spectralM q n) f

@[simp] theorem applyM_nat (p : ℕ) (q : ℝ) (n : ℕ) (f : ℂ[X]) :
    applyM p q (n : ℤ) f=applySymbol p (M q n) f := rfl

theorem applyM_add (p : ℕ) (q : ℝ) (n : ℤ) (f g : ℂ[X]) :
    applyM p q n (f+g)=applyM p q n f+applyM p q n g := by
  simp [applyM, applySymbol]

theorem applyM_C_mul (p : ℕ) (q : ℝ) (n : ℤ) (a : ℂ) (f : ℂ[X]) :
    applyM p q n (C a*f)=C a*applyM p q n f := by
  simpa only [applyM, applySymbol, Polynomial.smul_eq_C_mul] using
    (Polynomial.aeval (vectorFieldLinear p) (spectralM q n)).map_smul a f

noncomputable def clearedSeed (p : ℕ) (rho u : ℂ) : ℂ[X] :=
  (C (rho+u)+C (1+rho*u)*X)^p

theorem eval_apply_flowSeed (β p n : ℕ) (u rho : ℂ) :
    (apply β n (flowSeed p u)).eval rho=apply β n (clearedSeed p rho u) := by
  have h := map_apply β n (Polynomial.evalRingHom rho) (flowSeed p u)
  simp only [flowSeed, Polynomial.map_pow, Polynomial.map_add, Polynomial.map_mul,
    Polynomial.map_C, Polynomial.map_X, Polynomial.coe_evalRingHom, Polynomial.eval_add,
    Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_C, Polynomial.eval_one] at h
  simpa only [flowSeed, clearedSeed, mul_comm u rho] using h

theorem flow_eval_same (p : ℕ) (n : ℤ) (u rho : ℂ) :
    (applyM p (p : ℝ) n ((X+C u)^p)).eval rho=L p n (clearedSeed p rho u) := by
  cases n with
  | ofNat k =>
    simp only [Int.ofNat_eq_natCast, applyM_nat, L_nat]
    rw [flow_same_weight]
    exact eval_apply_flowSeed p p k u rho
  | negSucc k => simp [applyM, spectralM, applySymbol, L]

theorem flow_eval_shifted (p : ℕ) (n : ℤ) (u rho : ℂ) :
    (applyM p ((p : ℝ)+2) n ((X+C u)^p)).eval rho=L (p+1) n (clearedSeed p rho u) := by
  cases n with
  | ofNat k =>
    simp only [Int.ofNat_eq_natCast, applyM_nat, L_nat]
    rw [flow_shifted_weight]
    exact eval_apply_flowSeed (p+1) p k u rho
  | negSucc k => simp [applyM, spectralM, applySymbol, L]

/-- Actual manuscript operator on h and L, before any symbol evaluation.
The marker support is bounded by m and b0=m+1. -/
noncomputable def markedOperator (p m c : ℕ) (a0 : ℂ)
    (h ell : (ℂ[X])[X]) : ℂ[X] :=
  ∑ k∈range (m+1), (
    C (a0+2*(k : ℂ))*applyM p (p : ℝ) ((c : ℤ)-(k : ℤ)) (h.coeff k)+
    C (2*(((m+1 : ℕ) : ℂ)-(k : ℂ)))*
      applyM p ((p : ℝ)+2) ((c : ℤ)-(k : ℤ)-2) (h.coeff k)+
    applyM p ((p : ℝ)+2) ((c : ℤ)-(k : ℤ)-1) (ell.coeff k))

/-- The rho/lambda part of the finite shifted-box input. -/
noncomputable def boxLayer (p m : ℕ) (u v : ℂ) : (ℂ[X])[X] :=
  C ((X+C u : ℂ[X])^p)*(X+C (C v))^m

theorem coeff_boxLayer (p m k : ℕ) (u v : ℂ) :
    (boxLayer p m u v).coeff k=
      C ((m.choose k : ℂ)*v^(m-k))*(X+C u)^p := by
  unfold boxLayer
  rw [coeff_C_mul, coeff_X_add_C_pow]
  simp only [map_mul, map_pow, Polynomial.C_eq_natCast]
  ring

theorem coeff_scaled_boxLayer (p m k : ℕ) (u v w : ℂ) :
    (C (C w)*boxLayer p m u v).coeff k=
      C (w*(m.choose k : ℂ)*v^(m-k))*(X+C u)^p := by
  rw [coeff_C_mul, coeff_boxLayer]
  simp only [map_mul]
  ring

/-- Weighted coefficient convolution, including every negative extraction index. -/
theorem L_X_pow_mul {S : Type*} [CommRing S] (p : ℕ) (n : ℤ) (k : ℕ) (f : S[X]) :
    L p n (X^k*f)=L p (n-(k : ℤ)) f := by
  induction k generalizing n with
  | zero => simp
  | succ k ih =>
    have hpow : X^(k+1)*f=X*(X^k*f) := by rw [pow_succ]; ring
    rw [hpow, L_X_mul, ih]
    rw [show n-1-(k : ℤ)=n-((k+1 : ℕ) : ℤ) by omega]

theorem L_mul_expansion {S : Type*} [CommRing S] (p : ℕ) (n : ℤ) (m : ℕ)
    (A B : S[X]) (hB : B.natDegree ≤ m) :
    L p n (A*B)=∑ k∈range (m+1), B.coeff k*L p (n-(k : ℤ)) A := by
  have hrepr := B.as_sum_range_C_mul_X_pow' (n:=m+1) (by omega)
  conv_lhs => rw [hrepr]
  rw [Finset.mul_sum, L_sum]
  apply Finset.sum_congr rfl
  intro k hk
  rw [show A*(C (B.coeff k)*X^k)=C (B.coeff k)*(X^k*A) by ring,
    L_C_mul, L_X_pow_mul]

theorem theta_degree_le (m : ℕ) (B : ℂ[X]) (hB : B.natDegree ≤ m) :
    (theta B).natDegree ≤ m := by
  apply natDegree_le_of_degree_le
  apply (degree_le_iff_coeff_zero _ _).mpr
  intro k hk
  have hmk : m<k := by exact_mod_cast hk
  rw [theta, Schett.KernelEuler.coeff_X_derivative,
    coeff_eq_zero_of_natDegree_lt (hB.trans_lt hmk), mul_zero]

noncomputable def core0 (p m c : ℕ) (a0 : ℂ) (A B : ℂ[X]) : ℂ :=
  a0*L p (c : ℤ) (A*B)+2*L p (c : ℤ) (A*theta B)+
    2*((m+1 : ℕ) : ℂ)*L (p+1) ((c : ℤ)-2) (A*B)-
    2*L (p+1) ((c : ℤ)-2) (A*theta B)

noncomputable def core1 (p c : ℕ) (A B : ℂ[X]) : ℂ :=
  L (p+1) ((c : ℤ)-1) (A*B)

theorem core0_layer_sum (p m c : ℕ) (a0 : ℂ) (A B : ℂ[X]) (hB : B.natDegree ≤ m) :
    core0 p m c a0 A B=∑ k∈range (m+1), B.coeff k*
      ((a0+2*(k : ℂ))*L p ((c : ℤ)-(k : ℤ)) A+
        2*(((m+1 : ℕ) : ℂ)-(k : ℂ))*L (p+1) ((c : ℤ)-(k : ℤ)-2) A) := by
  unfold core0
  rw [L_mul_expansion p _ m A B hB,
    L_mul_expansion p _ m A (theta B) (theta_degree_le m B hB),
    L_mul_expansion (p+1) _ m A B hB,
    L_mul_expansion (p+1) _ m A (theta B) (theta_degree_le m B hB)]
  simp only [theta, Schett.KernelEuler.coeff_X_derivative, Finset.mul_sum]
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro k hk
  rw [show (c : ℤ)-2-(k : ℤ)=(c : ℤ)-(k : ℤ)-2 by omega]
  ring

theorem core1_layer_sum (p m c : ℕ) (A B : ℂ[X]) (hB : B.natDegree ≤ m) :
    core1 p c A B=∑ k∈range (m+1), B.coeff k*L (p+1) ((c : ℤ)-(k : ℤ)-1) A := by
  unfold core1
  rw [L_mul_expansion (p+1) _ m A B hB]
  apply Finset.sum_congr rfl
  intro k hk
  rw [show (c : ℤ)-1-(k : ℤ)=(c : ℤ)-(k : ℤ)-1 by omega]

/-- Exact action on the shifted box, still in cleared polynomial coordinates. -/
theorem marked_box_eq_core (p m c : ℕ) (a0 rho u v w : ℂ) :
    (markedOperator p m c a0 (C (C w)*boxLayer p m u v) (boxLayer p m u v)).eval rho=
      w*core0 p m c a0 (clearedSeed p rho u) ((X+C v)^m)+
        core1 p c (clearedSeed p rho u) ((X+C v)^m) := by
  have hdegree : ((X+C v)^m).natDegree ≤ m := natDegree_shifted_pow_le v m
  rw [core0_layer_sum p m c a0 _ _ hdegree, core1_layer_sum p m c _ _ hdegree,
    Finset.mul_sum, ← Finset.sum_add_distrib]
  simp only [markedOperator, Polynomial.eval_finsetSum]
  apply Finset.sum_congr rfl
  intro k hk
  rw [coeff_scaled_boxLayer, coeff_boxLayer, applyM_C_mul, applyM_C_mul, applyM_C_mul]
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
    flow_eval_same, flow_eval_shifted, coeff_X_add_C_pow]
  ring

theorem theta_C_mul (a : ℂ) (B : ℂ[X]) : theta (C a*B)=C a*theta B := by
  simp only [theta, Polynomial.derivative_mul, Polynomial.derivative_C, zero_mul, zero_add]
  ring

theorem core0_scale (p m c : ℕ) (a0 a b : ℂ) (A B : ℂ[X]) :
    core0 p m c a0 (C a*A) (C b*B)=a*b*core0 p m c a0 A B := by
  have hAB : (C a*A)*(C b*B)=C (a*b)*(A*B) := by rw [map_mul]; ring
  have htheta : (C a*A)*theta (C b*B)=C (a*b)*(A*theta B) := by
    rw [theta_C_mul, map_mul]
    ring
  simp only [core0, hAB, htheta, L_C_mul]
  ring

theorem core1_scale (p c : ℕ) (a b : ℂ) (A B : ℂ[X]) :
    core1 p c (C a*A) (C b*B)=a*b*core1 p c A B := by
  have hAB : (C a*A)*(C b*B)=C (a*b)*(A*B) := by rw [map_mul]; ring
  simp only [core1, hAB, L_C_mul]

theorem clearedSeed_factor (p : ℕ) (rho u : ℂ) (h : rho+u≠0) :
    clearedSeed p rho u=C ((rho+u)^p)*seed p ((1+rho*u)/(rho+u)) := by
  let a := rho+u
  let b := 1+rho*u
  have hab : a*(b/a)=b := by dsimp [a, b]; field_simp
  have hbase : C a+C b*X=C a*(1+C (b/a)*X) := by
    calc
      _ = C a+C (a*(b/a))*X := by rw [hab]
      _ = _ := by rw [map_mul]; ring
  change (C a+C b*X)^p=C (a^p)*(1+C (b/a)*X)^p
  rw [hbase, mul_pow, ← map_pow]

theorem boxMarker_factor (m : ℕ) (v : ℂ) (hv : v≠0) :
    (X+C v)^m=C (v^m)*T (fun _ : Fin m=>v⁻¹) := by
  have hbase : (X+C v : ℂ[X])=C v*(1+C v⁻¹*X) := by
    rw [mul_add, mul_one, ← mul_assoc, ← map_mul, mul_inv_cancel₀ hv, map_one, one_mul]
    ring
  have hT : T (fun _ : Fin m=>v⁻¹)=(1+C v⁻¹*X)^m := by simp [T]
  rw [hT, hbase, mul_pow, ← map_pow]

theorem core0_product (p m c : ℕ) (a0 V : ℂ) (t : Fin m→ℂ) :
    core0 p m c a0 (seed p V) (T t)=P0 p c a0 V t := by
  simp only [core0, P0, H0, Fintype.card_fin]

theorem core1_product {σ : Type*} [Fintype σ] (p c : ℕ) (V : ℂ) (t : σ→ℂ) :
    core1 p c (seed p V) (T t)=P1 p c V t := rfl

/-- The exact finite shifted-box symbol of the actual marked operator.
Every parameter is retained. Denominators occur only in the displayed
Möbius coordinates, under explicit nonzero hypotheses. -/
theorem marked_box_symbol (p m c : ℕ) (a0 rho u v w : ℂ)
    (hrhou : rho+u≠0) (hv : v≠0) :
    (markedOperator p m c a0 (C (C w)*boxLayer p m u v) (boxLayer p m u v)).eval rho=
      (rho+u)^p*v^m*(w*P0 p c a0 ((1+rho*u)/(rho+u)) (fun _ : Fin m=>v⁻¹)+
        P1 p c ((1+rho*u)/(rho+u)) (fun _ : Fin m=>v⁻¹)) := by
  rw [marked_box_eq_core, clearedSeed_factor p rho u hrhou, boxMarker_factor m v hv,
    core0_scale, core1_scale, core0_product, core1_product]
  ring

abbrev FullInput := ((ℂ[X])[X])[X]

/-- The actual operator on the full marked source h+y*ell. -/
noncomputable def markedFull (p m c : ℕ) (a0 : ℂ) (F : FullInput) : ℂ[X] :=
  markedOperator p m c a0 (F.coeff 0) (F.coeff 1)

noncomputable def markedFullLinear (p m c : ℕ) (a0 : ℂ) : FullInput→ₗ[ℂ]ℂ[X] where
  toFun F:=markedFull p m c a0 F
  map_add' F G:=by
    unfold markedFull markedOperator
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro k hk
    simp only [coeff_add, applyM_add, mul_add]
    ring
  map_smul' a F:=by
    unfold markedFull markedOperator
    simp only [coeff_smul, RingHom.id_apply]
    simp only [Polynomial.smul_eq_C_mul, applyM_C_mul, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k hk
    ring

/-- Nested-polynomial form of (rho+u)^p(lambda+v)^m(y+w). -/
noncomputable def fullBox (p m : ℕ) (u v w : ℂ) : FullInput :=
  C (boxLayer p m u v)*(X+C (C (C w)))

theorem fullBox_coeff_zero (p m : ℕ) (u v w : ℂ) :
    (fullBox p m u v w).coeff 0=C (C w)*boxLayer p m u v := by
  simp only [fullBox, coeff_C_mul, coeff_add, coeff_X_zero, coeff_C_zero, zero_add]
  ring

theorem fullBox_coeff_one (p m : ℕ) (u v w : ℂ) :
    (fullBox p m u v w).coeff 1=boxLayer p m u v := by
  simp [fullBox]

/-- Canonical source order is rho, lambda, y. -/
noncomputable def sourceToNested : MvPolynomial (Fin 3) ℂ→ₐ[ℂ]FullInput :=
  MvPolynomial.aeval (fun i=>if i=0 then C (C (X : ℂ[X]))
    else if i=1 then C (X : (ℂ[X])[X]) else (X : FullInput))

noncomputable def operatorMap (p m c : ℕ) (a0 : ℂ) :
    MvPolynomial (Fin 3) ℂ→ₗ[ℂ]MvPolynomial (Fin 1) ℂ :=
  (MvPolynomial.uniqueAlgEquiv ℂ (Fin 1)).symm.toLinearMap.comp
    ((markedFullLinear p m c a0).comp sourceToNested.toLinearMap)

/-- Actual source degree box, in rho/lambda/y order. -/
def boxDegree (p m : ℕ) (i : Fin 3) : ℕ := if i=0 then p else if i=1 then m else 1

open RealRooted.BorceaBranden

theorem sourceToNested_shiftedBox (p m : ℕ) (w : Fin 3→ℂ) :
    sourceToNested (shiftedBoxPolynomial (boxDegree p m) w).1=fullBox p m (w 0) (w 1) (w 2) := by
  rw [shiftedBoxPolynomial_eq_prod, map_prod]
  simp only [Fin.prod_univ_succ]
  simp [sourceToNested, boxDegree, fullBox, boxLayer, map_pow, map_add, map_mul,
    Polynomial.algebraMap_apply]
  ring

/-- Univariate output embedding retains its exact evaluation. -/
theorem eval_output (x : Fin 1→ℂ) (f : ℂ[X]) :
    MvPolynomial.eval x ((MvPolynomial.uniqueAlgEquiv ℂ (Fin 1)).symm f)=f.eval (x 0) := by
  simpa only [MvPolynomial.eval, MvPolynomial.coe_eval₂Hom, Polynomial.eval, show (default : Fin 1)=0 by decide] using
    (MvPolynomial.eval₂_uniqueAlgEquiv_symm (f:=f) (φ:=RingHom.id ℂ) (a:=x))

theorem operatorMap_shiftedBox_eval (p m c : ℕ) (a0 : ℂ)
    (x : Fin 1→ℂ) (w : Fin 3→ℂ) (hrhou : x 0+w 0≠0) (hv : w 1≠0) :
    MvPolynomial.eval x (operatorMap p m c a0 (shiftedBoxPolynomial (boxDegree p m) w).1)=
      (x 0+w 0)^p*(w 1)^m*
        (w 2*P0 p c a0 ((1+x 0*w 0)/(x 0+w 0)) (fun _ : Fin m=>(w 1)⁻¹)+
          P1 p c ((1+x 0*w 0)/(x 0+w 0)) (fun _ : Fin m=>(w 1)⁻¹)) := by
  change MvPolynomial.eval x ((MvPolynomial.uniqueAlgEquiv ℂ (Fin 1)).symm
    (markedFull p m c a0 (sourceToNested (shiftedBoxPolynomial (boxDegree p m) w).1)))=_
  rw [eval_output, sourceToNested_shiftedBox]
  change (markedOperator p m c a0 ((fullBox p m (w 0) (w 1) (w 2)).coeff 0)
    ((fullBox p m (w 0) (w 1) (w 2)).coeff 1)).eval (x 0)=_
  rw [fullBox_coeff_zero, fullBox_coeff_one, marked_box_symbol p m c a0 (x 0) (w 0) (w 1) (w 2) hrhou hv]

/-- The symbol of the actual marked operator is jointly RHP nonzero, with no
symbol formula or ratio premise supplied by the caller. -/
theorem operatorMap_symbol_ne_zero (p m c : ℕ) (hc : 1≤c) (hstrong : 2*(m+1)≤p)
    (a0 : ℝ) (ha0 : 0≤a0) (x : Fin 1→ℂ) (hx : ∀ i, 0<(x i).re)
    (w : Fin 3→ℂ) (hw : ∀ i, 0<(w i).re) :
    MvPolynomial.eval x (operatorMap p m c (a0 : ℂ) (shiftedBoxPolynomial (boxDegree p m) w).1)≠0 := by
  have hsum : x 0+w 0≠0 := by
    intro h
    have hr := congrArg Complex.re h
    simp only [Complex.add_re, Complex.zero_re] at hr
    linarith [hx 0, hw 0]
  have hv : w 1≠0 := by intro h; simpa [h] using hw 1
  have hy : w 2≠0 := by intro h; simpa [h] using hw 2
  rw [operatorMap_shiftedBox_eval p m c (a0 : ℂ) x w hsum hv]
  apply mul_ne_zero (mul_ne_zero (pow_ne_zero _ hsum) (pow_ne_zero _ hv))
  have hV : 0<((1+x 0*w 0)/(x 0+w 0)).re := by
    simpa only [mul_comm (w 0) (x 0)] using
      Schett.FiniteDifferentialTransfer.positive_real_fraction (x 0) (w 0) (hx 0) (hw 0).le
  have ht : ∀ _i : Fin m, 0<((w 1)⁻¹).re := fun _=>
    Schett.MeixnerPositiveRatios.inv_re_pos _ (hw 1)
  have hY : 0<((w 2)⁻¹).re := Schett.MeixnerPositiveRatios.inv_re_pos _ (hw 2)
  have hs := Schett.PhysicalSymbolStability.full_symbol_ne_zero p c hc
    (by simpa only [Fintype.card_fin] using hstrong) a0 ha0 _ hV
    (fun _ : Fin m=>(w 1)⁻¹) ht ((w 2)⁻¹) hY
  have heq : w 2*P0 p c (a0 : ℂ) ((1+x 0*w 0)/(x 0+w 0)) (fun _ : Fin m=>(w 1)⁻¹)+
      P1 p c ((1+x 0*w 0)/(x 0+w 0)) (fun _ : Fin m=>(w 1)⁻¹)=
      w 2*(P0 p c (a0 : ℂ) ((1+x 0*w 0)/(x 0+w 0)) (fun _ : Fin m=>(w 1)⁻¹)+
        (w 2)⁻¹*P1 p c ((1+x 0*w 0)/(x 0+w 0)) (fun _ : Fin m=>(w 1)⁻¹)) := by
    rw [mul_add, ← mul_assoc, mul_inv_cancel₀ hy, one_mul]
  rw [heq]
  exact mul_ne_zero hy hs

/-- Full degree-box preservation for the actual marked manuscript operator. -/
theorem marked_preserves_stability (p m c : ℕ) (hc : 1≤c) (hstrong : 2*(m+1)≤p)
    (a0 : ℝ) (ha0 : 0≤a0) (F : MvPolynomial (Fin 3) ℂ)
    (hdegree : F∈MvPolynomial.degreeOfLE (Fin 3) ℂ (boxDegree p m))
    (hF : Schett.FiniteCoefficientFunctional.MvRightHalfPlaneStable F) :
    Schett.FiniteCoefficientFunctional.MvRightHalfPlaneStableOrZero
      (operatorMap p m c (a0 : ℂ) F) := by
  exact Schett.RHPFiniteSymbolTransfer.finiteSymbol_preserves_RHP (boxDegree p m)
    (operatorMap p m c (a0 : ℂ)) (operatorMap_symbol_ne_zero p m c hc hstrong a0 ha0) F hdegree hF

theorem applyM_neg (p : ℕ) (q : ℝ) (n : ℤ) (hn : n<0) (f : ℂ[X]) :
    applyM p q n f=0 := by
  cases n with
  | ofNat k => simp only [Int.ofNat_eq_natCast] at hn; omega
  | negSucc k => simp [applyM, spectralM, applySymbol]

@[simp] theorem applyM_zero (p : ℕ) (q : ℝ) (f : ℂ[X]) : applyM p q 0 f=f := by
  change applySymbol p (M q 0) f=f
  simp [M]

/-- The actual zero-index operator, before any stability argument. -/
theorem markedOperator_zero (p m : ℕ) (a0 : ℂ) (h ell : (ℂ[X])[X]) :
    markedOperator p m 0 a0 h ell=C a0*h.coeff 0 := by
  unfold markedOperator
  rw [Finset.sum_eq_single 0]
  · simp only [Nat.cast_zero, mul_zero, add_zero, sub_zero, zero_sub, applyM_zero]
    rw [applyM_neg p ((p : ℝ)+2) (-2) (by decide),
      applyM_neg p ((p : ℝ)+2) (-1) (by decide)]
    simp
  · intro k hk hk0
    have hkpos : 0<k := by omega
    have h0 : (0 : ℤ)-(k : ℤ)<0 := by omega
    have h1 : (0 : ℤ)-(k : ℤ)-1<0 := by omega
    have h2 : (0 : ℤ)-(k : ℤ)-2<0 := by omega
    simp only [Nat.cast_zero]
    rw [applyM_neg p (p : ℝ) _ h0, applyM_neg p ((p : ℝ)+2) _ h2,
      applyM_neg p ((p : ℝ)+2) _ h1]
    simp
  · intro hnot
    exact False.elim (hnot (by simp))

theorem operatorMap_zero_index_eval (p m : ℕ) (a0 : ℂ)
    (x : Fin 1→ℂ) (w : Fin 3→ℂ) :
    MvPolynomial.eval x (operatorMap p m 0 a0 (shiftedBoxPolynomial (boxDegree p m) w).1)=
      a0*w 2*(w 1)^m*(x 0+w 0)^p := by
  change MvPolynomial.eval x ((MvPolynomial.uniqueAlgEquiv ℂ (Fin 1)).symm
    (markedFull p m 0 a0 (sourceToNested (shiftedBoxPolynomial (boxDegree p m) w).1)))=_
  rw [eval_output, sourceToNested_shiftedBox]
  change (markedOperator p m 0 a0 ((fullBox p m (w 0) (w 1) (w 2)).coeff 0)
    ((fullBox p m (w 0) (w 1) (w 2)).coeff 1)).eval (x 0)=_
  rw [markedOperator_zero, fullBox_coeff_zero, coeff_scaled_boxLayer]
  simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
    Polynomial.eval_add, Polynomial.eval_X, Nat.choose_zero_right, Nat.cast_one,
    mul_one, Nat.sub_zero]
  ring

theorem operatorMap_zero_zero (p m : ℕ) (F : MvPolynomial (Fin 3) ℂ) :
    operatorMap p m 0 0 F=0 := by
  change (MvPolynomial.uniqueAlgEquiv ℂ (Fin 1)).symm
    (markedOperator p m 0 0 ((sourceToNested F).coeff 0) ((sourceToNested F).coeff 1))=0
  rw [markedOperator_zero]
  simp

theorem operatorMap_zero_symbol_ne_zero (p m : ℕ) (a0 : ℂ) (ha0 : a0≠0)
    (x : Fin 1→ℂ) (hx : ∀ i, 0<(x i).re) (w : Fin 3→ℂ) (hw : ∀ i, 0<(w i).re) :
    MvPolynomial.eval x (operatorMap p m 0 a0 (shiftedBoxPolynomial (boxDegree p m) w).1)≠0 := by
  rw [operatorMap_zero_index_eval]
  have hv : w 1≠0 := by intro h; simpa [h] using hw 1
  have hy : w 2≠0 := by intro h; simpa [h] using hw 2
  have hsum : x 0+w 0≠0 := by
    intro h
    have hr := congrArg Complex.re h
    simp only [Complex.add_re, Complex.zero_re] at hr
    linarith [hx 0, hw 0]
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero ha0 hy) (pow_ne_zero _ hv)) (pow_ne_zero _ hsum)

/-- All extraction indices, including the actual zero operator at c=a0=0. -/
theorem marked_preserves_stability_all_indices (p m c : ℕ) (hstrong : 2*(m+1)≤p)
    (a0 : ℝ) (ha0 : 0≤a0) (F : MvPolynomial (Fin 3) ℂ)
    (hdegree : F∈MvPolynomial.degreeOfLE (Fin 3) ℂ (boxDegree p m))
    (hF : Schett.FiniteCoefficientFunctional.MvRightHalfPlaneStable F) :
    Schett.FiniteCoefficientFunctional.MvRightHalfPlaneStableOrZero
      (operatorMap p m c (a0 : ℂ) F) := by
  by_cases hc : c=0
  · subst c
    by_cases haeq : a0=0
    · subst a0
      exact Or.inl (by simpa only [Complex.ofReal_zero] using operatorMap_zero_zero p m F)
    · have haC : (a0 : ℂ)≠0 := by exact_mod_cast haeq
      exact Schett.RHPFiniteSymbolTransfer.finiteSymbol_preserves_RHP (boxDegree p m)
        (operatorMap p m 0 (a0 : ℂ)) (operatorMap_zero_symbol_ne_zero p m (a0 : ℂ) haC) F hdegree hF
  · exact marked_preserves_stability p m c (by omega) hstrong a0 ha0 F hdegree hF

/-- Exact polynomial output of the concrete multivariate operator map. -/
theorem operatorMap_toPolynomial (p m c : ℕ) (a0 : ℂ) (F : MvPolynomial (Fin 3) ℂ) :
    MvPolynomial.uniqueAlgEquiv ℂ (Fin 1) (operatorMap p m c a0 F)=
      markedFull p m c a0 (sourceToNested F) := by
  change (MvPolynomial.uniqueAlgEquiv ℂ (Fin 1))
    ((MvPolynomial.uniqueAlgEquiv ℂ (Fin 1)).symm (markedFull p m c a0 (sourceToNested F)))=_
  exact AlgEquiv.apply_symm_apply _ _

theorem eval_operatorMap (p m c : ℕ) (a0 : ℂ) (F : MvPolynomial (Fin 3) ℂ)
    (x : Fin 1→ℂ) :
    MvPolynomial.eval x (operatorMap p m c a0 F)=
      (markedFull p m c a0 (sourceToNested F)).eval (x 0) := by
  change MvPolynomial.eval x ((MvPolynomial.uniqueAlgEquiv ℂ (Fin 1)).symm
    (markedFull p m c a0 (sourceToNested F)))=_
  exact eval_output x _

end Schett.PhysicalMarkedOperator
