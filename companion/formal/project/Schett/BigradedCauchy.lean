import Schett.WeakTreeSeries

/-!
Locally finite graded classes and Cauchy products. Product fibers are actual
pairs of objects, classified by their uniquely determined two component grades.
-/
namespace Schett

noncomputable section

attribute [local instance] Classical.propDecidable
set_option backward.isDefEq.respectTransparency false

/-- An actual class graded by nonnegative monomial exponents, with finite grade fibers. -/
structure GradedClass (σ : Type*) where
  Carrier : Type
  grade : Carrier → (σ →₀ ℕ)
  finite_fiber : ∀ d, Finite {x : Carrier // grade x = d}

namespace GradedClass

abbrev Fiber {σ : Type*} (C : GradedClass σ) (d : σ →₀ ℕ) := {x : C.Carrier // C.grade x = d}

instance {σ : Type*} (C : GradedClass σ) (d : σ →₀ ℕ) : Finite (C.Fiber d) := C.finite_fiber d
noncomputable instance {σ : Type*} (C : GradedClass σ) (d : σ →₀ ℕ) : Fintype (C.Fiber d) :=
  Fintype.ofFinite _

/-- Splitting a grade of a pair is a proved disjoint classification, with no multiplicity. -/
noncomputable def pairFiberEquiv {σ : Type*} (C D : GradedClass σ) (d : σ →₀ ℕ) :
    {p : C.Carrier × D.Carrier // C.grade p.1 + D.grade p.2 = d} ≃
      Σ q : ↥(Finset.antidiagonal d), C.Fiber q.val.1 × D.Fiber q.val.2 where
  toFun p := ⟨⟨(C.grade p.val.1, D.grade p.val.2), Finset.mem_antidiagonal.mpr p.property⟩,
    ⟨p.val.1, rfl⟩, ⟨p.val.2, rfl⟩⟩
  invFun p := ⟨(p.2.1.val, p.2.2.val), by
    rw [p.2.1.property, p.2.2.property]
    exact Finset.mem_antidiagonal.mp p.1.property⟩
  left_inv p := by cases p; rfl
  right_inv p := by
    rcases p with ⟨⟨⟨a, b⟩, hab⟩, ⟨x, hx⟩, ⟨y, hy⟩⟩
    dsimp at hx hy
    subst a
    subst b
    rfl

/-- Product objects carry the sum of the two actual grades. -/
noncomputable def product {σ : Type*} (C D : GradedClass σ) : GradedClass σ where
  Carrier := C.Carrier × D.Carrier
  grade p := C.grade p.1 + D.grade p.2
  finite_fiber d := Finite.of_equiv
    (Σ q : ↥(Finset.antidiagonal d), C.Fiber q.val.1 × D.Fiber q.val.2)
    (C.pairFiberEquiv D d).symm

/-- Formal coefficients are finite actual-class sums. -/
noncomputable def series {σ R : Type*} [CommSemiring R] (C : GradedClass σ)
    (w : C.Carrier → R) : MvPowerSeries σ R := fun d => ∑ x : C.Fiber d, w x.val

@[simp] theorem coeff_series {σ R : Type*} [CommSemiring R] (C : GradedClass σ)
    (w : C.Carrier → R) (d : σ →₀ ℕ) :
    MvPowerSeries.coeff d (C.series w) = ∑ x : C.Fiber d, w x.val := rfl

/-- Weighted Cauchy multiplication follows from the actual pair-fiber equivalence. -/
theorem series_product {σ R : Type*} [CommSemiring R] (C D : GradedClass σ)
    (w : C.Carrier → R) (v : D.Carrier → R) :
    (C.product D).series (fun p => w p.1 * v p.2) = C.series w * D.series v := by
  classical
  apply MvPowerSeries.ext
  intro d
  letI : Fintype {p : C.Carrier × D.Carrier // C.grade p.1 + D.grade p.2 = d} :=
    inferInstanceAs (Fintype ((C.product D).Fiber d))
  rw [coeff_series, MvPowerSeries.coeff_mul]
  have hs := (C.pairFiberEquiv D d).symm.sum_comp
    (fun p : {p : C.Carrier × D.Carrier // C.grade p.1 + D.grade p.2 = d} => w p.val.1 * v p.val.2)
  change (∑ p : {p : C.Carrier × D.Carrier // C.grade p.1 + D.grade p.2 = d}, w p.val.1 * v p.val.2) = _
  rw [← hs]
  simp only [Fintype.sum_sigma, Fintype.sum_prod_type]
  rw [← Finset.sum_coe_sort (Finset.antidiagonal d)]
  apply Finset.sum_congr rfl
  intro q _
  change (∑ x : C.Fiber q.val.1, ∑ y : D.Fiber q.val.2, w x.val * v y.val) =
    (∑ x : C.Fiber q.val.1, w x.val) * (∑ y : D.Fiber q.val.2, v y.val)
  rw [Finset.sum_mul_sum]

end GradedClass
namespace GradedClass

/-- The empty ordered word, of grade zero. -/
noncomputable def unitClass (σ : Type*) : GradedClass σ where
  Carrier := PUnit
  grade _ := 0
  finite_fiber _ := inferInstance

theorem series_unit {σ R : Type*} [CommSemiring R] :
    (unitClass σ).series (fun _ => (1 : R)) = 1 := by
  classical
  apply MvPowerSeries.ext
  intro d
  by_cases hd : d = 0
  · subst d
    let e : (unitClass σ).Fiber 0 ≃ PUnit :=
      { toFun := fun x => x.val
        invFun := fun x => ⟨x, rfl⟩
        left_inv := fun x => Subtype.ext rfl
        right_inv := fun _ => rfl }
    rw [coeff_series]
    have hs := e.symm.sum_comp (fun _ : (unitClass σ).Fiber 0 => (1 : R))
    change (∑ _x : (unitClass σ).Fiber 0, (1 : R)) = _
    rw [← hs]
    simp
  · letI : IsEmpty ((unitClass σ).Fiber d) := ⟨fun x => hd x.property.symm⟩
    rw [coeff_series]
    simp [MvPowerSeries.coeff_one, hd]

/-- A fixed-length ordered word encoded as nested actual products. -/
noncomputable def word {σ : Type*} (C : GradedClass σ) : ℕ → GradedClass σ
  | 0 => unitClass σ
  | k + 1 => C.product (C.word k)

noncomputable def wordWeight {σ R : Type*} [CommMonoid R] (C : GradedClass σ)
    (w : C.Carrier → R) : ∀ k, (C.word k).Carrier → R
  | 0, _ => 1
  | k + 1, p => w p.1 * C.wordWeight w k p.2

/-- Class Cauchy multiplication proves powers by actual ordered products. -/
theorem series_word {σ R : Type*} [CommSemiring R] (C : GradedClass σ)
    (w : C.Carrier → R) (k : ℕ) :
    (C.word k).series (C.wordWeight w k) = C.series w ^ k := by
  induction k with
  | zero => exact (series_unit (σ := σ)).trans (pow_zero _).symm
  | succ k ih =>
    change (C.product (C.word k)).series (fun p => w p.1 * C.wordWeight w k p.2) = _
    rw [C.series_product (C.word k) w (C.wordWeight w k), ih, pow_succ']

noncomputable def wordList {σ : Type*} (C : GradedClass σ) :
    ∀ k, (C.word k).Carrier → List C.Carrier
  | 0, _ => []
  | k + 1, p => p.1 :: C.wordList k p.2

@[simp] theorem wordList_length {σ : Type*} (C : GradedClass σ) (k : ℕ) (p : (C.word k).Carrier) :
    (C.wordList k p).length = k := by
  induction k with
  | zero => rfl
  | succ k ih => exact congrArg Nat.succ (ih p.2)

theorem wordList_grade {σ : Type*} (C : GradedClass σ) (k : ℕ) (p : (C.word k).Carrier) :
    ((C.wordList k p).map C.grade).sum = (C.word k).grade p := by
  induction k with
  | zero => rfl
  | succ k ih =>
    change C.grade p.1 + ((C.wordList k p.2).map C.grade).sum = C.grade p.1 + (C.word k).grade p.2
    rw [ih]

theorem wordList_weight {σ R : Type*} [CommMonoid R] (C : GradedClass σ) (w : C.Carrier → R)
    (k : ℕ) (p : (C.word k).Carrier) :
    ((C.wordList k p).map w).prod = C.wordWeight w k p := by
  induction k with
  | zero => rfl
  | succ k ih =>
    change w p.1 * ((C.wordList k p.2).map w).prod = w p.1 * C.wordWeight w k p.2
    rw [ih]

theorem wordList_injective {σ : Type*} (C : GradedClass σ) (k : ℕ) :
    Function.Injective (C.wordList k) := by
  induction k with
  | zero => intro p q _; exact @Subsingleton.elim PUnit inferInstance p q
  | succ k ih =>
    intro p q he
    have hcons : p.1 :: C.wordList k p.2 = q.1 :: C.wordList k q.2 := he
    have hh := List.cons.inj hcons
    exact Prod.ext hh.1 (ih hh.2)

theorem wordList_surjective {σ : Type*} (C : GradedClass σ) (k : ℕ)
    (L : List C.Carrier) (hlen : L.length = k) : ∃ p : (C.word k).Carrier, C.wordList k p = L := by
  induction k generalizing L with
  | zero =>
    have he : L = [] := List.length_eq_zero_iff.mp hlen
    exact ⟨PUnit.unit, he.symm⟩
  | succ k ih =>
    cases L with
    | nil => simp at hlen
    | cons x L =>
      have ht : L.length = k := Nat.succ.inj hlen
      obtain ⟨p, hp⟩ := ih L ht
      exact ⟨(x, p), congrArg (List.cons x) hp⟩

/-- Fixed-length actual lists, with their actual sum of object grades. -/
abbrev ListFiber {σ : Type*} (C : GradedClass σ) (k : ℕ) (d : σ →₀ ℕ) :=
  {L : List C.Carrier // L.length = k ∧ (L.map C.grade).sum = d}

noncomputable def wordListFiberEquiv {σ : Type*} (C : GradedClass σ) (k : ℕ) (d : σ →₀ ℕ) :
    (C.word k).Fiber d ≃ C.ListFiber k d where
  toFun p := ⟨C.wordList k p.val, C.wordList_length k p.val, (C.wordList_grade k p.val).trans p.property⟩
  invFun L :=
    let p := Classical.choose (C.wordList_surjective k L.val L.property.1)
    ⟨p, by
      have hp := Classical.choose_spec (C.wordList_surjective k L.val L.property.1)
      rw [← C.wordList_grade k p, hp]
      exact L.property.2⟩
  left_inv p := by
    apply Subtype.ext
    apply C.wordList_injective k
    exact Classical.choose_spec (C.wordList_surjective k (C.wordList k p.val) (C.wordList_length k p.val))
  right_inv L := Subtype.ext (Classical.choose_spec (C.wordList_surjective k L.val L.property.1))

instance {σ : Type*} (C : GradedClass σ) (k : ℕ) (d : σ →₀ ℕ) : Finite (C.ListFiber k d) :=
  Finite.of_equiv ((C.word k).Fiber d) (C.wordListFiberEquiv k d)
noncomputable instance {σ : Type*} (C : GradedClass σ) (k : ℕ) (d : σ →₀ ℕ) : Fintype (C.ListFiber k d) :=
  Fintype.ofFinite _

/-- Every power coefficient enumerates actual ordered lists with no permutation or multiplicity factor. -/
theorem coeff_pow_eq_lists {σ R : Type*} [CommSemiring R] (C : GradedClass σ)
    (w : C.Carrier → R) (k : ℕ) (d : σ →₀ ℕ) :
    MvPowerSeries.coeff d (C.series w ^ k) = ∑ L : C.ListFiber k d, (L.val.map w).prod := by
  rw [← C.series_word w k, coeff_series]
  have hs := (C.wordListFiberEquiv k d).sum_comp (fun L : C.ListFiber k d => (L.val.map w).prod)
  rw [← hs]
  apply Finset.sum_congr rfl
  intro p _
  exact (C.wordList_weight w k p.val).symm

end GradedClass

namespace GradedClass

/-- Fixed lengths of two independent actual ordered lists with their combined grade. -/
abbrev PairListFiber {σ : Type*} (C D : GradedClass σ) (r s : ℕ) (d : σ →₀ ℕ) :=
  {P : List C.Carrier × List D.Carrier // P.1.length = r ∧ P.2.length = s ∧
    (P.1.map C.grade).sum + (P.2.map D.grade).sum = d}

noncomputable def pairListFiberEquiv {σ : Type*} (C D : GradedClass σ) (r s : ℕ) (d : σ →₀ ℕ) :
    ((C.word r).product (D.word s)).Fiber d ≃ C.PairListFiber D r s d where
  toFun p := ⟨(C.wordList r p.val.1, D.wordList s p.val.2),
    C.wordList_length r _, D.wordList_length s _, by
      rw [C.wordList_grade, D.wordList_grade]
      exact p.property⟩
  invFun P :=
    let x := Classical.choose (C.wordList_surjective r P.val.1 P.property.1)
    let y := Classical.choose (D.wordList_surjective s P.val.2 P.property.2.1)
    ⟨(x, y), by
      change (C.word r).grade x + (D.word s).grade y = d
      rw [← C.wordList_grade r x, ← D.wordList_grade s y,
        Classical.choose_spec (C.wordList_surjective r P.val.1 P.property.1),
        Classical.choose_spec (D.wordList_surjective s P.val.2 P.property.2.1)]
      exact P.property.2.2⟩
  left_inv p := by
    apply Subtype.ext
    apply Prod.ext
    · apply C.wordList_injective r
      exact Classical.choose_spec (C.wordList_surjective r (C.wordList r p.val.1) (C.wordList_length r _))
    · apply D.wordList_injective s
      exact Classical.choose_spec (D.wordList_surjective s (D.wordList s p.val.2) (D.wordList_length s _))
  right_inv P := Subtype.ext (Prod.ext
    (Classical.choose_spec (C.wordList_surjective r P.val.1 P.property.1))
    (Classical.choose_spec (D.wordList_surjective s P.val.2 P.property.2.1)))

instance {σ : Type*} (C D : GradedClass σ) (r s : ℕ) (d : σ →₀ ℕ) :
    Finite (C.PairListFiber D r s d) :=
  Finite.of_equiv (((C.word r).product (D.word s)).Fiber d) (C.pairListFiberEquiv D r s d)
noncomputable instance {σ : Type*} (C D : GradedClass σ) (r s : ℕ) (d : σ →₀ ℕ) :
    Fintype (C.PairListFiber D r s d) := Fintype.ofFinite _

/-- Product-of-powers coefficients enumerate the actual independent fixed-length blocks. -/
theorem coeff_pow_mul_pow_eq_pairLists {σ R : Type*} [CommSemiring R] (C D : GradedClass σ)
    (w : C.Carrier → R) (v : D.Carrier → R) (r s : ℕ) (d : σ →₀ ℕ) :
    MvPowerSeries.coeff d (C.series w ^ r * D.series v ^ s) =
      ∑ P : C.PairListFiber D r s d, (P.val.1.map w).prod * (P.val.2.map v).prod := by
  rw [← C.series_word w r, ← D.series_word v s,
    ← (C.word r).series_product (D.word s) (C.wordWeight w r) (D.wordWeight v s), coeff_series]
  have hs := (C.pairListFiberEquiv D r s d).sum_comp
    (fun P : C.PairListFiber D r s d => (P.val.1.map w).prod * (P.val.2.map v).prod)
  rw [← hs]
  apply Finset.sum_congr rfl
  intro p _
  change C.wordWeight w r p.val.1 * D.wordWeight v s p.val.2 =
    ((C.wordList r p.val.1).map w).prod * ((D.wordList s p.val.2).map v).prod
  rw [C.wordList_weight, D.wordList_weight]

end GradedClass

end
end Schett
