import Schett.ZeroOddCountIdentity
import Schett.CorrelatedSourceExpansion

/-! Literal polynomial seed transport for the B0 coefficient identity. -/
namespace Schett.ZeroOddCountSeedExpansion

open PowerSeries
open Schett.ZeroOddCountIdentity
open Schett.CorrelatedPhysicalSource Schett.ForestGood Schett.ThreeTypeGood
noncomputable section

/-- The spectator specialization followed by polynomial-to-series coercion. -/
def scalarSeriesHom (rho : ℂ) : MvPolynomial (Option Unit) ℂ→+*ℂ⟦X⟧ :=
  Polynomial.coeToPowerSeries.ringHom.comp
    ((Polynomial.mapRingHom (MvPolynomial.eval (fun _=>rho))).comp
      (MvPolynomial.optionEquivLeft ℂ Unit).toRingHom)

theorem scalarSeriesHom_eq (rho : ℂ) (F : MvPolynomial (Option Unit) ℂ) :
    scalarSeriesHom rho F=(scalarPolynomial rho F:ℂ⟦X⟧) := rfl

@[simp] theorem scalarSeriesHom_C (rho c : ℂ) :
    scalarSeriesHom rho (MvPolynomial.C c)=PowerSeries.C c := by
  simp [scalarSeriesHom]

@[simp] theorem scalarSeriesHom_z (rho : ℂ) :
    scalarSeriesHom rho (MvPolynomial.X (none : Option Unit))=PowerSeries.X := by
  simp [scalarSeriesHom]

@[simp] theorem scalarSeriesHom_rho (rho : ℂ) :
    scalarSeriesHom rho (MvPolynomial.X (some () : Option Unit))=PowerSeries.C rho := by
  simp [scalarSeriesHom]

theorem scalarSeriesHom_N (rho : ℂ) :
    scalarSeriesHom rho Schett.ZeroOddCountContraction.N=N rho := by
  simp [Schett.ZeroOddCountContraction.N,Schett.ZeroOddCountContraction.rho,
    Schett.ZeroOddCountContraction.z,N]

/-- Direct ring-hom transport of the actual polynomial seed. -/
theorem scalar_seed_series (rho : ℂ) (F : MvPolynomial (Fin 3) ℂ) :
    (scalarPolynomial rho (Schett.HomogeneousMobiusSource.seed F):ℂ⟦X⟧)=
      N rho*MvPolynomial.eval₂ PowerSeries.C
        ![(PowerSeries.C rho+X)^2,(1+PowerSeries.C rho*X)^2,2*X*N rho] F := by
  have he : (scalarSeriesHom rho).comp
      (MvPolynomial.aeval Schett.HomogeneousMobiusSource.coordinates).toRingHom=
      MvPolynomial.eval₂Hom PowerSeries.C
        ![(PowerSeries.C rho+X)^2,(1+PowerSeries.C rho*X)^2,2*X*N rho] := by
    apply MvPolynomial.ringHom_ext
    · intro c
      simp
    · intro i
      fin_cases i <;> simp [Schett.HomogeneousMobiusSource.coordinates,
        Schett.HomogeneousMobiusSource.a,Schett.HomogeneousMobiusSource.b,
        Schett.ZeroOddCountContraction.rho,Schett.ZeroOddCountContraction.z,scalarSeriesHom_N,map_ofNat]
  rw [← scalarSeriesHom_eq]
  simp only [Schett.HomogeneousMobiusSource.seed,map_mul,scalarSeriesHom_N,
    Schett.HomogeneousMobiusSource.pullback]
  exact congrArg (fun V:ℂ⟦X⟧=>N rho*V) (congrArg (fun ψ=>ψ F) he)

/-- The real source coefficients are mapped literally into the formal series. -/
theorem scalar_real_seed_series (rho : ℂ) (F : MvPolynomial (Fin 3) ℝ) :
    (scalarPolynomial rho (Schett.HomogeneousMobiusSource.seed (RealRooted.complexifyMv F)):ℂ⟦X⟧)=
      N rho*MvPolynomial.eval₂ (PowerSeries.C.comp Complex.ofRealHom)
        ![(PowerSeries.C rho+X)^2,(1+PowerSeries.C rho*X)^2,2*X*N rho] F := by
  rw [scalar_seed_series]
  simp only [RealRooted.complexifyMv,MvPolynomial.eval₂_map]

/-- Counts-index expansion of the effective degree-A+1 seed. All powers of
2 from the original two side sources and W=2zN combine to exactly 2^A. -/
theorem actual_seed_expansion (P φ : Polynomial ℝ) (A : ℕ) (rho : ℂ) :
    (scalarPolynomial rho (Schett.HomogeneousMobiusSource.seed
      (RealRooted.complexifyMv (extraction P φ A))):ℂ⟦X⟧)=
      ∑ t : Counts A,
        PowerSeries.C (((φ.coeff (t.val 0)*P.coeff (t.val 1)*P.coeff (t.val 2)):ℝ):ℂ)*
          (2:ℂ⟦X⟧)^A*X^(t.val 0)*(PowerSeries.C rho+X)^(2*t.val 1)*
          (1+PowerSeries.C rho*X)^(2*t.val 2)*N rho^(t.val 0+1) := by
  rw [scalar_real_seed_series,Schett.CorrelatedSourceExpansion.eval₂_extraction_eq_sum,
    Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro t ht
  simp only [Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.head_cons,Matrix.tail_cons,
    RingHom.comp_apply,map_mul,map_pow,map_ofNat,Complex.ofReal_mul,Complex.ofRealHom_eq_coe,mul_pow,← pow_mul,pow_succ]
  have htA := total_counts t
  change t.val 0+t.val 1+t.val 2=A at htA
  have hp : (2:ℂ⟦X⟧)^(t.val 1+t.val 2)*(2:ℂ⟦X⟧)^(t.val 0)=(2:ℂ⟦X⟧)^A := by
    rw [← pow_add,show (t.val 1+t.val 2)+t.val 0=A by omega]
  linear_combination
    (PowerSeries.C ((φ.coeff (t.val 0):ℝ):ℂ)*PowerSeries.C ((P.coeff (t.val 1):ℝ):ℂ)*
      PowerSeries.C ((P.coeff (t.val 2):ℝ):ℂ))*X^(t.val 0)*(PowerSeries.C rho+X)^(2*t.val 1)*
        (1+PowerSeries.C rho*X)^(2*t.val 2)*N rho^(t.val 0+1)*hp


/-- Exact recombination of the finite original-source sum inside the B0
Jacobian coefficient. The common scalar is the original 2^A. -/
theorem seed_jacobian_coefficient (P φ : Polynomial ℝ) (A C : ℕ) (rho : ℂ) :
    coeff C (N rho^C*(scalarPolynomial rho (Schett.HomogeneousMobiusSource.seed
      (RealRooted.complexifyMv (extraction P φ A))):ℂ⟦X⟧)*j rho*gInv^(2*(A+C+1)))=
      (2:ℂ)^A*∑ t : Counts A,
        (((φ.coeff (t.val 0)*P.coeff (t.val 1)*P.coeff (t.val 2)):ℝ):ℂ)*
          coeff C (X^(t.val 0)*(PowerSeries.C rho+X)^(2*t.val 1)*
            (1+PowerSeries.C rho*X)^(2*t.val 2)*N rho^(C+t.val 0+1)*
              gInv^(2*(A+C+1))*j rho) := by
  rw [actual_seed_expansion,Finset.mul_sum,Finset.sum_mul,Finset.sum_mul,map_sum,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro t ht
  have hm : N rho^C*(PowerSeries.C
      (((φ.coeff (t.val 0)*P.coeff (t.val 1)*P.coeff (t.val 2)):ℝ):ℂ)*
      (2:ℂ⟦X⟧)^A*X^(t.val 0)*(PowerSeries.C rho+X)^(2*t.val 1)*
      (1+PowerSeries.C rho*X)^(2*t.val 2)*N rho^(t.val 0+1))*j rho*gInv^(2*(A+C+1))=
      PowerSeries.C ((2:ℂ)^A*
        (((φ.coeff (t.val 0)*P.coeff (t.val 1)*P.coeff (t.val 2)):ℝ):ℂ))*
          (X^(t.val 0)*(PowerSeries.C rho+X)^(2*t.val 1)*
            (1+PowerSeries.C rho*X)^(2*t.val 2)*N rho^(C+t.val 0+1)*
              gInv^(2*(A+C+1))*j rho) := by
    simp only [map_mul,map_pow,map_ofNat,pow_add,pow_one]
    ring
  rw [hm,coeff_C_mul]
  ring

end
end Schett.ZeroOddCountSeedExpansion
