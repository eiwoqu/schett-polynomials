import Lean.Elab.Tactic.Omega

/-!
Integer arithmetic only: coverage of the low-index mother range and the
high-index barrier range, with the direct n=0, n=1, and D=0 branches.
These theorems assert range membership, not stability of a kernel.
-/
namespace Schett.ParameterCover

/-- Precisely the three elementary branches of the finite-kernel argument. -/
def DirectRange (D n : Nat) : Prop := D=0 ∨ n=0 ∨ n=1

/-- The mother-kernel range, written without truncated subtraction. -/
def MotherRange (p D n : Nat) : Prop := D≤2*p ∧ n+D≤2*p+1

/-- The general-degree barrier range, written without truncated subtraction. -/
def BarrierRange (p D n : Nat) : Prop :=
  1≤p ∧ 1≤D ∧ 2≤n ∧ D+1≤2*p ∧ D+1≤n+p

/-- A general all-index cover under exactly sufficient linear degree bounds. -/
theorem general_kernel_cover (p D n : Nat) (hp : 1≤p)
    (hdegree : D+1≤2*p) (hoverlap : 2*D≤3*p+1) :
    DirectRange D n ∨ MotherRange p D n ∨ BarrierRange p D n := by
  unfold DirectRange MotherRange BarrierRange
  omega

/-- The direct cases are not subjected to an artificial positive-degree or
positive-index hypothesis. -/
theorem direct_cases (D n : Nat) (h : D=0 ∨ n=0 ∨ n=1) : DirectRange D n := h

/-- Relate subtraction-free hypotheses to the manuscript's stated ranges. -/
theorem range_equivalences (p D n : Nat) (hdegree : D+1≤2*p) :
    (n+D≤2*p+1 ↔ n≤(2*p-D)+1) ∧
    (D+1≤n+p ↔ D+1-p≤n) := by omega

/-- The physical source parameters imply the stronger bound needed by the
cross-pair source: 2(m+1)≤p, rather than only 2m≤p. -/
theorem physical_parameters (K kappa alpha : Nat)
    (hsupport : 1≤K+alpha) (halpha : alpha≤kappa) :
    let p := 2*(K+kappa)
    let m := K+alpha-1
    2≤p ∧ m+1=K+alpha ∧ 2*(m+1)≤p ∧
      p/2-m=kappa-alpha+1 ∧ (1≤m → 4≤p) := by
  dsimp
  omega

/-- Exact finite-symbol degree and the additional cross-pair degree bound. -/
theorem physical_degree_bounds (p m : Nat) (hstrong : 2*(m+1)≤p) :
    let D := p+m-1
    1≤D ∧ D+1=p+m ∧ D+1≤2*p ∧ p+m+1≤2*p ∧ 2*D≤3*p+1 := by
  dsimp
  omega

/-- The thresholds h=n+e and M=2p satisfy M≤2h exactly from n≥m
at the physical degree. Natural subtraction is justified by hstrong. -/
theorem physical_barrier_threshold (p m n : Nat) (hstrong : 2*(m+1)≤p)
    (hindex : m≤n) :
    let D := p+m-1
    let e := 2*p-(D+1)
    let h := n+e
    2*p≤2*h := by
  dsimp
  omega

/-- The two analytic intervals overlap by at least the manuscript's two
integer units; the stronger physical bound gives at least four. -/
theorem physical_overlap (p m : Nat) (hstrong : 2*(m+1)≤p) :
    m+4≤p-m+2 := by omega

/-- Explicit threshold identities: high indices start at m, and the mother
range ends at p-m+2. -/
theorem physical_range_identities (p m n : Nat) (hstrong : 2*(m+1)≤p) :
    let D := p+m-1
    (D+1≤n+p ↔ m≤n) ∧
    ((2*p-D)+1=p-m+2) ∧
    (n+D≤2*p+1 ↔ n≤p-m+2) := by
  dsimp
  omega

/-- Every physical index is handled by an explicit elementary branch, the
mother range, or the barrier range. This is an all-natural-parameter theorem. -/
theorem physical_kernel_cover (p m n : Nat) (hstrong : 2*(m+1)≤p) :
    let D := p+m-1
    DirectRange D n ∨ MotherRange p D n ∨ BarrierRange p D n := by
  dsimp
  apply general_kernel_cover
  · omega
  · omega
  · omega

/-- The complete actual-source arithmetic interface, beginning with K, κ, α.
No stability, Pick, LP, or coefficient-identity proposition is a premise. -/
theorem actual_source_cover (K kappa alpha n : Nat)
    (hsupport : 1≤K+alpha) (halpha : alpha≤kappa) :
    let p := 2*(K+kappa)
    let m := K+alpha-1
    let D := p+m-1
    2*(m+1)≤p ∧ p+m+1≤2*p ∧
      (DirectRange D n ∨ MotherRange p D n ∨ BarrierRange p D n) := by
  dsimp
  have hstrong : 2*((K+alpha-1)+1)≤2*(K+kappa) := by omega
  refine ⟨hstrong, ?_, ?_⟩
  · omega
  · exact physical_kernel_cover (2*(K+kappa)) (K+alpha-1) n hstrong

end Schett.ParameterCover
