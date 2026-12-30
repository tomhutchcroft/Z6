module

public import Mathlib
public import Z6.Defs.Sec7
public import Z6.Defs.Sec9
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.Proofs.PhasedOuterIntegrabilityAux

/-! # Integrability of the chord and domain-change terms -/

public section

open MeasureTheory UnitAddTorus Filter Set Classical
open scoped NNReal ENNReal Topology

namespace Z6

set_option linter.unusedVariables false in
theorem phased_deficit_path_outer_derivative_c1
    (L : ℕ) (hL : 1 ≤ L) (β : ℝ≥0) (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (n : ℕ) [NeZero n] (k : EuclideanSpace ℝ (Fin 6)) :
    let Site := Fin 6 → ℤ
    let Space := EuclideanSpace ℝ (Fin 6)
    let μ := percolationMeasure L β
    let gx := flowG L β * chiReal L β
    let F (A : Fin n → Finset Site) (U : Finset Site) (k : Space) :=
      phasedPathEndDeficit L β (A 0) (A (Fin.rev 0)) U k
    let chordRates (A : Fin n → Finset Site) :=
      ∑ j : Fin n, ∑ l ∈ Finset.univ.filter (j < ·), (mergeRate L (A j) (A l)).toReal
    let Ch (k : Space) (A : Fin n → Finset Site) := F A (pathUnion A) k * (chordRates A : ℂ)
    let DD (k : Space) (A : Fin n → Finset Site) :=
      let U := pathUnion A
      ∫ ω, ∑' Y : clustersOff U ω, (mergeRate L U Y).toReal *
        finLift (fun Y' => F A (U ∪ Y') k - F A U k) Y ∂μ
    let branchH (f : (Fin n → Finset Site) → ℂ) := F16.pathSum L n f
    let brH (f : (Fin n → Finset Site) → ℂ) := rootBracketComplex L β (branchH f)
    let integH (f : (Fin n → Finset Site) → ℂ) :=
      Integrable (fun ω => branchH f ω (cluster ω 0) / ((cluster ω 0).encard : ℝ≥0∞).toReal) μ
    let outer (b : ℝ) :=
      rootBracketComplex L b.toNNReal (F16.pathSum L n (fun A => F A (pathUnion A) k))
    integH (Ch k) := by
  exact (Auxiliary877.outer_remainders_integrable L hL β hβ n k).1

set_option linter.unusedVariables false in
theorem phased_deficit_path_outer_derivative_c2
    (L : ℕ) (hL : 1 ≤ L) (β : ℝ≥0) (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (n : ℕ) [NeZero n] (k : EuclideanSpace ℝ (Fin 6)) :
    let Site := Fin 6 → ℤ
    let Space := EuclideanSpace ℝ (Fin 6)
    let μ := percolationMeasure L β
    let gx := flowG L β * chiReal L β
    let F (A : Fin n → Finset Site) (U : Finset Site) (k : Space) :=
      phasedPathEndDeficit L β (A 0) (A (Fin.rev 0)) U k
    let chordRates (A : Fin n → Finset Site) :=
      ∑ j : Fin n, ∑ l ∈ Finset.univ.filter (j < ·), (mergeRate L (A j) (A l)).toReal
    let Ch (k : Space) (A : Fin n → Finset Site) := F A (pathUnion A) k * (chordRates A : ℂ)
    let DD (k : Space) (A : Fin n → Finset Site) :=
      let U := pathUnion A
      ∫ ω, ∑' Y : clustersOff U ω, (mergeRate L U Y).toReal *
        finLift (fun Y' => F A (U ∪ Y') k - F A U k) Y ∂μ
    let branchH (f : (Fin n → Finset Site) → ℂ) := F16.pathSum L n f
    let brH (f : (Fin n → Finset Site) → ℂ) := rootBracketComplex L β (branchH f)
    let integH (f : (Fin n → Finset Site) → ℂ) :=
      Integrable (fun ω => branchH f ω (cluster ω 0) / ((cluster ω 0).encard : ℝ≥0∞).toReal) μ
    let outer (b : ℝ) :=
      rootBracketComplex L b.toNNReal (F16.pathSum L n (fun A => F A (pathUnion A) k))
    integH (DD k) := by
  exact (Auxiliary877.outer_remainders_integrable L hL β hβ n k).2

end Z6
