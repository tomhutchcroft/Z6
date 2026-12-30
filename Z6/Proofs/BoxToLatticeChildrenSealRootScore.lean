module

public import Mathlib
public import Z6.Defs.Frontier
public import Z6.Defs.Sec2
public import Z6.Common.RootScore
public import Z6.Common.RootScoreFlux
public import Z6.Common.RootScoreComplex

public section

open MeasureTheory UnitAddTorus Filter Set
open scoped NNReal ENNReal Topology ComplexConjugate

namespace Z6.Common.RootScore

theorem rootScoreOffComplex_hasDerivWithinAt {L : ℕ} (hL : 1 ≤ L) (p : ℕ) (hp : 1 ≤ p)
    {F : Set (Fin 6 → ℤ) → ℂ} (K : ℝ)
    (hF : ∀ A : Set (Fin 6 → ℤ), A.Finite → A.Nonempty →
      ‖F A‖ ≤ K * ((A.encard : ℝ≥0∞)).toReal ^ p)
    (U : Finset (Fin 6 → ℤ)) (x : Fin 6 → ℤ) (hx : x ∉ U)
    {β : ℝ≥0} (hβ : (β : ℝ≥0∞) < criticalIntensity L) :
    HasDerivWithinAt
      (fun t : ℝ => ∫ ω, F (cluster (closeAt U ω) x) ∂percolationMeasure L t.toNNReal)
      (∫ ω, ∑' B : {B : Set (Fin 6 → ℤ) // B ∈ clustersOff U ω ∧ B ≠ cluster (closeAt U ω) x},
          ((mergeRate L (cluster (closeAt U ω) x) B).toReal : ℂ) *
            (F (cluster (closeAt U ω) x ∪ B) - F (cluster (closeAt U ω) x))
        ∂percolationMeasure L β)
      (Set.Ici 0) (β : ℝ) := by
  exact rootScoreOffComplex_hasDerivWithinAt_of_inputs @rootScoreOff_hasDerivWithinAt @rootScoreOff_flux_bound_continuous_integral hL p hp K hF U x hx hβ

end Z6.Common.RootScore
