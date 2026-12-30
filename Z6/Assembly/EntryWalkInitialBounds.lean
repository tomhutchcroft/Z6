module

public import Mathlib
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.Defs.Sec8
public import Z6.Proofs.EntryWalkInitialBounds
import Z6.Proofs.EntryFirstMergerLoss
import Z6.Assembly.EntryWalkLoopBounds
import Z6.Proofs.EntryWalkPathDomination

/-!
# Initial bounds on the walk interval

This assembles the proved walk inputs.
-/

public section

open Filter MeasureTheory UnitAddTorus
open scoped DiscreteConvolution NNReal ENNReal Topology

namespace Z6

theorem entry_walk_initial_bounds :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ L : ℕ, 1 ≤ L →
      let βe := (1 - entryJ L ^ (1 / 100 : ℝ)).toNNReal
      ∀ β : ℝ≥0, β ≤ βe →
        let χ := chiReal L β
        let J := fun z => ENNReal.ofReal (interaction L z)
        let τ := twoPoint L β
        let τ2 := τ ⋆ᵣ₊ τ
        let K3 := J ⋆ᵣ₊ (τ ⋆ᵣ₊ τ2)
        let K4 := J ⋆ᵣ₊ (τ2 ⋆ᵣ₊ τ2)
        let logBound := C * entryJ L * (1 + Real.log ((1 - (β : ℝ))⁻¹))
        (β : ℝ≥0∞) < criticalIntensity L ∧ susceptibility L β < ⊤ ∧
        DifferentiableWithinAt ℝ (chiReal L) (Set.Ici 0) β ∧
        1 - (β : ℝ) ≤ χ⁻¹ ∧ χ⁻¹ ≤ 1 - (β : ℝ) + C * entryJ L ∧
        C⁻¹ * (1 - (β : ℝ))⁻¹ ≤ χ ∧ χ ≤ C * (1 - (β : ℝ))⁻¹ ∧
        0 ≤ 1 - flowG L β ∧ K3 0 < ⊤ ∧ 1 - flowG L β ≤ (K3 0).toReal ∧
        (⨆ z, K3 z) ≤ ENNReal.ofReal logBound ∧
        (⨆ z, K4 z) ≤ ENNReal.ofReal (C * entryJ L * χ) ∧
        Summable (fun z => ‖latticeEuclid z‖ ^ 4 * normalizedTwoPoint L β z) ∧
        twoPointMoment L β 4 ≤ C * (entryQJ L * χ) ^ 2 := by
  exact entry_walk_initial_bounds_of_inputs
    (fun L β hβ => entry_first_merger_loss (L := L) (β := β) hβ)
    entry_walk_loop_bounds
    (fun L β hβ => entry_walk_path_domination L β hβ)

end Z6
