module

public import Mathlib
public import Z6.Defs.Sec3
public import Z6.Defs.Frontier
public import Z6.Foundations.EntryParameters
public import Z6.Combinatorics.PivotalMonotone
public import Z6.External.Russo
public import Z6.Spatial.RangeLeCorrlengthHistory
import Z6.Assembly.SpatialMomentFlow
import Z6.Assembly.StoppedScaleWindow

/-! # Assembly of the interaction-range bound below the correlation length -/

public section

open MeasureTheory UnitAddTorus Filter
open scoped NNReal ENNReal Topology ComplexConjugate

namespace Z6

/-- **Interaction range below the correlation length.** Under SH (no constant), for times `s ≤ t` of
the history, `max_(J(z)>0) |z| ≤ ξ(s) ≤ ξ(t)`. -/
theorem range_le_corrLength_history
    (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (hc₀ : 0 < c₀) (hc₀1 : c₀ ≤ 1) :
    ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → ∀ T : ℝ,
      EntryHistory L δ M c₀ K K' T →
      ∀ βs βt : ℝ≥0, βs ≤ βt → (βt : ℝ≥0∞) < criticalIntensity L →
        entryS0 L / 2 ≤ flowTime L βs → flowTime L βt ≤ T →
        (∀ z, 0 < interaction L z → ‖latticeEuclid z‖ ≤ corrLength L βs) ∧
          corrLength L βs ≤ corrLength L βt := by
  exact range_le_corrLength_history_of_inputs
    (fun L hL β hβ0 hβ p => spatial_moment_flow (L := L) hL (β := β) hβ0 hβ p)
    stopped_scale_window δ M c₀ K K' hc₀ hc₀1

end Z6
