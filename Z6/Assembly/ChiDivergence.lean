module

public import Mathlib
public import Z6.Defs.Sec2
public import Z6.Defs.Frontier
public import Z6.External.Russo
public import Z6.Combinatorics.PivotalMonotone
public import Z6.Foundations.EntryParameters
public import Z6.Evolution.ChiDivergence
import Z6.Assembly.FiniteVolumeTreeBound

/-! # Susceptibility divergence at the critical intensity -/

public section

open MeasureTheory UnitAddTorus Filter Set
open scoped NNReal ENNReal Topology ComplexConjugate

namespace Z6

/-- **Divergence of `χ` at `β_c`.** For `L ≥ 1` (so `β_c < ∞`): `χ(β) ≥ 1/(β_c - β)` for `0 ≤ β <
β_c`, `χ(β_c) = ∞`, and `χ(β) → ∞` as `β ↑ β_c`. -/
theorem chi_divergence {L : ℕ} (hL : 1 ≤ L) :
    (∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
      (criticalIntensity L - β)⁻¹ ≤ susceptibility L β) ∧
    susceptibility L (criticalIntensity L).toNNReal = ⊤ ∧
    Tendsto (chiReal L) (𝓝[<] (criticalIntensity L).toReal) atTop := by
  exact chi_divergence_of_inputs finite_volume_tree_bound hL

end Z6
