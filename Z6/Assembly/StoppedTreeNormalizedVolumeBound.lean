module

public import Mathlib
public import Z6.Defs.Sec3
public import Z6.Foundations.EntryParameters
public import Z6.Foundations.RootedLaw
public import Z6.Evolution.StoppedTreeNormalizedVolumeBound
public import Z6.Assembly.ExplorationScore
public import Z6.Assembly.StoppedScaleWindow

/-! # Assembly of the stopped tree normalized volume bound -/

public section

open MeasureTheory UnitAddTorus
open scoped NNReal ENNReal ComplexConjugate

namespace Z6

/-- The crude bound holds at the earlier and later times of the available history. The score bound
uses the standing lower bound on the intensity there. -/
theorem stopped_tree_normalized_volume_bound
    (k : ℕ) (hk : 1 ≤ k)
    (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (hc₀ : 0 < c₀) (hc₀1 : c₀ ≤ 1) :
  ∃ C > (0 : ℝ), ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → ∀ T : ℝ,
    EntryHistory L δ M c₀ K K' T →
    ∀ βt : ℝ≥0, (βt : ℝ≥0∞) < criticalIntensity L →
      entryS0 L / 2 ≤ flowTime L βt → flowTime L βt ≤ T →
      let z := fun (b : ℝ≥0) k =>
        (volumeMoment L b k).toReal / (chiReal L b * zetaReal L b ^ (k - 1))
      z βt k ≤ C / flowG L βt ^ (2 * (k - 1)) := by
  exact stopped_tree_normalized_volume_bound_of_inputs
    (fun L hL => @exploration_score L hL) stopped_scale_window k hk δ M c₀ K K' hc₀ hc₀1

end Z6
