module

public import Mathlib
public import Z6.Defs.Sec3
public import Z6.Defs.Frontier
public import Z6.Defs.Entry
public import Z6.Proofs.RootedTestInterpolatedTreeNorm
public import Z6.Assembly.RootedTestTreeNorm
public import Z6.Assembly.StoppedNormalizedVolumeMoments

/-! # Assembly of the interpolated rooted tree norm -/

public section

open MeasureTheory UnitAddTorus
open scoped NNReal ENNReal ComplexConjugate

namespace Z6

set_option linter.unusedVariables false in
/-- Pointwise finiteness allows use of the real-valued scaled norm. -/
theorem rooted_test_interpolated_tree_norm (m : ℝ) (hm : 1 ≤ m) (q₀ : ℝ) (hq₀ : 2 < q₀) (hq₄ : q₀ ≤ 4)
    (r : ℝ≥0∞) (hr : ENNReal.ofReal (q₀ / 2) ≤ r) (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (hc₀ : 0 < c₀) (hc₀1 : c₀ ≤ 1) :
    ∃ C > (0 : ℝ), ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → ∀ T : ℝ,
      EntryHistory L δ M c₀ K K' T →
    ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
      entryS0 L ≤ flowTime L β → flowTime L β ≤ T →
    ∀ (g : (Fin 6 → ℤ) → ℝ≥0∞), (∀ x, g x < ⊤) →
      let Hg := fun p : Set (Fin 6 → ℤ) × (Fin 6 → ℤ) => testedSum g p.1 p.2
      eLpNorm Hg (ENNReal.ofReal m) (rootedLaw L β) ≤
        ENNReal.ofReal (C * chiReal L β ^ 2 / corrLength L β ^ 6 *
          flowV L β ^ (1 - q₀ / (2 * r.toReal))) *
          (eLpNorm (phi L β) (ENNReal.ofReal q₀) (nuMeasure L β)) ^ (q₀ / r.toReal) * scaledNorm L β r (fun x => (g x).toReal) := by
  exact rooted_test_interpolated_tree_norm_of_inputs rooted_test_tree_norm
    stopped_normalized_volume_moments m hm q₀ hq₀ hq₄ r hr δ M c₀ K K' hc₀ hc₀1

end Z6
