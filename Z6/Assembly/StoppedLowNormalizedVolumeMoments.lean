module

public import Mathlib
public import Z6.Defs.Sec3
public import Z6.Foundations.EntryParameters
public import Z6.Foundations.RootedLaw
public import Z6.Evolution.StoppedLowNormalizedVolumeMoments
public import Z6.Assembly.NormalizedVolumeMomentEvolution
public import Z6.Assembly.FirstSecondAttachRateBounds
public import Z6.Assembly.StoppedScaleWindow
public import Z6.Assembly.MarkedAttachmentMeans
public import Z6.Assembly.MomentGenerator
public import Z6.Assembly.StoppedCrudeVolumeMomentInduction

/-! # Assembly of the stopped low normalized volume moments -/

public section

open MeasureTheory UnitAddTorus
open scoped NNReal ENNReal ComplexConjugate

namespace Z6

/-- The bounded entry values are the normalized volume moments of H1 and H4; see base:moments for
their relation to EntryHistory. -/
theorem stopped_low_normalized_volume_moments
    (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (hc₀ : 0 < c₀) (hc₀1 : c₀ ≤ 1) :
  ∃ C > (0 : ℝ), ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → ∀ T : ℝ,
    EntryHistory L δ M c₀ K K' T →
    ∀ βt : ℝ≥0, (βt : ℝ≥0∞) < criticalIntensity L →
      entryS0 L ≤ flowTime L βt → flowTime L βt ≤ T →
      let z := fun (b : ℝ≥0) k =>
        (volumeMoment L b k).toReal / (chiReal L b * zetaReal L b ^ (k - 1))
      ∀ k : ℕ, 3 ≤ k → k ≤ 6 → z βt k ≤ C := by
  exact stopped_low_normalized_volume_moments_of_inputs
    (fun L hL β hβ k hk => normalized_volume_moment_evolution hL hβ k hk)
    (fun L hL β hβ => first_second_attach_rate_bounds hL hβ)
    (fun W a hW ha δ M c₀ K K' hc₀ hc₀1 => stopped_scale_window W a hW ha δ M c₀ K K' hc₀ hc₀1)
    (fun L hL β hβ => marked_attachment_means hL hβ)
    (fun L hL β hβ => moment_generator hL hβ)
    (fun n Cp hCp δ M c₀ K K' hc₀ hc₀1 =>
      stopped_crude_volume_moment_induction n Cp hCp δ M c₀ K K' hc₀ hc₀1)
    δ M c₀ K K' hc₀ hc₀1

end Z6
