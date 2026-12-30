module

public import Mathlib
public import Z6.Defs.Sec3
public import Z6.Defs.Frontier
public import Z6.Foundations.EntryParameters
public import Z6.Assembly.EarlierClusterAttachmentException
public import Z6.Assembly.LargeRatePartOfAttachmentShell
public import Z6.Assembly.StoppedScaleWindow
public import Z6.Proofs.AttachmentRateVolumeShellTail
public import Z6.Proofs.ShellAttachmentSmallSeedTransfer
public import Z6.Proofs.ShellSeedGrowthLowerBoundAlt
public import Z6.Proofs.SmallSeedIntensityAndLikelihoodAlt

/-! # Assembly of the attachment rate volume shell tail -/

public section

open MeasureTheory UnitAddTorus
open scoped NNReal ENNReal ComplexConjugate

namespace Z6

set_option linter.unusedVariables false in
theorem attachment_rate_volume_shell_tail (ε : ℝ) (hε : 0 < ε) (hε₁ : ε ≤ 1 / 10) (P : ℝ) (hP : 0 < P)
    (δ M c₀ : ℝ) (K K' : ℕ → ℝ)
    (hc₀ : 0 < c₀) (hc₀₁ : c₀ ≤ 1) (hδ : δ ≤ 1e-8) :
    ∃ C > (0 : ℝ), ∃ L₀ : ℕ,
      ∀ L : ℕ, L₀ ≤ L → ∀ T : ℝ, EntryHistory L δ M c₀ K K' T →
        ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
          entryS0 L ≤ flowTime L β → flowTime L β ≤ T →
          let Site := Fin 6 → ℤ
          let ζ := zetaReal L β
          let lam := flowLambda L β
          let Z (A : Set Site) := (A.encard : ℝ≥0∞) / ENNReal.ofReal ζ
          let D (m : ℕ) := finLift (attachRate L β m)
          ∀ m : ℕ, (m = 1 ∨ m = 2) → ∀ z : ℝ, lam ^ 2 ≤ z → z ≤ lam⁻¹ →
            volumeBiased L β (fun A => if ENNReal.ofReal z < Z A ∧
                Z A ≤ ENNReal.ofReal (2 * z) ∧
                1 + lam ^ (-2 * ε) * z ^ (-(1 / 2 : ℝ)) < D m A then 1 else 0) ≤
              ENNReal.ofReal (C * lam ^ P) := by
  exact Z6.attachment_rate_volume_shell_tail_of_inputs
    Z6.large_rate_part_of_attachment_shell
    (Z6.shell_attachment_small_seed_transfer_of_inputs
      Z6.small_seed_intensity_and_likelihood
      Z6.stopped_scale_window
      Z6.earlier_cluster_attachment_exception
      Z6.shell_seed_growth_lower_bound)
    ε hε hε₁ P hP δ M c₀ K K' hc₀ hc₀₁ hδ

end Z6
