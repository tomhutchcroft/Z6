module

public import Mathlib
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.Defs.Sec6
public import Z6.Defs.Frontier
public import Z6.Foundations.EntryParameters
public import Z6.Foundations.SquareDiagram
public import Z6.Defs.Sec3
public import Z6.Defs.Sec5
public import Z6.Combinatorics.PivotalMonotone
public import Z6.External.Russo
public import Z6.Defs.Sec7
public import Z6.Defs.Sec9
public import Z6.Defs.Sec8
public import Z6.Defs.EntryStanding
import Z6.Assembly.MarkedAttachmentFormOnProfileWindow
import Z6.Assembly.MarkedKernelRatioProfile
import Z6.Assembly.StoppedNormalizedVolumeMoments
import Z6.Assembly.StoppedScaleWindow
import Z6.Assembly.TwiceVolumeMarkedRatioFlow
import Z6.Assembly.UnmarkedCycleAttachmentProfiles
import Z6.Assembly.VolumeMarkedEvolutionErrorBound
import Z6.Proofs.TwiceVolumeMarkedRatioProfileV2

/-! # `twice_volume_marked_ratio_profile` -/

public section

namespace Z6

open MeasureTheory UnitAddTorus Filter Classical
open scoped NNReal ENNReal Topology ComplexConjugate

/-- The stopped unmarked profile and the test against ZX require `EntryStanding` with τe fixed before
the entry constants and 1 ≤ profileOrder for the order-one test on the lookback. -/
theorem twice_volume_marked_ratio_profile (Cb CopAbs : ℝ) (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (hδ : δ ≤ 1e-8) (hc₀ : 0 < c₀) (hc₀₁ : c₀ ≤ 1)
    (rowLoss rowDecay rowWindow rowPower rowWidth : ℝ) :
    ∃ τe₀ > (0 : ℝ), ∀ τe : ℝ, 0 < τe → τe ≤ τe₀ →
    ∀ (Klook : ℝ) (profileOrder rowContactOrder rowMomentOrder rowTailOrder : ℕ)
      (Re ae rowRadius rowThreshold rowCut CI Cweak Cop Cprofile Cmark : ℝ) (Cform : ℕ → ℝ)
      (rowCutConst rowPairConst rowTailConst rowPivotalConst rowSourceConst rowTraceConst
        rowSplitConst rowEnvelopeConst : ℝ),
    1 ≤ profileOrder →
    ∃ C > (0 : ℝ), ∃ L₀ : ℕ, ∀ L ≥ L₀, ∀ T : ℝ,
    EntryStanding L δ M c₀ K K' T
        Cb CopAbs Klook profileOrder Cop Cprofile Cmark Cform CI Cweak τe Re ae
        rowLoss rowDecay rowWindow rowPower rowWidth rowContactOrder rowMomentOrder rowTailOrder
        rowRadius rowThreshold rowCut rowCutConst rowPairConst rowTailConst rowPivotalConst
        rowSourceConst rowTraceConst rowSplitConst rowEnvelopeConst →
    ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
    entryS0 L ≤ flowTime L β → flowTime L β ≤ T →
    let d := flowLambda L β
    let Ω := d ^ (-(1 / 1000000 : ℝ))
    let H := Real.log (1 / d)
    ∀ θ : UnitAddTorus (Fin 6), torusFreqNorm θ * corrLength L β ≤ 2 * Ω →
    let ψ := F22.psiAtFrequency L β
    let Φ (b : ℝ) := volumeBiased L b.toNNReal fun A =>
      ENNReal.ofReal (normalizedVolume L b.toNNReal A ^ 2 * ‖fourierMark θ A‖ ^ 2)
    let Y (b : ℝ) := (Φ b).toReal / phi L b.toNNReal θ ^ 2
    let u := normalizedMark L β θ
    let p (n : ℕ) := clusterInner L β u (fun A => (normalizedVolume L β A ^ n : ℂ) * u A)
    (∀ n ∈ [1, 2], Integrable (fun q => conj (u q.1) * (normalizedVolume L β q.1 ^ n : ℂ) * u q.1)
      (rootedLaw L β)) ∧
    (∀ b : ℝ≥0, b ≤ β → flowTime L β - H ≤ flowTime L b → Φ b < ⊤ ∧
      |timeDeriv L Y b + Y b - 1 - 2 * phi L b θ ^ 2| ≤
        C * (Ω ^ 6 * d ^ (1 / 600 : ℝ) + d ^ (1 / 32 : ℝ))) ∧
    |Y β - 1 - 2 * ψ θ| ≤ C * d ^ (2 / 100000 : ℝ) ∧
    ‖p 1 - (ψ θ : ℂ)‖ + ‖p 2 - (ψ θ * (1 + 2 * ψ θ) : ℝ)‖ ≤
      C * d ^ (2 / 100000 : ℝ) := by
  exact
    have h_twice_volume_marked_ratio_flow := @Z6.twice_volume_marked_ratio_flow
    have h_marked_attachment_form_on_profile_window := @Z6.marked_attachment_form_on_profile_window
    have h_marked_kernel_ratio_profile := @Z6.marked_kernel_ratio_profile
    have h_volume_marked_evolution_error_bound := @Z6.volume_marked_evolution_error_bound
    have h_stopped_normalized_volume_moments := @Z6.stopped_normalized_volume_moments
    have h_unmarked_cycle_attachment_profiles := @Z6.unmarked_cycle_attachment_profiles
    have h_stopped_scale_window := @Z6.stopped_scale_window
    @Z6.twice_volume_marked_ratio_profile_of_inputs_v2 (@h_twice_volume_marked_ratio_flow)
        (@h_marked_attachment_form_on_profile_window) (@h_marked_kernel_ratio_profile)
        (@h_volume_marked_evolution_error_bound) (@h_stopped_normalized_volume_moments)
        (@h_unmarked_cycle_attachment_profiles) (@h_stopped_scale_window) Cb CopAbs δ M c₀ K K' hδ
        hc₀ hc₀₁ rowLoss rowDecay rowWindow rowPower rowWidth

end Z6
