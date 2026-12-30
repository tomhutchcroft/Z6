module

public import Mathlib
public import Z6.Defs.Sec3
public import Z6.Defs.Sec5
public import Z6.Defs.Sec6
public import Z6.Defs.Sec7
public import Z6.Defs.Sec9
public import Z6.Defs.Sec10
public import Z6.Defs.Frontier
public import Z6.Combinatorics.PivotalMonotone
public import Z6.External.Russo
public import Z6.Foundations.EntryParameters
public import Z6.Foundations.SquareDiagram
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.Defs.EntryStanding
import Z6.Assembly.ScalarFourierProfileComparison
import Z6.Assembly.StoppedNormalizedVolumeMoments
import Z6.Assembly.StoppedScaleWindow
import Z6.Assembly.ThreeMarkNormalizedEvolutionBound
import Z6.Assembly.UnmarkedCycleAttachmentProfiles
import Z6.Proofs.MarkedKernelDisplacementSecondMoment
import Z6.Proofs.ThreeMarkProductProfileV2
import Z6.Proofs.VolumeMarkedFrequencyChangeOfInputs

/-! # `volume_marked_frequency_change` -/

public section

namespace Z6

open MeasureTheory UnitAddTorus Filter Classical
open scoped NNReal ENNReal Topology ComplexConjugate
open MeasureTheory UnitAddTorus Filter

/-- The contraction tolerance is fixed small before the entry constants: ∃ τe₀ precedes them, as in
the continuation. -/
theorem volume_marked_frequency_change (Cb CopAbs : ℝ) (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (hδ : δ ≤ 1e-8) (hc₀ : 0 < c₀) (hc₀₁ : c₀ ≤ 1)
    (rowLoss rowDecay rowWindow rowPower rowWidth : ℝ) :
    ∃ τe₀ > (0 : ℝ), ∀ τe : ℝ, 0 < τe → τe ≤ τe₀ →
    ∀ (Klook : ℝ) (profileOrder rowContactOrder rowMomentOrder rowTailOrder : ℕ)
      (Re ae rowRadius rowThreshold rowCut CI Cweak Cop Cprofile Cmark : ℝ) (Cform : ℕ → ℝ)
      (rowCutConst rowPairConst rowTailConst rowPivotalConst rowSourceConst rowTraceConst
        rowSplitConst rowEnvelopeConst : ℝ),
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
    let ψ (θ : UnitAddTorus (Fin 6)) := profilePsi
      (WithLp.toLp 2 (Pi.single (0 : Fin 6) (torusFreqNorm θ * corrLength L β)))
    ∀ p k : UnitAddTorus (Fin 6),
    (∀ θ ∈ [p, k, p + k], torusFreqNorm θ * corrLength L β ≤ 2 * Ω) →
    let u := normalizedMark L β
    let F A := conj (u (p + k) A) * (normalizedVolume L β A : ℂ) * fourierMark k A * u p A
    Integrable (fun q => F q.1) (rootedLaw L β) ∧
    ‖clusterInner L β (u (p + k)) (fun A => (normalizedVolume L β A : ℂ) * fourierMark k A * u p A) -
      (ψ k * Real.sqrt (ψ p * ψ (p + k)) : ℝ)‖ ≤ C * Ω ^ 2 * d ^ (2 / 100000 : ℝ) := by
  exact
    have h_three_mark_normalized_evolution_bound := @Z6.three_mark_normalized_evolution_bound
    have h_marked_kernel_displacement_second_moment := @Z6.marked_kernel_displacement_second_moment
    have h_scalar_fourier_profile_comparison := @Z6.scalar_fourier_profile_comparison
    have h_unmarked_cycle_attachment_profiles := @Z6.unmarked_cycle_attachment_profiles
    have h_stopped_scale_window := @Z6.stopped_scale_window
    have h_stopped_normalized_volume_moments := @Z6.stopped_normalized_volume_moments
    have h_three_mark_product_profile := @Z6.three_mark_product_profile_of_inputs_v2
        (@h_three_mark_normalized_evolution_bound) (@h_marked_kernel_displacement_second_moment)
        (@h_scalar_fourier_profile_comparison) (@h_unmarked_cycle_attachment_profiles)
        (@h_stopped_scale_window) (@h_stopped_normalized_volume_moments)
    @Z6.volume_marked_frequency_change_of_inputs (@h_three_mark_product_profile)
        (@h_unmarked_cycle_attachment_profiles) (@h_scalar_fourier_profile_comparison) Cb CopAbs δ M
        c₀ K K' hδ hc₀ hc₀₁ rowLoss rowDecay rowWindow rowPower rowWidth

end Z6
