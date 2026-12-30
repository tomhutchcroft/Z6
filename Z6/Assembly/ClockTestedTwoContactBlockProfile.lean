module

public import Mathlib
public import Z6.Defs.Sec6
public import Z6.Defs.Sec9
public import Z6.Defs.Sec10
public import Z6.Defs.Frontier
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.Foundations.EntryParameters
public import Z6.Foundations.SquareDiagram
public import Z6.Combinatorics.PivotalOrder
public import Z6.Defs.EntryStanding
import Z6.Assembly.ClockMomentsAndTwoPointProfileOnHistory
import Z6.Assembly.ClockTwoPointIntensityDerivativeProfile
import Z6.Assembly.MarkedKernelRatioProfile
import Z6.Assembly.MiddleClusterTestedPathComparison
import Z6.Assembly.ScalarFourierProfileComparison
import Z6.Assembly.SquareDiagramProfileRate
import Z6.Assembly.StoppedNormalizedVolumeMoments
import Z6.Assembly.StoppedScaleWindow
import Z6.Assembly.ThinnedConnectionScaleAndErrorMass
import Z6.Assembly.ThreeMarkNormalizedEvolutionBound
import Z6.Assembly.TwiceVolumeMarkedRatioProfile
import Z6.Assembly.UnmarkedCycleAttachmentProfiles
import Z6.Proofs.ClockGenuineTwoContactPathIdentityAlt
import Z6.Proofs.ClockStoppedScaleConsequencesAlt
import Z6.Proofs.ClockTestedTwoContactBlockProfile
import Z6.Proofs.ClockThinnedTwoPointProfileOfInputsV2
import Z6.Proofs.ClockThinningPastLogTimeWindowAlt
import Z6.Proofs.MarkedKernelDisplacementSecondMoment
import Z6.Proofs.StoppedCycleAttachmentProfiles
import Z6.Proofs.ThreeMarkProductProfileV2

/-! # `clock_tested_two_contact_block_profile` -/

public section

namespace Z6

open MeasureTheory UnitAddTorus Filter
open scoped NNReal ENNReal Topology ComplexConjugate
open MeasureTheory UnitAddTorus Classical
open Z6.TreeWitnesses (Site)
open scoped NNReal ENNReal Topology Pointwise ComplexConjugate
open MeasureTheory Filter
open scoped NNReal ENNReal Topology

/-- Use the normalized Fourier mark and the contact-resolved middle test of cyc:tested-block. The
intensity is on the stopped interval.
The contraction tolerance is fixed small before the entry constants: ∃ τe₀ precedes them, as in the
continuation. The error exponent is chosen before `M_B`, `τe₀` and the later constants, so it does
not depend on them.
The hypothesis `1 ≤ profileOrder` is needed because the order-one Phi-ratio uses `EntryCycleProfiles
Klook 1`, which `EntryCycleProfiles Klook profileOrder` gives only for `1 ≤ profileOrder`. -/
theorem clock_tested_two_contact_block_profile (Cb CopAbs : ℝ) (δ c₀ : ℝ) (K K' : ℕ → ℝ) (hδ : δ ≤ 1e-8) (hc₀ : 0 < c₀) (hc₀₁ : c₀ ≤ 1)
    (rowLoss rowDecay rowWindow rowPower rowWidth : ℝ) :
    ∃ e > (0 : ℝ), ∀ M_B : ℝ,
    ∃ τe₀ > (0 : ℝ), ∀ τe : ℝ, 0 < τe → τe ≤ τe₀ →
    ∀ (Klook : ℝ) (rowContactOrder rowMomentOrder rowTailOrder : ℕ)
      (Re ae rowRadius rowThreshold rowCut CI Cweak Cop Cprofile Cmark : ℝ) (Cform : ℕ → ℝ)
      (rowCutConst rowPairConst rowTailConst rowPivotalConst rowSourceConst rowTraceConst
        rowSplitConst rowEnvelopeConst : ℝ),
    ∀ (profileOrder : ℕ), 1 ≤ profileOrder →
      ∃ C > (0 : ℝ), ∃ L₀ : ℕ, ∀ L ≥ L₀, ∀ T : ℝ,
      EntryStanding L δ (max 2 M_B) c₀ K K' T
          Cb CopAbs Klook profileOrder Cop Cprofile Cmark Cform CI Cweak τe Re ae
          rowLoss rowDecay rowWindow rowPower rowWidth rowContactOrder rowMomentOrder rowTailOrder
          rowRadius rowThreshold rowCut rowCutConst rowPairConst rowTailConst rowPivotalConst
          rowSourceConst rowTraceConst rowSplitConst rowEnvelopeConst →
      ClockStoppedBounds L δ M_B (entryS0 L) T →
      ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
        entryS0 L ≤ flowTime L β → flowTime L β ≤ T →
      ∀ θ : UnitAddTorus (Fin 6),
        let lam := flowLambda L β
        torusFreqNorm θ * corrLength L β ≤ lam ^ (-(1 / 1000000 : ℝ)) →
        let ψ := F22.psiAtFrequency L β θ
        let u := normalizedMark L β θ
        ∀ z : ℝ, z ∈ Set.Ioc 0 (1 / 2) ∨ z ∈ Set.Icc 1 (lam ^ (-(1 / 10 : ℝ))) →
          let B := markedBlock L β (fun η _ x y => clockTest (clockScale L β) (z : ℂ)
            (pivotalDist η x y))
          let target : ℂ := (ψ ^ 2 * clockRadialKernel z ψ : ℝ)
          Integrable (fun ω =>
            let A := cluster ω 0
            ((A.encard : ℝ≥0∞).toReal : ℂ) * conj (u A) * B u A) (percolationMeasure L β) ∧
          (z ∈ Set.Ioc 0 (1 / 2) → ‖clusterInner L β u (B u) - target‖ ≤
            C * lam ^ e / z ^ 2) ∧
          (z ∈ Set.Icc 1 (lam ^ (-(1 / 10 : ℝ))) →
            ‖clusterInner L β u (B u) - target‖ ≤ C * lam ^ e) := by
  exact
    have h_three_mark_normalized_evolution_bound := @Z6.three_mark_normalized_evolution_bound
    have h_marked_kernel_displacement_second_moment := @Z6.marked_kernel_displacement_second_moment
    have h_scalar_fourier_profile_comparison := @Z6.scalar_fourier_profile_comparison
    have h_unmarked_cycle_attachment_profiles := @Z6.unmarked_cycle_attachment_profiles
    have h_stopped_scale_window := @Z6.stopped_scale_window
    have h_stopped_normalized_volume_moments := @Z6.stopped_normalized_volume_moments
    have h_marked_kernel_ratio_profile := @Z6.marked_kernel_ratio_profile
    have h_twice_volume_marked_ratio_profile := @Z6.twice_volume_marked_ratio_profile
    have h_square_diagram_profile_rate := @Z6.square_diagram_profile_rate
    have h_clock_moments_and_two_point_profile_on_history := @Z6.clock_moments_and_two_point_profile_on_history
    have h_clock_stopped_scale_consequences := @Z6.clock_stopped_scale_consequences
    have h_thinned_connection_scale_and_error_mass := @Z6.thinned_connection_scale_and_error_mass
    have h_clock_thinning_past_log_time_window := @Z6.clock_thinning_past_log_time_window
    have h_clock_genuine_two_contact_path_identity := @Z6.clock_genuine_two_contact_path_identity
    have h_clock_two_point_intensity_derivative_profile := @Z6.clock_two_point_intensity_derivative_profile
    have h_middle_cluster_tested_path_comparison := @Z6.middle_cluster_tested_path_comparison
    have h_three_mark_product_profile := @Z6.three_mark_product_profile_of_inputs_v2
        (@h_three_mark_normalized_evolution_bound) (@h_marked_kernel_displacement_second_moment)
        (@h_scalar_fourier_profile_comparison) (@h_unmarked_cycle_attachment_profiles)
        (@h_stopped_scale_window) (@h_stopped_normalized_volume_moments)
    have h_stopped_cycle_attachment_profiles := @Z6.stopped_cycle_attachment_profiles_of_inputs
        (@h_unmarked_cycle_attachment_profiles) (@h_marked_kernel_ratio_profile)
        (@h_twice_volume_marked_ratio_profile) (@h_three_mark_product_profile)
        (@h_square_diagram_profile_rate)
    have h_clock_thinned_two_point_profile := @Z6.clock_thinned_two_point_profile_of_inputs_v2
        (@h_stopped_cycle_attachment_profiles) (@h_clock_moments_and_two_point_profile_on_history)
        (@h_clock_stopped_scale_consequences) (@h_thinned_connection_scale_and_error_mass)
        (@h_clock_thinning_past_log_time_window)
    @Z6.clock_tested_two_contact_block_profile_of_inputs
        (@h_clock_genuine_two_contact_path_identity)
        (@h_clock_two_point_intensity_derivative_profile) (@h_clock_thinned_two_point_profile)
        (@h_middle_cluster_tested_path_comparison) (@h_stopped_cycle_attachment_profiles) Cb CopAbs
        δ c₀ K K' hδ hc₀ hc₀₁ rowLoss rowDecay rowWindow rowPower rowWidth

end Z6
