module

public import Mathlib
public import Z6.Defs.Sec3
public import Z6.Defs.Sec5
public import Z6.Defs.Sec6
public import Z6.Defs.Frontier
public import Z6.Combinatorics.PivotalMonotone
public import Z6.Foundations.EntryParameters
public import Z6.Foundations.SquareDiagram
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.Defs.EntryStanding
public import Z6.Defs.Sec7
public import Z6.Defs.Sec9
public import Z6.Defs.Sec10
public import Z6.External.Russo
public import Z6.Combinatorics.PivotalOrder
public import Z6.Defs.Sec2
public import Z6.Foundations.FlowVariables
public import Z6.Foundations.TwoPoint
import Z6.Assembly.ClockConnectionThinningInequality
import Z6.Assembly.ClockMomentsAndTwoPointProfileOnHistory
import Z6.Assembly.ClockThinnedScalarTransformAndSusceptibility
import Z6.Assembly.MarkedKernelRatioProfile
import Z6.Assembly.ScalarFourierProfileComparison
import Z6.Assembly.SquareDiagramProfileRate
import Z6.Assembly.StoppedNormalizedVolumeMoments
import Z6.Assembly.StoppedScaleWindow
import Z6.Assembly.ThinnedConnectionScaleAndErrorMass
import Z6.Assembly.ThreeMarkNormalizedEvolutionBound
import Z6.Assembly.TwiceVolumeMarkedRatioProfile
import Z6.Assembly.UnmarkedCycleAttachmentProfiles
import Z6.Proofs.ClockConnectionThinningAndProfiles
import Z6.Proofs.ClockStoppedScaleConsequencesAlt
import Z6.Proofs.ClockThinnedTwoPointProfileOfInputsV2
import Z6.Proofs.ClockThinningPastLogTimeWindowAlt
import Z6.Proofs.MarkedKernelDisplacementSecondMoment
import Z6.Proofs.StoppedCycleAttachmentProfiles
import Z6.Proofs.ThreeMarkProductProfileV2

/-! # `clock_connection_thinning_and_profiles` -/

public section

namespace Z6

open MeasureTheory Filter
open Z6.TreeWitnesses (Site)
open scoped NNReal ENNReal Topology

/-- The Fourier clause uses the frequency exponent of cyc:marked-trace and the `j`-based ball of
(H4) across entry.
The connection inequality holds at arbitrary positive subcritical intensities. The stopped scalar
clause uses the `EntryHistory` loss bound on the exact lookback window and is independent of the
Fourier profile parameters of (H4).
The contraction tolerance is fixed small before the entry constants: ∃ τe₀ precedes them, as in the
continuation. In the second conjunct the error exponent `e₀` is chosen before `M_B`, `τe₀` and the
later constants, so it does not depend on them. -/
theorem clock_connection_thinning_and_profiles :
    (∀ L : ℕ, 1 ≤ L → ∀ γ β : ℝ≥0, 0 < γ → γ ≤ β →
      (β : ℝ≥0∞) < criticalIntensity L → ∀ x : Site,
      open Classical in
      let p (r : ℝ≥0) := 1 - Real.exp (-((r : ℝ) * entryJ L))
      let q := p γ / p β
      let τ (r : ℝ) : ℝ := (twoPoint L r.toNNReal x).toReal
      let f (ω : Bond → Bool) : ℝ := if x ∈ cluster ω 0 then q ^ pivotalDist ω 0 x else 0
      let w (r : ℝ) := (rangeCount L : ℝ) * (Real.exp ((r - (γ : ℝ)) * entryJ L) - 1)
      let rhs (r : ℝ) :=
        w r * ((lossPDisp L r.toNNReal x).toReal - entryJ L * derivWithin τ (Set.Ici 0) r)
      0 < p β ∧ Integrable f (percolationMeasure L β) ∧
      (∀ r ∈ Set.Icc (γ : ℝ) (β : ℝ),
        DifferentiableWithinAt ℝ τ (Set.Ici 0) r ∧ lossPDisp L r.toNNReal x < ⊤) ∧
      IntervalIntegrable rhs volume (γ : ℝ) (β : ℝ) ∧
      let d := (∫ ω, f ω ∂percolationMeasure L β) - τ γ
      0 ≤ d ∧ d ≤ ∫ r in (γ : ℝ)..(β : ℝ), rhs r) ∧
    (∀ (δ c₀ : ℝ) (K K' : ℕ → ℝ), 0 < c₀ → c₀ ≤ 1 → δ ≤ 1e-8 →
    ∀ (Cb CopAbs rowLoss rowDecay rowWindow rowPower rowWidth : ℝ),
    ∃ e₀ > (4 / 1000000 : ℝ), ∀ M_B : ℝ,
    ∃ τe₀ > (0 : ℝ), ∀ τe : ℝ, 0 < τe → τe ≤ τe₀ →
    ∀ (rowContactOrder rowMomentOrder rowTailOrder : ℕ)
      (Re ae rowRadius rowThreshold rowCut CI Cweak Cop : ℝ)
      (rowCutConst rowPairConst rowTailConst rowPivotalConst rowSourceConst rowTraceConst
        rowSplitConst rowEnvelopeConst : ℝ),
    ∀ (Klook : ℝ) (profileOrder : ℕ) (Cprofile Cmark : ℝ) (Cform : ℕ → ℝ),
    (1 ≤ profileOrder → ∃ C > (0 : ℝ), ∃ L₀ : ℕ, ∀ L ≥ L₀, ∀ T : ℝ,
            EntryStanding L δ (max 2 M_B) c₀ K K' T
                Cb CopAbs Klook profileOrder Cop Cprofile Cmark Cform CI Cweak τe Re ae
                rowLoss rowDecay rowWindow rowPower rowWidth rowContactOrder rowMomentOrder rowTailOrder
                rowRadius rowThreshold rowCut rowCutConst rowPairConst rowTailConst rowPivotalConst
                rowSourceConst rowTraceConst rowSplitConst rowEnvelopeConst →
            ClockStoppedBounds L δ M_B (entryS0 L) T →
            ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
              entryS0 L ≤ flowTime L β → flowTime L β ≤ T →
              ∀ (z : ℝ) (k : EuclideanSpace ℝ (Fin 6)), 0 ≤ z →
                z ≤ flowLambda L β ^ (-(1 / 10 : ℝ)) →
                ‖k‖ * corrLength L β ≤ flowLambda L β ^ (-(1 / 1000000 : ℝ)) →
                open Classical in
                let f (x : Site) (ω : Bond → Bool) : ℝ :=
                  if x ∈ cluster ω 0 then clockTest (clockScale L β) z (pivotalDist ω 0 x) else 0
                let term (x : Site) :=
                  F16.latticePhase k x * ((∫ ω, f x ω ∂percolationMeasure L β) : ℂ)
                let fₖ := (∑' x, term x) / (chiReal L β : ℂ)
                0 < chiReal L β ∧ 0 < flowLambda L β ∧ z < clockScale L β ∧
                (∀ x, Integrable (f x) (percolationMeasure L β)) ∧ Summable term ∧
                ‖fₖ - (1 / (1 + z + (‖k‖ * corrLength L β) ^ 2 / 12) : ℝ)‖ ≤
                  C * flowLambda L β ^ e₀ * (1 + z) ^ 2) ∧
      (∃ C > (0 : ℝ), ∃ L₀ : ℕ, ∀ L ≥ L₀, ∀ T : ℝ,
        EntryStanding L δ (max 2 M_B) c₀ K K' T
            Cb CopAbs Klook profileOrder Cop Cprofile Cmark Cform CI Cweak τe Re ae
            rowLoss rowDecay rowWindow rowPower rowWidth rowContactOrder rowMomentOrder rowTailOrder
            rowRadius rowThreshold rowCut rowCutConst rowPairConst rowTailConst rowPivotalConst
            rowSourceConst rowTraceConst rowSplitConst rowEnvelopeConst →
        ClockStoppedBounds L δ M_B (entryS0 L) T →
        ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
          entryS0 L ≤ flowTime L β → flowTime L β ≤ T →
          ∀ z ∈ Set.Icc (0 : ℝ) 1,
            let p (r : ℝ≥0) := 1 - Real.exp (-((r : ℝ) * entryJ L))
            let w (ω : Bond → Bool) :=
              ∑' x : cluster ω 0, clockTest (clockScale L β) z (pivotalDist ω 0 x)
            let f₀ := (∫ ω, w ω ∂percolationMeasure L β) / chiReal L β
            z < clockScale L β ∧ 0 < chiReal L β ∧
            Integrable w (percolationMeasure L β) ∧
            |f₀ - (1 + z)⁻¹| ≤ C * flowLambda L β ∧
            ∃ γ : ℝ≥0, 0 < γ ∧ γ ≤ β ∧ p γ = p β * (1 - z / clockScale L β) ∧
              0 < chiReal L γ ∧
              |chiReal L β / chiReal L γ - (1 + z)| ≤ C * flowLambda L β)) := by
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
    have h_clock_connection_thinning_inequality := @Z6.clock_connection_thinning_inequality
    have h_clock_thinned_scalar_transform_and_susceptibility := @Z6.clock_thinned_scalar_transform_and_susceptibility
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
    @Z6.clock_connection_thinning_and_profiles_of_inputs (@h_clock_connection_thinning_inequality)
        (@h_clock_thinned_two_point_profile) (@h_clock_thinned_scalar_transform_and_susceptibility)

end Z6
