module

public import Mathlib
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.Defs.Frontier
public import Z6.Defs.Sec3
public import Z6.Defs.Sec6
public import Z6.Foundations.EntryParameters
public import Z6.Foundations.RootedLaw
public import Z6.Foundations.SquareDiagram
import Z6.Assembly.ContactOperatorSelfAdjoint
import Z6.Assembly.BetaDifferenceOnCommonBoundaryWindow
import Z6.Assembly.CommonBoundaryMiddleClusterMarginal
import Z6.Assembly.FutureVolumeExteriorFormula
import Z6.Assembly.FutureVolumeSemigroupMean
import Z6.Assembly.FutureVolumeSprinkling
import Z6.Assembly.GhostHittingScoreDerivativeBound
import Z6.Assembly.MomentGenerator
import Z6.Assembly.PhiBounds
import Z6.Assembly.PhiTimeDerivativeRayleigh
import Z6.Assembly.ScaleExponentLowerBound
import Z6.Assembly.StoppedScaleWindow
import Z6.Evolution.FutureFourierMarkTransport
import Z6.Evolution.FutureVolumeErrorNorms
import Z6.Evolution.FutureVolumeTransport
import Z6.Proofs.CommonBoundaryDyadicShellSum
import Z6.Proofs.CommonBoundaryLargeMiddleMass
import Z6.Proofs.CommonBoundaryMassBound
import Z6.Proofs.CommonBoundaryShellContactRateComparison
import Z6.Proofs.CommonBoundaryShellFutureVolumeMoment
import Z6.Proofs.CommonBoundarySmallMiddleMass
import Z6.Proofs.CommonBoundarySmallRateOverlap
import Z6.Proofs.FutureVolumeSquareRootTransport
import Z6.Proofs.FutureVolumeTerminalDerivative
import Z6.Proofs.GhostHittingFreeBoxLimit
import Z6.Proofs.GhostHittingIntensityComparison
import Z6.Proofs.PrimitiveBoundaryMassEstimates
import Z6.Proofs.SmallSeedBiasedComparison
import Z6.Proofs.SmallSeedIntensityAndLikelihood
import Z6.Proofs.SmallSeedStoppedLikelihoodBound
import Z6.Proofs.SmallSeedTiltedQueryBounds
import Z6.Assembly.BoundedMarksBoundaryPairing
import Z6.Assembly.EntryPivotalPointwiseInequalities
import Z6.Assembly.FutureWiredSeedTupleDomination
import Z6.Assembly.MarkProfileAttachmentRepresentation
import Z6.Assembly.SigmaTransformEqRayleigh
import Z6.Assembly.SpatialMomentFlow
import Z6.Assembly.SpatialMomentsStoppingSetup
import Z6.Evolution.FutureDistinctSeedMeanMass
import Z6.Evolution.FutureSeedPairMassError
import Z6.Evolution.FutureWiredSeedPairComparison
import Z6.Foundations.SmallFrequency
import Z6.Proofs.CrudeSpatialThreeTerm
import Z6.Proofs.FourierAttachmentReciprocalEvolution
import Z6.Proofs.ScalarFourierAttachmentRatioEstimate
import Z6.Proofs.ScalarFourierProfileComparison
import Z6.Proofs.ScalarFourierReciprocalEstimate
import Z6.Proofs.ScalarRatioDerivativeBeforeCrossing
import Z6.Proofs.ScalarRatioInitialTaylorEstimates
import Z6.Proofs.StoppedFourierSquareSublevel
import Z6.Proofs.StoppedFourierSquareTail
import Z6.Proofs.StoppedFourierSusceptibilityDifference
import Z6.Spatial.ConditionalSecondBadEvent
import Z6.Spatial.ConditionalSecondConcentration
import Z6.Spatial.ConditionalSecondHighDerivative
import Z6.Spatial.ConditionalSecondInterpolation
import Z6.Spatial.ConditionalSecondPlaneWave
import Z6.Spatial.ConditionalSecondTransformError
import Z6.Spatial.CrudeSpatialGronwallClosure
import Z6.Spatial.CrudeSpatialMomentBound
import Z6.Spatial.CrudeSpatialSigmaRecursion
import Z6.Spatial.CrudeSpatialWindowTransport
import Z6.Spatial.MarkProfileDerivativeBounds
import Z6.Spatial.SeedMomentLogConvexity
import Z6.Spatial.SpatialMixedPairBound
import Z6.Spatial.SpatialMomentsBadEventMixed
import Z6.Spatial.SpatialMomentsBadEventProb
import Z6.Spatial.SpatialMomentsExitClosure
import Z6.Spatial.SpatialMomentsPureDelayed
import Z6.Spatial.SpatialOneEndPairBound
import Z6.Spatial.SpatialPurePairBound
import Z6.Spatial.SpatialReroot
import Z6.Spatial.SpatialSeedBound
import Z6.Spatial.UniformSpatialMoments
import Z6.Spatial.RangeLeCorrlengthHistory
import all Z6.Proofs.CoarseSquareStopStrict
import Z6.Proofs.SquareDiagramProfileRateAux
import Z6.Proofs.LargeContactLowFrequencyCap
import Z6.Proofs.PhiTimeDerivativeRayleighAux
import all Z6.Proofs.BackwardAveragingFourierAdjoint
public import Z6.Proofs.BackwardAveragingFourierAdjointAux
public import Z6.Evolution.AlternatingClusterKernel
import all Z6.Evolution.AlternatingClusterKernel
import Z6.Proofs.ExceptionalMixedKernelHilbertSchmidtAux
public import Z6.Proofs.BackwardAdditiveMarkDissipationAux
import Z6.Proofs.ProjectedAttachmentOperatorTransportAux
import Z6.Proofs.ProjectedAttachmentOperatorTransport
import Z6.Proofs.FullAttachmentOperatorTransport
import Z6.Assembly.MixedContactTranslationKernelBound
import Z6.Assembly.BoxTruncation
import Z6.Assembly.ContactOperatorBoundaryForm
import Z6.Evolution.Generator
import Z6.Foundations.UniformIntegrability
import Z6.Proofs.AdmissibleKernelSchurBounds
import Z6.Proofs.BackwardAdditiveMarkDissipation
import Z6.Proofs.BackwardAveragingFourierAdjoint
import Z6.Proofs.ExceptionalMixedKernelHilbertSchmidt
import Z6.Proofs.MixedAttachmentKernelDecomposition
import Z6.Proofs.MixedContactMassIncrement
import Z6.Proofs.MixedContactPathSeriesDomination
import Z6.Proofs.MixedWindowEarlierRateException
import Z6.Proofs.MixedWindowFutureVolumeEstimates
import Z6.Proofs.PeelingActualContactPaths

/-! # Fixed-range profile estimates -/

public section

open MeasureTheory UnitAddTorus Filter Classical Set
open scoped NNReal ENNReal Topology ComplexConjugate

namespace Z6.Auxiliary1402

theorem boundary
    (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (hδ : δ ≤ 1e-8) (hc₀ : 0 < c₀) (hc₀₁ : c₀ ≤ 1)
    (Cb CopAbs Klook Cop : ℝ) :
  ∃ C > (0 : ℝ), ∃ L₀ : ℕ, ∀ L ≥ L₀, ∀ T : ℝ,
    EntryHistory L δ M c₀ K K' T →
    EntryOperatorProfiles Cb CopAbs Klook Cop L →
    ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
    entryS0 L / 2 ≤ flowTime L β → flowTime L β ≤ T →
    let d := flowLambda L β
    boundaryMass L β ≤ ENNReal.ofReal (C * d ^ (3 / 5 : ℝ)) ∧
    boundaryMass L β ≤ ENNReal.ofReal (C * flowG L β * d ^ (1 / 8 : ℝ)) := by
  have h_ghost_hitting_free_box_limit := @ghost_hitting_free_box_limit_of_inputs
    @ghost_hitting_score_derivative_bound
  have h_ghost_hitting_intensity_comparison := @ghost_hitting_intensity_comparison_of_inputs
    @ghost_hitting_score_derivative_bound @h_ghost_hitting_free_box_limit
  have h_small_seed_stopped_likelihood_bound := @small_seed_stopped_likelihood_bound_of_inputs
    @small_seed_tilted_query_bounds @h_ghost_hitting_intensity_comparison
  have h_small_seed_biased_comparison := @small_seed_biased_comparison_of_inputs
    @h_small_seed_stopped_likelihood_bound
  have h_small_seed_intensity_and_likelihood := @small_seed_intensity_and_likelihood_of_inputs
    @h_small_seed_biased_comparison @h_small_seed_stopped_likelihood_bound
  have h_common_boundary_small_middle_mass := @common_boundary_small_middle_mass_of_inputs
    @h_small_seed_intensity_and_likelihood @beta_difference_on_common_boundary_window
    @stopped_scale_window
  have h_common_boundary_small_rate_overlap := @common_boundary_small_rate_overlap_of_inputs
    @stopped_scale_window
  have h_common_boundary_large_middle_mass := @common_boundary_large_middle_mass_of_inputs
    @common_boundary_middle_cluster_marginal @h_common_boundary_small_rate_overlap
  have h_future_volume_error_norms := @future_volume_error_norms_of_inputs
    @future_volume_terminal_derivative @future_volume_semigroup_mean @future_volume_sprinkling
    @moment_generator
  have h_future_fourier_mark_transport := @future_fourier_mark_transport_of_inputs
    @future_volume_terminal_derivative @phi_time_derivative_rayleigh @future_volume_semigroup_mean
    @phi_bounds
  have h_future_volume_transport := @future_volume_transport_of_inputs @future_volume_semigroup_mean
    @future_volume_sprinkling @future_volume_terminal_derivative @h_future_volume_error_norms
    @h_future_fourier_mark_transport
  have h_common_boundary_shell_contact_rate_comparison := @common_boundary_shell_contact_rate_comparison_of_inputs
    @future_volume_exterior_formula @h_future_volume_transport @beta_difference_on_common_boundary_window
    @stopped_scale_window
  have h_future_volume_square_root_transport := @future_volume_square_root_transport_of_inputs
    @h_future_volume_transport @stopped_scale_window
  have h_common_boundary_shell_future_volume_moment := @common_boundary_shell_future_volume_moment_of_inputs
    @h_small_seed_intensity_and_likelihood @h_future_volume_square_root_transport
    @beta_difference_on_common_boundary_window @h_common_boundary_shell_contact_rate_comparison
    @stopped_scale_window
  have h_common_boundary_dyadic_shell_sum := @common_boundary_dyadic_shell_sum_of_inputs
    @common_boundary_middle_cluster_marginal @h_common_boundary_small_rate_overlap
    @h_common_boundary_shell_contact_rate_comparison @h_common_boundary_shell_future_volume_moment
    @scale_exponent_lower_bound @stopped_scale_window
  have h_common_boundary_mass_bound := @common_boundary_mass_bound_of_inputs
    @h_common_boundary_small_middle_mass @h_common_boundary_large_middle_mass
    @h_common_boundary_dyadic_shell_sum
  have h_primitive_boundary_mass_estimates := @primitive_boundary_mass_estimates_of_inputs
    @h_common_boundary_mass_bound @stopped_scale_window
  exact h_primitive_boundary_mass_estimates δ M c₀ K K' hδ hc₀ hc₀₁ Cb CopAbs Klook Cop

set_option linter.unusedVariables false in
theorem scalar
    (h_fourier_attachment_second_evolution : ∀ (L : ℕ) (hL : 1 ≤ L) (β : ℝ≥0)
    (hβ : (β : ℝ≥0∞) < criticalIntensity L) (θ : UnitAddTorus (Fin 6)),
    let ω (b : ℝ) := (∑' z, (sigmaLaw L b z : ℂ) • mFourier z θ).re
    let R (k : UnitAddTorus (Fin 6)) := (∑' z, (lossRDisp L β z : ℂ) • mFourier z k).re /
      (flowG L β ^ 2 * chiReal L β ^ 3)
    let N := volumeBiased L β fun A => (‖contactOperator L β (fourierMark θ) A‖₊ : ℝ≥0∞) ^ 2
    Summable (fun z => (sigmaLaw L β z : ℂ) • mFourier z θ) ∧
    (∀ k, Summable (fun z => (lossRDisp L β z : ℂ) • mFourier z k)) ∧ N < ⊤ ∧
    DifferentiableWithinAt ℝ (fun b : ℝ => phi L b.toNNReal θ) (Set.Ici 0) β ∧
    DifferentiableWithinAt ℝ ω (Set.Ici 0) β ∧
    timeDeriv L (fun b => phi L b.toNNReal θ) β = ω β - phi L β θ ∧
    timeDeriv L ω β = 2 * N.toReal - R θ - (2 + gRate L β) * ω β ∧
    |R θ| ≤ R 0 ∧ R 0 = 2 * (eta1 L β).toReal - gRate L β)
    (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (hδ : δ ≤ 1e-8)
    (hc₀ : 0 < c₀) (hc₀₁ : c₀ ≤ 1) (Cσ : ℝ) :
  ∃ C > (0 : ℝ), ∃ L₀ : ℕ, ∀ L ≥ L₀, ∀ T : ℝ,
    EntryHistory L δ M c₀ K K' T →
    EntrySigmaFourthMoment Cσ L →
    ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
    entryS0 L ≤ flowTime L β → flowTime L β ≤ T →
    ∀ θ : UnitAddTorus (Fin 6),
    let d := flowLambda L β
    let R := max 1 (torusFreqNorm θ * corrLength L β)
    R ≤ 4 * d ^ (-(1 / 128 : ℝ)) →
    let ω (b : ℝ) := (∑' z, (sigmaLaw L b z : ℂ) • mFourier z θ).re
    let a (b : ℝ) := ω b / phi L b.toNNReal θ ^ 2
    let ρ (b : ℝ≥0) := (torusFreqNorm θ * corrLength L b) ^ 2 / 12
    let ψ (θ : UnitAddTorus (Fin 6)) := profilePsi
      (WithLp.toLp 2 (Pi.single (0 : Fin 6) (torusFreqNorm θ * corrLength L β)))
    Summable (fun z => (sigmaLaw L β z : ℂ) • mFourier z θ) ∧
    |(phi L β θ)⁻¹ - 1 - ρ β| ≤ C * R ^ 4 * Real.sqrt d ∧
    |a β - 1| ≤ C * R ^ 4 * d * Real.log (1 / d) ∧
    ψ θ / C ≤ phi L β θ ∧ phi L β θ ≤ C * ψ θ ∧ ‖markRayleigh L β θ‖ ≤ C * ψ θ := by
  have h_fourier_attachment_reciprocal_evolution := @fourier_attachment_reciprocal_evolution_of_inputs
    h_fourier_attachment_second_evolution @sigma_transform_eq_rayleigh
  have h_future_distinct_seed_mean_mass := @future_distinct_seed_mean_mass_of_inputs @moment_generator
  have h_future_volume_error_norms := @future_volume_error_norms_of_inputs
    @future_volume_terminal_derivative @future_volume_semigroup_mean @future_volume_sprinkling
    @moment_generator
  have h_future_fourier_mark_transport := @future_fourier_mark_transport_of_inputs
    @future_volume_terminal_derivative @phi_time_derivative_rayleigh @future_volume_semigroup_mean
    @phi_bounds
  have h_future_volume_transport := @future_volume_transport_of_inputs @future_volume_semigroup_mean
    @future_volume_sprinkling @future_volume_terminal_derivative @h_future_volume_error_norms
    @h_future_fourier_mark_transport
  have h_future_seed_pair_mass_error := @future_seed_pair_mass_error_of_inputs
    @future_wired_seed_tuple_domination @h_future_distinct_seed_mean_mass @h_future_volume_transport
    @moment_generator @stopped_scale_window
  have h_future_wired_seed_pair_comparison := @future_wired_seed_pair_comparison_of_inputs
    @future_wired_seed_tuple_domination @h_future_distinct_seed_mean_mass @h_future_seed_pair_mass_error
  have h_crude_spatial_window_transport := @crude_spatial_window_transport_of_inputs @stopped_scale_window
    @moment_generator @h_future_volume_transport
  have h_range_le_corrLength_history := @range_le_corrLength_history_of_inputs @spatial_moment_flow
    @stopped_scale_window
  have h_crude_spatial_three_term := @crude_spatial_three_term_of_inputs
    @h_future_wired_seed_pair_comparison @h_crude_spatial_window_transport @h_range_le_corrLength_history
    @entry_pivotal_pointwise_inequalities
  have h_spatial_reroot := @spatial_reroot_of_inputs @h_future_volume_transport
  have h_spatial_seed_bound := @spatial_seed_bound_of_inputs @h_range_le_corrLength_history
    @h_spatial_reroot @future_volume_sprinkling @stopped_scale_window
  have h_spatial_one_end_pair_bound := @spatial_one_end_pair_bound_of_inputs @h_spatial_reroot
    @h_spatial_seed_bound @h_crude_spatial_window_transport
  have h_spatial_pure_pair_bound := @spatial_pure_pair_bound_of_inputs @h_spatial_one_end_pair_bound
    @h_spatial_seed_bound @h_crude_spatial_window_transport @h_spatial_reroot
  have h_spatial_mixed_pair_bound := @spatial_mixed_pair_bound_of_inputs @h_spatial_seed_bound
    @h_crude_spatial_window_transport @h_spatial_reroot
  have h_crude_spatial_sigma_recursion := @crude_spatial_sigma_recursion_of_inputs
    @h_crude_spatial_three_term @h_spatial_pure_pair_bound @h_spatial_mixed_pair_bound
    @stopped_scale_window
  have h_crude_spatial_gronwall_closure := @crude_spatial_gronwall_closure_of_inputs
    @h_crude_spatial_sigma_recursion @spatial_moment_flow @stopped_scale_window
  have h_crude_spatial_moment_bound := @crude_spatial_moment_bound_of_inputs
    @h_crude_spatial_gronwall_closure @spatial_moment_flow
  have h_spatial_moments_pure_delayed := @spatial_moments_pure_delayed_of_inputs
    @h_crude_spatial_three_term @h_spatial_pure_pair_bound @h_crude_spatial_moment_bound
    @stopped_scale_window
  have h_seed_moment_log_convexity := @seed_moment_log_convexity_of_inputs @h_spatial_one_end_pair_bound
  have h_conditional_second_plane_wave := @conditional_second_plane_wave_of_inputs @one_sub_phi_le
    @h_future_fourier_mark_transport @h_future_volume_transport @stopped_scale_window
  have h_conditional_second_transform_error := @conditional_second_transform_error_of_inputs
    @h_conditional_second_plane_wave @h_spatial_reroot @h_crude_spatial_moment_bound @stopped_scale_window
  have h_conditional_second_high_derivative := @conditional_second_high_derivative_of_inputs
    @h_spatial_seed_bound @h_spatial_reroot @h_crude_spatial_moment_bound @stopped_scale_window
  have h_conditional_second_interpolation := @conditional_second_interpolation_of_inputs
    @h_conditional_second_transform_error @h_conditional_second_high_derivative @stopped_scale_window
    @spatial_moment_flow
  have h_conditional_second_bad_event := @conditional_second_bad_event_of_inputs
    @h_conditional_second_interpolation @moment_generator @stopped_scale_window
  have h_conditional_second_concentration := @conditional_second_concentration_of_inputs
    @h_conditional_second_interpolation @h_conditional_second_bad_event
  have h_spatial_moments_bad_event_prob := @spatial_moments_bad_event_prob_of_inputs
    @h_conditional_second_concentration @spatial_moments_stopping_setup
  have h_spatial_moments_bad_event_mixed := @spatial_moments_bad_event_mixed_of_inputs
    @h_spatial_moments_bad_event_prob @h_spatial_seed_bound @h_spatial_reroot
    @h_crude_spatial_moment_bound @stopped_scale_window @spatial_moments_stopping_setup
    @h_crude_spatial_window_transport
  have h_spatial_moments_exit_closure := @spatial_moments_exit_closure_of_inputs
    @h_spatial_moments_pure_delayed @h_seed_moment_log_convexity @h_spatial_moments_bad_event_mixed
    @spatial_moment_flow @stopped_scale_window @spatial_moments_stopping_setup @h_crude_spatial_three_term
  have h_mark_profile_derivative_bounds := @mark_profile_derivative_bounds_of_inputs
    @h_spatial_moments_exit_closure @moment_generator @mark_profile_attachment_representation
    @contactOperator_self_adjoint
  have h_uniform_spatial_moments := @uniform_spatial_moments_of_inputs @h_spatial_moments_exit_closure
    @h_spatial_reroot @h_mark_profile_derivative_bounds
  have h_scalar_ratio_initial_taylor_estimates := @scalar_ratio_initial_taylor_estimates_of_inputs
    @h_uniform_spatial_moments @spatial_moment_flow @stopped_scale_window
  have h_scalar_ratio_derivative_before_crossing := @scalar_ratio_derivative_before_crossing_of_inputs
    @stopped_scale_window @h_fourier_attachment_reciprocal_evolution h_fourier_attachment_second_evolution
    @one_sub_phi_le
  have h_scalar_fourier_reciprocal_estimate := @scalar_fourier_reciprocal_estimate_of_inputs
    @h_fourier_attachment_reciprocal_evolution @h_scalar_ratio_initial_taylor_estimates
    @h_scalar_ratio_derivative_before_crossing @stopped_scale_window
  have h_scalar_fourier_attachment_ratio_estimate := @scalar_fourier_attachment_ratio_estimate_of_inputs
    @h_scalar_ratio_derivative_before_crossing @h_scalar_ratio_initial_taylor_estimates
    @h_scalar_fourier_reciprocal_estimate
  have h_scalar_fourier_profile_comparison := @scalar_fourier_profile_comparison_of_inputs
    @h_scalar_fourier_reciprocal_estimate @h_scalar_fourier_attachment_ratio_estimate
    @sigma_transform_eq_rayleigh
  exact h_scalar_fourier_profile_comparison δ M c₀ K K' hδ hc₀ hc₀₁ Cσ

-- Fix the coarse stop tolerance before L, then choose a time for each accuracy.
set_option linter.unusedVariables false in
open Auxiliary1192 in
theorem square_late
    (h_fourier_attachment_second_evolution : ∀ (L : ℕ) (hL : 1 ≤ L) (β : ℝ≥0)
    (hβ : (β : ℝ≥0∞) < criticalIntensity L) (θ : UnitAddTorus (Fin 6)),
    let ω (b : ℝ) := (∑' z, (sigmaLaw L b z : ℂ) • mFourier z θ).re
    let R (k : UnitAddTorus (Fin 6)) := (∑' z, (lossRDisp L β z : ℂ) • mFourier z k).re /
      (flowG L β ^ 2 * chiReal L β ^ 3)
    let N := volumeBiased L β fun A => (‖contactOperator L β (fourierMark θ) A‖₊ : ℝ≥0∞) ^ 2
    Summable (fun z => (sigmaLaw L β z : ℂ) • mFourier z θ) ∧
    (∀ k, Summable (fun z => (lossRDisp L β z : ℂ) • mFourier z k)) ∧ N < ⊤ ∧
    DifferentiableWithinAt ℝ (fun b : ℝ => phi L b.toNNReal θ) (Set.Ici 0) β ∧
    DifferentiableWithinAt ℝ ω (Set.Ici 0) β ∧
    timeDeriv L (fun b => phi L b.toNNReal θ) β = ω β - phi L β θ ∧
    timeDeriv L ω β = 2 * N.toReal - R θ - (2 + gRate L β) * ω β ∧
    |R θ| ≤ R 0 ∧ R 0 = 2 * (eta1 L β).toReal - gRate L β)
    (τ R₀ : ℝ) (hτ : 0 < τ) (hR₀ : 0 < R₀)
    (hcut : (1 / (1 + R₀ ^ 2 / 12)) ^ 2 < 1 / 1000)
    (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (hδ : δ ≤ 1e-8) (hc₀ : 0 < c₀) (hc₀₁ : c₀ ≤ 1)
    (Cb CopAbs Klook Cop : ℝ) :
  ∃ L₀ : ℕ, ∀ L ≥ L₀, ∀ e > (0 : ℝ), ∃ t₀ : ℝ, ∀ T : ℝ,
    EntryHistory L δ M c₀ K K' T →
    EntryOperatorProfiles Cb CopAbs Klook Cop L →
    ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
    t₀ ≤ flowTime L β → flowTime L β ≤ T →
    open Classical in
    let Mark := Set (Fin 6 → ℤ) → ℂ
    let op := F22.clusterOperatorNorm L
    let B (b : ℝ≥0) := markedBlock L b (fun _ _ _ _ => 1)
    let perp (b : ℝ≥0) k (f : Mark) := f - markProjection L b k f
    let left (b : ℝ≥0) k (f : Mark) := perp b k (B b f)
    let both (b : ℝ≥0) k (f : Mark) := left b k (perp b k f)
    let square (b : ℝ≥0) := ∑' (x : Fin 6 → ℤ) (y : Fin 6 → ℤ) (z : Fin 6 → ℤ),
      twoPoint L b x * twoPoint L b (y - x) * twoPoint L b (z - y) * twoPoint L b (-z)
    let ratio (b : ℝ≥0) := flowV L b ^ 2 * (square b).toReal / chiReal L b / flowLambda L b
    let pstop (b : ℝ≥0) := ⨆ k, op b k (both b k)
    let fstop (b : ℝ≥0) := ⨆ k, ⨆ (_ : R₀ ≤ torusFreqNorm k * corrLength L b), op b k (B b)
    let stopped (b : ℝ≥0) := |ratio b - 1| ≤ τ ∧ pstop b ≤ 1 / 16 ∧ fstop b ≤ 1 / 100
    (∀ b : ℝ≥0, (b : ℝ≥0∞) < criticalIntensity L →
      entryS0 L / 2 ≤ flowTime L b → flowTime L b ≤ flowTime L β → stopped b) →
    |ratio β - 1| < e := by
  have h_stopped_fourier_susceptibility_difference := @stopped_fourier_susceptibility_difference_of_inputs
    @entry_pivotal_pointwise_inequalities @stopped_scale_window
  have h_stopped_fourier_square_sublevel := @stopped_fourier_square_sublevel_of_inputs
    @h_stopped_fourier_susceptibility_difference @stopped_scale_window
  have h_stopped_fourier_square_tail := @stopped_fourier_square_tail_of_inputs
    @h_stopped_fourier_square_sublevel @bounded_marks_boundary_pairing
    h_fourier_attachment_second_evolution @stopped_scale_window @sigma_transform_eq_rayleigh
  obtain ⟨Ct, hCt, Lt, tail⟩ := h_stopped_fourier_square_tail τ R₀ hτ hR₀ hcut
    δ M c₀ K K' hδ hc₀ hc₀₁ Cb CopAbs Klook Cop
  obtain ⟨Cp, hCp, Lp, profile⟩ := scalar h_fourier_attachment_second_evolution
    δ M c₀ K K' hδ hc₀ hc₀₁ (2 * (72 * (|K 2| + 1) + 64))
  obtain ⟨Cbnd, hCbnd, Lb, boundary⟩ := Auxiliary1402.boundary
    δ M c₀ K K' hδ hc₀ hc₀₁ Cb CopAbs Klook Cop
  obtain ⟨c, hc, Ctime, hCtime, Cw, hCw, _, _, Lw, window⟩ :=
    stopped_scale_window (1 / 1000000) 1 (by norm_num) (by norm_num) δ M c₀ K K' hc₀ hc₀₁
  let A := c₀⁻¹ + 44
  let m := min 1 (continuumC4 * (c ^ 2 / 4) ^ 2)
  let D := ∫ w : EuclideanSpace ℝ (Fin 6), profilePsi w ^ (7 / 2 : ℝ)
  have hD : 0 ≤ D := integral_nonneg fun w => by dsimp [profilePsi]; positivity
  let B := Ct * (1 + A + 2 * Cbnd * (1 + Cw))
  let C := ((4 * (Real.pi ^ 3 / 6) * Cp + 4 * D) / (2 * Real.pi) ^ 6 + B) / continuumC4
  have hA : 0 < A := by dsimp [A]; positivity
  have hB : 0 < B := by dsimp [B]; positivity
  have hC4 : 0 < continuumC4 := by unfold continuumC4; positivity
  refine ⟨max (max Lt Lp) (max (max Lb Lw) 1), ?_⟩
  intro L hL e he
  obtain ⟨η, hη, hsmall⟩ := small_powers he R₀ C
  refine ⟨max (entryS0 L) (max (1 + Ctime / η) (2 * (A ^ 2 / m))), ?_⟩
  intro T hist op β hβ hlate hT Mark opNorm B₀ perp left both square ratio pstop fstop stopped hstop
  simp only [max_le_iff] at hL hlate
  obtain ⟨⟨hLt, hLp⟩, ⟨hLb, hLw⟩, hL1⟩ := hL
  obtain ⟨ht, hlate₁, hlate₂⟩ := hlate
  have hbcrit : ENNReal.ofReal (β : ℝ) < criticalIntensity L := by simpa using hβ
  have hs₀ : 0 ≤ entryS0 L := by rw [entryS0_eq]; positivity
  have hhalf : entryS0 L / 2 ≤ flowTime L β := by linarith
  obtain ⟨recip, win, basic⟩ := window L hLw T hist
  obtain ⟨hb, -, htime, hg, hv, -⟩ := basic β hβ hhalf hT
  have βpos : 0 < β := by exact_mod_cast (show (0 : ℝ) < β by linarith)
  let d := flowLambda L β
  let Ω := d ^ (-(1 / 1000000 : ℝ))
  have hd : 0 < d := flowLambda_pos hL1 (by exact_mod_cast βpos) hbcrit
  have hdη : d < η := by
    by_contra! hn
    have hw := div_le_div_of_nonneg_left hCtime.le hη hn
    change flowTime L β ≤ Ctime / d at htime
    linarith
  obtain ⟨hdlt, hp, hstrict⟩ := hsmall d hd hdη
  have hd1 := hdlt.le
  have hpows (r : ℝ) (hr : (1 / 4000000 : ℝ) ≤ r) :
      d ^ r ≤ d ^ (1 / 4000000 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_ge hd hd1 hr
  obtain ⟨x, hx, hxb, hxTime⟩ := Auxiliary269.exists_entry_time hL1 hβ ht
  let β₀ : ℝ≥0 := ⟨x, by linarith⟩
  have hβ₀ : (β₀ : ℝ≥0∞) < criticalIntensity L :=
    (ENNReal.coe_le_coe.2 (show β₀ ≤ β from hxb)).trans_lt hβ
  have hβ₀time : flowTime L β₀ = entryS0 L := hxTime
  have hlower := (hist.2 β₀ hβ₀ (by rw [hβ₀time]; linarith) hβ₀time.le).2.1
  have hinv := (recip β₀ hβ₀ hβ₀time β hβ ht hT).1.2
  have hinv' : d⁻¹ ≤ c₀⁻¹ * (rangeCount L : ℝ) + 11 * flowTime L β := by
    have hj := entryJ_pos hL1
    have hcoup := (inv_le_inv₀ ((mul_pos hc₀ hj).trans_le hlower) (mul_pos hc₀ hj)).2 hlower
    rw [mul_inv, show (entryJ L)⁻¹ = (rangeCount L : ℝ) by simp [entryJ]] at hcoup
    have hslope := mul_le_mul_of_nonneg_right (show 21 / 2 + δ ≤ (11 : ℝ) by linarith)
      (sub_nonneg.mpr ht)
    have hle := mul_le_mul_of_nonneg_left (sub_le_self (flowTime L β) hs₀) (by norm_num : (0 : ℝ) ≤ 11)
    change d⁻¹ ≤ _ + _ at hinv
    exact hinv.trans (add_le_add hcoup (hslope.trans hle))
  have hlarge : A ^ 2 / m ≤ flowTime L β / 2 := by
    linarith only [hlate₂]
  obtain ⟨hentry, hξ, hΩξ⟩ := coupling_scales hL1 hbcrit hb hd hd1 hc₀ hc rfl rfl ht hinv'
    (A := A) (m := m) rfl rfl hlarge hg hv
  obtain ⟨-, -, -, compare, βs, hsb, hsTime, hsEq⟩ := win β hβ ht hT
  have hlog : Real.log (1 / d) = -Real.log d := by rw [one_div, Real.log_inv]
  have hlogpos : 0 < Real.log (1 / d) := Real.log_pos ((lt_div_iff₀ hd).2 (by linarith))
  have hslt : βs < β := hsb.lt_of_ne (by
    intro he; rw [he] at hsEq; linarith)
  -- Use the stops only in the tail estimate.
  have htBound := tail L hLt T hist op βs β hslt hβ hsTime ht hT hstop

  let h := flowTime L β - flowTime L βs
  let ε := ⨆ b : Icc βs β, boundaryMass L b
  have hh : h = (1 / 1000000 : ℝ) * Real.log (1 / d) := by dsimp [h]; linarith
  have hdecay : Real.exp (-h / 3) = d ^ (1 / 3000000 : ℝ) := by
    rw [hh, hlog, Real.rpow_def_of_pos hd]; congr 1; ring
  have hcutoff : R₀ * Real.exp (h / 2) ≤ Ω := by
    have he : Real.exp (h / 2) = d ^ (-(1 / 2000000 : ℝ)) := by
      rw [hh, hlog, Real.rpow_def_of_pos hd]; congr 1; ring
    rw [he, show Ω = d ^ (-(1 / 2000000 : ℝ) + -(1 / 2000000 : ℝ)) by
      dsimp only [Ω]; congr 1; norm_num, Real.rpow_add hd]
    gcongr
  have hdlog : d * Real.log (1 / d) ≤ 1 := by
    have hv := (mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (by positivity : 0 < 1 / d)) hd.le)
    have he : d * (1 / d - 1) = 1 - d := by field_simp
    linarith
  have hgpos : 0 < flowG L β := (mul_pos hc (by positivity)).trans_le hg
  -- The primitive boundary estimate uses G at each earlier time.
  -- Compare it to the endpoint G before taking the supremum.
  have hε : ε.toReal / flowG L β ≤ 2 * Cbnd * (1 + Cw) * d ^ (1 / 8 : ℝ) := by
    apply (div_le_iff₀ hgpos).2
    have he : ε ≤ ENNReal.ofReal ((2 * Cbnd * (1 + Cw) * d ^ (1 / 8 : ℝ)) * flowG L β) := by
      refine iSup_le fun b => ?_
      have hbc := (ENNReal.coe_le_coe.2 b.2.2).trans_lt hβ
      have hbcr : ENNReal.ofReal (b.1 : ℝ) < criticalIntensity L := by simpa using hbc
      have hbelow := Auxiliary269.time_mono b.2.2 (susceptibility_lt_top hβ).ne
      have habove := Auxiliary269.time_mono b.2.1 (susceptibility_lt_top hbc).ne
      have hwind := compare b.1 b.2.2 (by linarith only [habove, hsEq])
      have hGb : flowG L b.1 ≤ (1 + Cw) * flowG L β := by
        have ht' := (abs_le.mp hwind.2.1).2
        have hle := mul_le_mul_of_nonneg_left hdlog hCw.le
        have hle' : flowG L b.1 / flowG L β ≤ 1 + Cw := by
          change flowG L b.1 / flowG L β - 1 ≤ Cw * d * Real.log (1 / d) at ht'
          rw [mul_assoc] at ht'
          linarith only [ht', hle]
        exact (div_le_iff₀ hgpos).1 hle'
      have bhalf := hsTime.trans habove
      obtain ⟨hb₁, -⟩ := basic b.1 hbc bhalf (hbelow.trans hT)
      have hdb := flowLambda_pos hL1 (by linarith only [hb₁]) hbcr
      have hDb : flowLambda L b.1 ^ (1 / 8 : ℝ) ≤ 2 * d ^ (1 / 8 : ℝ) := calc
        _ ≤ (2 * d) ^ (1 / 8 : ℝ) := Real.rpow_le_rpow hdb.le hwind.1 (by norm_num)
        _ = (2 : ℝ) ^ (1 / 8 : ℝ) * d ^ (1 / 8 : ℝ) := Real.mul_rpow (by norm_num) hd.le
        _ ≤ _ := by
          gcongr
          calc
            (2 : ℝ) ^ (1 / 8 : ℝ) ≤ (2 : ℝ) ^ (1 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
            _ = 2 := Real.rpow_one _
      refine (boundary L hLb T hist op b.1 hbc (hsTime.trans habove) (hbelow.trans hT)).2.trans
        (ENNReal.ofReal_le_ofReal ?_)
      calc
        _ ≤ Cbnd * ((1 + Cw) * flowG L β) * (2 * d ^ (1 / 8 : ℝ)) := by
          exact mul_le_mul (mul_le_mul_of_nonneg_left hGb hCbnd.le) hDb
            (Real.rpow_nonneg hdb.le _) (mul_nonneg hCbnd.le (by positivity))
        _ = _ := by ring
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top he).trans
      (ENNReal.toReal_ofReal (by positivity)).le
  have htail : (∫⁻ k in {k | Ω ≤ torusFreqNorm k * corrLength L β},
      ENNReal.ofReal (phi L β k ^ 4) ∂nuMeasure L β) ≤
      ENNReal.ofReal (B * d ^ (1 / 4000000 : ℝ)) := by
    refine (lintegral_mono_set (fun k hk => hcutoff.trans hk)).trans
      (htBound.2.trans (ENNReal.ofReal_le_ofReal ?_))
    change Ct * (Real.exp (-h / 3) + Real.exp (entryS0 L / 2) / chiReal L β +
      ε.toReal / flowG L β) ≤ _
    rw [hdecay]
    have hsum := add_le_add (add_le_add (hpows (1 / 3000000) (by norm_num)) hentry) hε
    have hd' : d ≤ d ^ (1 / 4000000 : ℝ) := by simpa using hpows 1 (by norm_num)
    calc
      _ ≤ Ct * (d ^ (1 / 4000000 : ℝ) + A * d +
        2 * Cbnd * (1 + Cw) * d ^ (1 / 8 : ℝ)) := mul_le_mul_of_nonneg_left hsum hCt.le
      _ ≤ Ct * (d ^ (1 / 4000000 : ℝ) + A * d ^ (1 / 4000000 : ℝ) +
        2 * Cbnd * (1 + Cw) * d ^ (1 / 4000000 : ℝ)) :=
        mul_le_mul_of_nonneg_left
          (add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_left hd' hA.le))
            (mul_le_mul_of_nonneg_left (hpows (1 / 8) (by norm_num)) (by positivity))) hCt.le
      _ = _ := by unfold B; ring
  have hΩ : 0 < Ω := by dsimp [Ω]; positivity
  have hinterior (k : UnitAddTorus (Fin 6)) (hk : torusFreqNorm k * corrLength L β < Ω) :
      |(phi L β k)⁻¹ - 1 - (torusFreqNorm k * corrLength L β) ^ 2 / 12| ≤ Cp * d ^ (2 / 100000 : ℝ) := by
    obtain ⟨hball, hbound⟩ := ball_bound hd hd1 hCp hk
    exact (profile L hLp T hist (entry_sigma hL1 hist) β hβ ht hT k hball).2.1.trans hbound
  -- The volume cost of the ball still leaves a positive power of d.
  have htotal := Auxiliary434.fourier_integral_error hβ hL1 hξ hΩ hΩξ hinterior htail (by positivity)
  have he1 : Ω ^ 6 * d ^ (2 / 100000 : ℝ) ≤ d ^ (1 / 4000000 : ℝ) := by
    dsimp [Ω]
    rw [← Real.rpow_mul_natCast hd.le, ← Real.rpow_add hd]
    exact hpows _ (by norm_num)
  have he2 : 1 / Ω ≤ d ^ (1 / 4000000 : ℝ) := by
    change 1 / (d ^ (-(1 / 1000000 : ℝ))) ≤ _
    rw [Real.rpow_neg hd.le, one_div, inv_inv]
    exact hpows _ (by norm_num)
  have htotal' : |(∫ k, phi L β k ^ 4 ∂nuMeasure L β) - continuumC4| ≤
      ((4 * (Real.pi ^ 3 / 6) * Cp + 4 * D) / (2 * Real.pi) ^ 6 + B) * d ^ (1 / 4000000 : ℝ) :=
    htotal.trans (by
      have h₁ := mul_le_mul_of_nonneg_left he1 (show 0 ≤ 4 * (Real.pi ^ 3 / 6) * Cp by positivity)
      have h₂ := mul_le_mul_of_nonneg_left he2 (show 0 ≤ 4 * D by positivity)
      have h₃ := div_le_div_of_nonneg_right (add_le_add h₁ h₂) (by positivity : 0 ≤ (2 * Real.pi) ^ 6)
      change (4 * (Real.pi ^ 3 / 6) * Ω ^ 6 * (Cp * d ^ (2 / 100000 : ℝ)) +
        4 / Ω * D) / (2 * Real.pi) ^ 6 + B * d ^ (1 / 4000000 : ℝ) ≤ _
      convert add_le_add_right h₃ (B * d ^ (1 / 4000000 : ℝ)) using 1 <;> ring)
  refine lt_of_le_of_lt ?_ hstrict
  change |(flowV L β ^ 2 * (square β).toReal / chiReal L β) / d - 1| ≤ _
  rw [show flowV L β ^ 2 * (square β).toReal / chiReal L β =
    d / continuumC4 * ∫ k, phi L β k ^ 4 ∂nuMeasure L β from square_diagram_normalization hL1 βpos hβ]
  rw [show ∀ x : ℝ, (d / continuumC4 * x) / d - 1 = (x - continuumC4) / continuumC4 by
    intro x; field_simp]
  rw [abs_div, abs_of_pos hC4]
  exact (div_le_div_of_nonneg_right htotal' hC4.le).trans_eq (by unfold C; ring)

end Z6.Auxiliary1402
end
