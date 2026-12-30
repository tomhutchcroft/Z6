module

public import Mathlib
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.Defs.Sec10
public import Z6.Defs.Sec7
public import Z6.Defs.Sec9
public import Z6.Defs.Sec3
public import Z6.Defs.Sec5
public import Z6.Defs.Sec6
public import Z6.Defs.Frontier
public import Z6.Combinatorics.PivotalMonotone
public import Z6.External.Russo
public import Z6.Foundations.EntryParameters
public import Z6.Foundations.SquareDiagram
public import Z6.Defs.EntryStanding
import Z6.Proofs.PivotalTruncatedExponentialBoundAlt
import Z6.Proofs.PivotalVolumeMomentBound
import Z6.Proofs.PivotalShortStretchBoundAlt
import Z6.Proofs.UniformPivotalTailBounds
import Z6.Evolution.Generator
import Z6.Assembly.FutureVolumeSemigroupMean
import Z6.Assembly.FutureVolumeSprinkling
import Z6.Proofs.FutureVolumeTerminalDerivative
import Z6.Assembly.MomentGenerator
import Z6.Evolution.FutureVolumeErrorNorms
import Z6.Assembly.FutureFourierMarkTransport
import Z6.Evolution.FutureVolumeTransport
import Z6.Assembly.NormalizedVolumeMomentEvolution
import Z6.Assembly.FirstSecondAttachRateBounds
import Z6.Assembly.StoppedScaleWindow
import Z6.Assembly.MarkedAttachmentMeans
import Z6.Assembly.FutureWiredSeedTupleDomination
import Z6.Evolution.FutureDistinctSeedMeanMass
import Z6.Evolution.FutureSeedPairMassError
import Z6.Evolution.FutureWiredSeedPairComparison
import Z6.Evolution.StoppedFutureVolumeMarks
import Z6.Evolution.FutureVolumePairMomentUpper
import Z6.Proofs.FutureSeedVolumeMomentBound
import Z6.Proofs.FutureSeedMomentRemainderPairs
import Z6.Evolution.StoppedPairVolumeMomentBounds
import Z6.Evolution.StoppedCrudeVolumeMomentInduction
import Z6.Evolution.StoppedLowNormalizedVolumeMoments
import Z6.Assembly.BoxTruncation
import Z6.Foundations.UniformIntegrability
import Z6.Proofs.StoppedSingleFutureVolumeMarkEvolution
import Z6.Evolution.StoppedRefinedPairVolumeMomentBound
import Z6.Evolution.StoppedVolumeMomentFinalInduction
import Z6.Evolution.StoppedNormalizedVolumeMoments
import Z6.Assembly.FlowGFlowVBounds
import Z6.Proofs.DeletedPivotalScaledShellMoments
import Z6.Spatial.CrudeSpatialWindowTransport
import Z6.Assembly.RangeLeCorrLengthHistory
import Z6.Assembly.EntryPivotalPointwiseInequalities
import Z6.Proofs.CrudeSpatialThreeTerm
import Z6.Spatial.SpatialReroot
import Z6.Spatial.SpatialSeedBound
import Z6.Spatial.SpatialOneEndPairBound
import Z6.Spatial.SpatialPurePairBound
import Z6.Spatial.SpatialMixedPairBound
import Z6.Spatial.CrudeSpatialSigmaRecursion
import Z6.Assembly.SpatialMomentFlow
import Z6.Spatial.CrudeSpatialGronwallClosure
import Z6.Spatial.CrudeSpatialMomentBound
import Z6.Spatial.SpatialMomentsPureDelayed
import Z6.Spatial.SeedMomentLogConvexity
import Z6.Foundations.SmallFrequency
import Z6.Spatial.ConditionalSecondPlaneWave
import Z6.Spatial.ConditionalSecondTransformError
import Z6.Spatial.ConditionalSecondHighDerivative
import Z6.Spatial.ConditionalSecondInterpolation
import Z6.Spatial.ConditionalSecondBadEvent
import Z6.Spatial.ConditionalSecondConcentration
import Z6.Assembly.SpatialMomentsStoppingSetup
import Z6.Spatial.SpatialMomentsBadEventProb
import Z6.Spatial.SpatialMomentsBadEventMixed
import Z6.Spatial.SpatialMomentsExitClosure
import Z6.Assembly.MarkProfileAttachmentRepresentation
import Z6.Assembly.ContactOperatorSelfAdjoint
import Z6.Spatial.MarkProfileDerivativeBounds
import Z6.Spatial.UniformSpatialMoments
import Z6.Assembly.ResolvedTwoContactMassAndMarginal
import Z6.Assembly.AttachmentRowMarginalAndLossBounds
import Z6.Assembly.AttachmentNormalization
import Z6.Proofs.JoiningPairVolumeMoment
import Z6.Proofs.PairNormalizedContactMomentAlt
import Z6.Proofs.JoiningPairRateMoment
import Z6.Foundations.ClusterConditioning
import Z6.Proofs.SelectingContactPivotalVolumeTail
import Z6.Proofs.PivotalPairAllPowerTail
import Z6.Proofs.JoiningPairMomentsAndPowerTails
import Z6.Proofs.ResolvedOneContactPolynomialMoments
import Z6.Proofs.OneContactWeightedPolynomialThreshold
import Z6.Proofs.TwoContactPolynomialReductionToOne
import Z6.Proofs.PolynomialTestsOfOneAndTwoContacts
import Z6.Proofs.TwoContactRerootingWithInverseCollapsedVolumeAux
import Z6.Proofs.TruncatePairContactLossVolumeMarks
import Z6.Proofs.TripleContactPairMoments
import Z6.Proofs.DeletedPivotalScaledShellMomentsAux
import Z6.Spatial.PivotalPathSwitchingAux
import all Z6.Proofs.TwoEndDeficitAndPathChordBoundsAux
import all Z6.Proofs.MarkedPathRootResidualAfterClosingAux
import Z6.Proofs.DeficitPathExteriorRootPivotalTailAux
import Z6.Proofs.ResolvedOneContactPolynomialMomentsAux

/-! # Contact moments for the marked root tail -/

public section

open Classical Filter MeasureTheory UnitAddTorus Set
open scoped NNReal ENNReal Topology ComplexConjugate Pointwise BigOperators

namespace Z6
namespace Auxiliary2977.PathErrorMajorantsAfterTruncationChoice

open Auxiliary536
variable {L : ℕ} {β : ℝ≥0}

private theorem moments (r : ℕ) (δ M c₀ : ℝ) (K K' : ℕ → ℝ)
    (hδ : δ ≤ 1e-8) (hc₀ : 0 < c₀) (hc₁ : c₀ ≤ 1) :
    ∃ C > (0 : ℝ), ∃ L₀ : ℕ, ∀ L ≥ L₀, ∀ T, EntryHistory L δ M c₀ K K' T →
      ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L → entryS0 L ≤ flowTime L β →
        flowTime L β ≤ T →
        twoBracket L β (fun ω A F _ _ _ y =>
          Auxiliary530.gfull L β 0 0 (r+1) r ω A F (y 0) (y 1)) ≤ ENNReal.ofReal C := by
  have aux25_pivotal_volume_moment_bound := @pivotal_volume_moment_bound_of_inputs
    @pivotal_truncated_exponential_bound

  have aux25_uniform_pivotal_tail_bounds := @uniform_pivotal_tail_bounds_of_inputs
    @pivotal_truncated_exponential_bound @aux25_pivotal_volume_moment_bound @pivotal_short_stretch_bound

  have aux25_future_volume_error_norms := @future_volume_error_norms_of_inputs
    @future_volume_terminal_derivative @future_volume_semigroup_mean @future_volume_sprinkling
    @moment_generator

  have aux25_future_volume_transport := @future_volume_transport_of_inputs
    @future_volume_semigroup_mean @future_volume_sprinkling @future_volume_terminal_derivative
    @aux25_future_volume_error_norms @future_fourier_mark_transport

  have aux25_future_distinct_seed_mean_mass := @future_distinct_seed_mean_mass_of_inputs
    @moment_generator

  have aux25_future_seed_pair_mass_error := @future_seed_pair_mass_error_of_inputs
    @future_wired_seed_tuple_domination @aux25_future_distinct_seed_mean_mass @aux25_future_volume_transport
    @moment_generator @stopped_scale_window

  have aux25_future_wired_seed_pair_comparison := @future_wired_seed_pair_comparison_of_inputs
    @future_wired_seed_tuple_domination @aux25_future_distinct_seed_mean_mass
    @aux25_future_seed_pair_mass_error

  have aux25_stopped_future_volume_marks := @stopped_future_volume_marks_of_inputs
    @stopped_scale_window @aux25_future_volume_transport

  have aux25_future_volume_pair_moment_upper := @future_volume_pair_moment_upper_of_inputs
    @aux25_future_wired_seed_pair_comparison @aux25_stopped_future_volume_marks

  have aux25_stopped_pair_volume_moment_bounds := @stopped_pair_volume_moment_bounds_of_inputs
    @aux25_future_volume_pair_moment_upper @future_seed_volume_moment_bound
    @future_seed_moment_remainder_pairs @aux25_future_volume_transport @stopped_scale_window

  have aux25_stopped_crude_volume_moment_induction := @stopped_crude_volume_moment_induction_of_inputs
    @normalized_volume_moment_evolution @aux25_stopped_pair_volume_moment_bounds @stopped_scale_window

  have aux25_stopped_low_normalized_volume_moments := @stopped_low_normalized_volume_moments_of_inputs
    @normalized_volume_moment_evolution @first_second_attach_rate_bounds @stopped_scale_window
    @marked_attachment_means @moment_generator @aux25_stopped_crude_volume_moment_induction

  have aux25_stopped_single_future_volume_mark_evolution :=
    @stopped_single_future_volume_mark_evolution_of_inputs @merger_generator_deriv.{0}
    @aux25_future_volume_transport @aux25_stopped_low_normalized_volume_moments @stopped_scale_window
    @aux25_stopped_future_volume_marks @box_truncation @subcritical_uniform_integrability

  have aux25_stopped_refined_pair_volume_moment_bound :=
    @stopped_refined_pair_volume_moment_bound_of_inputs @aux25_stopped_single_future_volume_mark_evolution
    @aux25_future_volume_pair_moment_upper @future_seed_volume_moment_bound
    @future_seed_moment_remainder_pairs @moment_generator @stopped_scale_window

  have aux25_stopped_volume_moment_final_induction := @stopped_volume_moment_final_induction_of_inputs
    @aux25_stopped_refined_pair_volume_moment_bound @normalized_volume_moment_evolution
    @aux25_stopped_low_normalized_volume_moments @stopped_scale_window

  have aux25_stopped_normalized_volume_moments := @stopped_normalized_volume_moments_of_inputs
    @aux25_stopped_volume_moment_final_induction

  have aux25_deleted_pivotal_scaled_shell_moments := @deleted_pivotal_scaled_shell_moments_of_inputs
    @aux25_uniform_pivotal_tail_bounds @aux25_stopped_normalized_volume_moments @stopped_scale_window
    @flowG_flowV_bounds

  have aux25_crude_spatial_window_transport := @crude_spatial_window_transport_of_inputs
    @stopped_scale_window @moment_generator @aux25_future_volume_transport

  have aux25_crude_spatial_three_term := @crude_spatial_three_term_of_inputs
    @aux25_future_wired_seed_pair_comparison @aux25_crude_spatial_window_transport
    @range_le_corrLength_history @entry_pivotal_pointwise_inequalities

  have aux25_spatial_reroot := @spatial_reroot_of_inputs @aux25_future_volume_transport

  have aux25_spatial_seed_bound := @spatial_seed_bound_of_inputs @range_le_corrLength_history
    @aux25_spatial_reroot @future_volume_sprinkling @stopped_scale_window

  have aux25_spatial_one_end_pair_bound := @spatial_one_end_pair_bound_of_inputs @aux25_spatial_reroot
    @aux25_spatial_seed_bound @aux25_crude_spatial_window_transport

  have aux25_spatial_pure_pair_bound := @spatial_pure_pair_bound_of_inputs
    @aux25_spatial_one_end_pair_bound @aux25_spatial_seed_bound @aux25_crude_spatial_window_transport
    @aux25_spatial_reroot

  have aux25_spatial_mixed_pair_bound := @spatial_mixed_pair_bound_of_inputs @aux25_spatial_seed_bound
    @aux25_crude_spatial_window_transport @aux25_spatial_reroot

  have aux25_crude_spatial_sigma_recursion := @crude_spatial_sigma_recursion_of_inputs
    @aux25_crude_spatial_three_term @aux25_spatial_pure_pair_bound @aux25_spatial_mixed_pair_bound
    @stopped_scale_window

  have aux25_crude_spatial_gronwall_closure := @crude_spatial_gronwall_closure_of_inputs
    @aux25_crude_spatial_sigma_recursion @spatial_moment_flow @stopped_scale_window

  have aux25_crude_spatial_moment_bound := @crude_spatial_moment_bound_of_inputs
    @aux25_crude_spatial_gronwall_closure @spatial_moment_flow

  have aux25_spatial_moments_pure_delayed := @spatial_moments_pure_delayed_of_inputs
    @aux25_crude_spatial_three_term @aux25_spatial_pure_pair_bound @aux25_crude_spatial_moment_bound
    @stopped_scale_window

  have aux25_seed_moment_log_convexity := @seed_moment_log_convexity_of_inputs
    @aux25_spatial_one_end_pair_bound

  have aux25_conditional_second_plane_wave := @conditional_second_plane_wave_of_inputs @one_sub_phi_le
    @future_fourier_mark_transport @aux25_future_volume_transport @stopped_scale_window

  have aux25_conditional_second_transform_error := @conditional_second_transform_error_of_inputs
    @aux25_conditional_second_plane_wave @aux25_spatial_reroot @aux25_crude_spatial_moment_bound
    @stopped_scale_window

  have aux25_conditional_second_high_derivative := @conditional_second_high_derivative_of_inputs
    @aux25_spatial_seed_bound @aux25_spatial_reroot @aux25_crude_spatial_moment_bound @stopped_scale_window

  have aux25_conditional_second_interpolation := @conditional_second_interpolation_of_inputs
    @aux25_conditional_second_transform_error @aux25_conditional_second_high_derivative @stopped_scale_window
    @spatial_moment_flow

  have aux25_conditional_second_bad_event := @conditional_second_bad_event_of_inputs
    @aux25_conditional_second_interpolation @moment_generator @stopped_scale_window

  have aux25_conditional_second_concentration := @conditional_second_concentration_of_inputs
    @aux25_conditional_second_interpolation @aux25_conditional_second_bad_event

  have aux25_spatial_moments_bad_event_prob := @spatial_moments_bad_event_prob_of_inputs
    @aux25_conditional_second_concentration @spatial_moments_stopping_setup

  have aux25_spatial_moments_bad_event_mixed := @spatial_moments_bad_event_mixed_of_inputs
    @aux25_spatial_moments_bad_event_prob @aux25_spatial_seed_bound @aux25_spatial_reroot
    @aux25_crude_spatial_moment_bound @stopped_scale_window @spatial_moments_stopping_setup
    @aux25_crude_spatial_window_transport

  have aux25_spatial_moments_exit_closure := @spatial_moments_exit_closure_of_inputs
    @aux25_spatial_moments_pure_delayed @aux25_seed_moment_log_convexity @aux25_spatial_moments_bad_event_mixed
    @spatial_moment_flow @stopped_scale_window @spatial_moments_stopping_setup
    @aux25_crude_spatial_three_term

  have aux25_mark_profile_derivative_bounds := @mark_profile_derivative_bounds_of_inputs
    @aux25_spatial_moments_exit_closure @moment_generator @mark_profile_attachment_representation
    @contactOperator_self_adjoint

  have aux25_uniform_spatial_moments := @uniform_spatial_moments_of_inputs
    @aux25_spatial_moments_exit_closure @aux25_spatial_reroot @aux25_mark_profile_derivative_bounds

  have aux25_joining_pair_volume_moment := @joining_pair_volume_moment_of_inputs
    @attachment_row_marginal_and_loss_bounds @aux25_stopped_normalized_volume_moments
    @attachment_normalization

  have aux25_joining_pair_rate_moment := @joining_pair_rate_moment_of_inputs
    @pair_normalized_contact_moment @aux25_stopped_normalized_volume_moments

  have aux25_selecting_contact_pivotal_volume_tail := @selecting_contact_pivotal_volume_tail_of_inputs
    @aux25_stopped_normalized_volume_moments @stopped_scale_window @moment_generator
    @cluster_conditioning_indep @aux25_pivotal_volume_moment_bound

  have aux25_pivotal_pair_all_power_tail := @pivotal_pair_all_power_tail_of_inputs
    @aux25_joining_pair_volume_moment @aux25_joining_pair_rate_moment
    @aux25_selecting_contact_pivotal_volume_tail @stopped_scale_window

  have aux25_joining_pair_moments_and_power_tails := @joining_pair_moments_and_power_tails_of_inputs
    @aux25_joining_pair_volume_moment @aux25_joining_pair_rate_moment
    @aux25_selecting_contact_pivotal_volume_tail @aux25_pivotal_pair_all_power_tail

  have aux25_resolved_one_contact_polynomial_moments :=
    @resolved_one_contact_polynomial_moments_of_inputs @aux25_deleted_pivotal_scaled_shell_moments
    @moment_generator @aux25_uniform_spatial_moments @resolved_two_contact_mass_and_marginal
    @aux25_joining_pair_moments_and_power_tails @stopped_scale_window @cluster_conditioning_indep
    @aux25_stopped_normalized_volume_moments

  have aux25_one_contact_weighted_polynomial_threshold :=
    @Auxiliary531.one_contact_weighted_polynomial_threshold_of_inputs @aux25_resolved_one_contact_polynomial_moments

  have aux25_two_contact_polynomial_reduction_to_one :=
    @two_contact_polynomial_reduction_to_one_of_inputs @aux25_one_contact_weighted_polynomial_threshold
    @resolved_two_contact_mass_and_marginal

  have aux25_polynomial_tests_of_one_and_two_contacts :=
    @polynomial_tests_of_one_and_two_contacts_of_inputs @aux25_one_contact_weighted_polynomial_threshold
    @aux25_two_contact_polynomial_reduction_to_one

  obtain ⟨C,hC,L₀,hL₀⟩ := aux25_polynomial_tests_of_one_and_two_contacts 1 one_pos 0 0 (r+1) r
    δ M c₀ K K' hδ hc₀ hc₁
  refine ⟨C,hC,L₀,fun L hL T H b hb hs ht => ?_⟩
  have h := (hL₀ L hL T H b hb hs ht).1
  rw [sub_self, Real.rpow_zero, mul_one] at h
  exact h

private theorem mark_arith {z l d a u : ℝ} (hz : 0 < z) (hl : 0 < l)
    (hd : 0 ≤ d) (ha : 0 < a) (hu : 0 ≤ u) {α : ℝ} (s j : ℕ)
    (ht : l ^ (-α) * a < d) :
    (d / a)^j * (z * u) ≤ u * l ^ ((s : ℝ) * α) *
      ((1+z)^(s+j+1) * (1 + d / (a * Real.sqrt z))^(s+j)) := by
  let q := d / (a * Real.sqrt z)
  have hq : 0 ≤ q := by unfold q; positivity
  have hda := div_nonneg hd ha.le
  have ht' := (lt_div_iff₀ ha).mpr ht
  have hs := (Auxiliary541.ratios hl hz.le hda s (α := α)).2
  rw [ite_eq_left ht'] at hs
  have hq' : d / a ≤ (1+z)*(1+q) := by
    have h : d / a = Real.sqrt z * q := by unfold q; field_simp
    rw [h]
    gcongr
    · nlinarith [Real.sq_sqrt hz.le, sq_nonneg (Real.sqrt z - 1)]
    · linarith
  calc
    _ ≤ (d/a)^j * (z*u) * (l ^ ((s : ℝ)*α) * (d/a)^s) :=
      le_mul_of_one_le_right (by positivity) hs
    _ = u * l ^ ((s : ℝ)*α) * (z * (d/a)^(s+j)) := by rw [pow_add]; ring
    _ ≤ u * l ^ ((s : ℝ)*α) * ((1+z) * ((1+z)*(1+q))^(s+j)) := by gcongr; linarith
    _ = _ := by rw [mul_pow, pow_succ]; unfold q; ring

private theorem mark_point {R : ℝ} (hr : Auxiliary541.Row L β R) (hR : 0 < R)
    (hg : 0 < flowG L β) (hg' : flowG L β ≤ 1) (hz : 0 < zetaReal L β)
    (hl : 0 < flowLambda L β) (hc : 0 < clockScale L β)
    (s n : ℕ) (α : ℝ) (ω : Bond → Bool) (A F : Finset Site536)
    (hne : A.Nonempty) (hf : F.Nonempty) (hd : Disjoint A F)
    (b c : Site536) (x y : Fin 2 → Site536) :
    Auxiliary1302.totalTest L β n ω A F b c x y ≤ Auxiliary1302.cappedTest L β n α ω A F b c x y +
      ENNReal.ofReal ((2+R) * (flowG L β)⁻¹ * flowLambda L β ^ ((s : ℝ) * α)) *
        Auxiliary530.gfull L β 0 0 (s+(n-1)+1) (s+(n-1)) ω A F (y 0) (y 1) := by
  unfold Auxiliary1302.totalTest Auxiliary1302.cappedTest
  split
  · exact le_self_add
  next ht =>
    rw [zero_add]
    have hz' : 0 < normalizedVolume L β F := by
      simp only [normalizedVolume, Set.encard_coe_eq_coe_finsetCard, ENat.toENNReal_coe,
        ENNReal.toReal_natCast]
      exact div_pos (by exact_mod_cast Finset.card_pos.mpr hf) hz
    obtain ⟨h₁,h₂,h₃⟩ := hr A F 1 hne hd (.inl rfl)
    have h₀ : 0 ≤ attachRate L β 1 A := by unfold attachRate; positivity
    have h₄ := one_le_inv_iff₀.mpr ⟨hg,hg'⟩
    have hb : |attachRate L β 1 A - 1| + contactLoss L β 1 A F ≤
        (2+R) * (flowG L β)⁻¹ := by
      rw [div_eq_mul_inv] at h₃
      rcases le_total 0 (attachRate L β 1 A - 1) with hp | hp
      · rw [abs_of_nonneg hp]; linarith
      · rw [abs_of_nonpos hp]; linarith
    let d := pivotalDist ω (y 0) (y 1)
    have hw : Auxiliary1302.weight L β n ω y ≤ ENNReal.ofReal (((d : ℝ) / clockScale L β)^(n-1)) := by
      unfold Auxiliary1302.weight
      rw [mul_comm, ← div_eq_mul_inv, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_div_of_pos (by positivity),
        div_pow]
      exact ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right
        (by exact_mod_cast Nat.choose_le_pow d (n-1)) (by positivity))
    unfold Auxiliary1302.test Auxiliary530.gfull
    rw [finLift_coe, finLift_coe, finLift_coe, ← ENNReal.ofReal_add (abs_nonneg _) h₂]
    simp only [pow_zero, one_mul]
    refine (mul_le_mul' hw (mul_le_mul_right (ENNReal.ofReal_le_ofReal hb) _)).trans ?_
    rw [← ENNReal.ofReal_mul hz'.le, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
    exact ENNReal.ofReal_le_ofReal (mark_arith hz' hl (Nat.cast_nonneg d) hc (by positivity)
      s (n-1) (lt_of_not_ge ht))

private theorem mark_two {R : ℝ} (hr : Auxiliary541.Row L β R) (hR : 0 < R)
    (hg : 0 < flowG L β) (hg' : flowG L β ≤ 1) (hz : 0 < zetaReal L β)
    (hl : 0 < flowLambda L β) (hc : 0 < clockScale L β)
    (hb : (β : ℝ≥0∞) < criticalIntensity L) (s n : ℕ) (α : ℝ) :
    twoBracket L β (Auxiliary1302.totalTest L β n) ≤ twoBracket L β (Auxiliary1302.cappedTest L β n α) +
      ENNReal.ofReal ((2+R) * (flowG L β)⁻¹ * flowLambda L β ^ ((s : ℝ) * α)) *
        twoBracket L β (fun ω A F _ _ _ y =>
          Auxiliary530.gfull L β 0 0 (s+(n-1)+1) (s+(n-1)) ω A F (y 0) (y 1)) := by
  have hm (A F b c x y) : Measurable (fun ω => Auxiliary1302.cappedTest L β n α ω A F b c x y) :=
    (measurable_from_nat (f := fun d =>
      if (d : ℝ) ≤ flowLambda L β ^ (-α) * clockScale L β then
        (ENNReal.ofReal (clockScale L β ^ (n - 1)))⁻¹ * (d.choose (n - 1) : ℝ≥0∞) * Auxiliary1302.test L β A F
      else 0)).comp (Auxiliary107.pivotalDist_measurable (y 0) (y 1))
  rw [← two_scale _ _ _ ENNReal.ofReal_ne_top, ← two_add hb _ _ hm]
  refine ENNReal.div_le_div_right (lintegral_mono_ae ?_) _
  filter_upwards [Auxiliary538.ae_all_cluster_finite hb] with ω hω
  refine ENNReal.div_le_div_right (tsum_le_tsum fun F => ?_) _
  have hd := Auxiliary282.pair_disjoint ω F.val F.property.1 F.property.2
  obtain ⟨z,hzF⟩ := F.property.1
  have hfin : F.val.Finite := hzF ▸ hω z
  suffices ∀ A B : Set Site536, A.Finite → B.Finite → Disjoint A B →
      twoRow L A B (Auxiliary1302.totalTest L β n ω A B) ≤
        twoRow L A B (fun b c x y => Auxiliary1302.cappedTest L β n α ω A B b c x y +
          ENNReal.ofReal ((2+R) * (flowG L β)⁻¹ * flowLambda L β ^ ((s : ℝ) * α)) *
          Auxiliary530.gfull L β 0 0 (s+(n-1)+1) (s+(n-1)) ω A B (y 0) (y 1)) from
    this _ _ (hω 0) hfin hd
  intro A B hA hB hdis
  obtain ⟨A',rfl⟩ := hA.exists_finset_coe
  obtain ⟨B',rfl⟩ := hB.exists_finset_coe
  unfold twoRow
  refine tsum_le_tsum fun b => tsum_le_tsum fun c => tsum_le_tsum fun x => tsum_le_tsum fun y =>
    mul_le_mul_right (mark_point hr hR hg hg' hz hl hc s n α ω A' B' ⟨b,b.property⟩
      ⟨c,c.property⟩ (Finset.disjoint_coe.mp hdis) _ _ _ _) _

/-- The complementary cluster in the marked-root estimate has its own pivotal
tail. Its polynomial moment can be taken at any fixed order. -/
theorem marked_tail (s n : ℕ) (α δ M c₀ : ℝ) (K K' : ℕ → ℝ)
    (hδ : δ ≤ 1e-8) (hc₀ : 0 < c₀) (hc₁ : c₀ ≤ 1) :
    ∃ C > (0 : ℝ), ∃ L₀ : ℕ, ∀ L ≥ L₀, ∀ T, EntryHistory L δ M c₀ K K' T →
      ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L → entryS0 L ≤ flowTime L β →
        flowTime L β ≤ T →
        let Site := Fin 6 → ℤ
        let G := flowG L β
        let χ := chiReal L β
        let lam := flowLambda L β
        let two (f : (Bond → Bool) → Set Site → Set Site → Site → Site →
            (Fin 2 → Site) → (Fin 2 → Site) → ℝ≥0∞) :=
          rootBracket L β (fun ω A =>
            ∑' F : {F : Set Site // F ∈ clusters ω ∧ F ≠ A},
              ∑' (v : A) (w : F.val) (x : Fin 2 → A) (y : Fin 2 → F.val),
                (∏ j, ENNReal.ofReal (interaction L ((y j).val - (x j).val))) *
                  f ω A F v w (fun j => x j) (fun j => y j)) /
            ENNReal.ofReal (G ^ 2 * χ ^ 3)
        let Z (A : Set Site) := ENNReal.ofReal (normalizedVolume L β A)
        let loss (m : ℕ) (A F : Set Site) := finLift
          (fun A' => finLift (fun F' => ENNReal.ofReal (contactLoss L β m A' F')) F) A
        let test (A F : Set Site) :=
          Z F * (finLift (fun A' => ENNReal.ofReal |attachRate L β 1 A' - 1|) A + loss 1 A F)
        let weight (ω : Bond → Bool) (y : Fin 2 → Site) :=
          (ENNReal.ofReal (clockScale L β ^ (n - 1)))⁻¹ *
            ((pivotalDist ω (y 0) (y 1)).choose (n - 1) : ℝ≥0∞)
        two (fun ω A F _ _ _ y => weight ω y * test A F) ≤
          two (fun ω A F _ _ _ y =>
            if (pivotalDist ω (y 0) (y 1) : ℝ) ≤ lam ^ (-α) * clockScale L β
            then weight ω y * test A F else 0) +
          ENNReal.ofReal (C * G⁻¹ * lam ^ ((s : ℝ) * α)) := by
  obtain ⟨C,hC,L₁,h₁⟩ := moments (s+(n-1)) δ M c₀ K K' hδ hc₀ hc₁
  obtain ⟨R,hR,h⟩ := attachment_row_marginal_and_loss_bounds
  obtain ⟨L₂,h₂⟩ := h δ M c₀ K K' hδ hc₀ hc₁
  refine ⟨(2+R)*C, by positivity, max 1 (max L₁ L₂), ?_⟩
  intro L hL T H b hb hs ht
  obtain ⟨hl,hm⟩ := max_le_iff.mp hL
  obtain ⟨hg,hg',-⟩ := flowG_flowV_bounds hl hb
  have hb' : ENNReal.ofReal (b : ℝ) < criticalIntensity L := by simpa using hb
  have hz := zero_lt_one.trans_le (one_le_zetaReal hb')
  have hpos := (Auxiliary269.lambda_le_of_stopped hl H hb hs ht).1
  have hb0 : 0 < (b : ℝ) := by linarith
  have hc : 0 < clockScale L b :=
    div_pos (mul_pos hg (chiReal_pos hb')) (Auxiliary529.switchingFactor_pos L b hl hb0)
  have hrow := (h₂ L (max_le_iff.mp hm).2 T H b hb hs ht).2.2
  have hmom := h₁ L (max_le_iff.mp hm).1 T H b hb hs ht
  have hle := mark_two hrow hR hg hg' hz (flowLambda_pos hl hb0 hb') hc hb s n α
  refine hle.trans (add_le_add le_rfl ((mul_le_mul_right hmom _).trans_eq ?_))
  rw [← ENNReal.ofReal_mul' hC.le]
  congr 1
  ring

end Auxiliary2977.PathErrorMajorantsAfterTruncationChoice
end Z6
