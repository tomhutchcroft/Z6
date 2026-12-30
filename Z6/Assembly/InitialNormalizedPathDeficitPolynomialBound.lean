module

public import Mathlib
public import Z6.Defs.Sec7
public import Z6.Defs.Sec9
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.Assembly.JoiningPairMomentsAndPowerTails
public import Z6.Assembly.PathSwitchingCollapseIdentity
public import Z6.Assembly.PhasedPathGeneratorPositiveTermExpansion
public import Z6.Assembly.ResolvedOneContactPolynomialMoments
public import Z6.Assembly.StoppedNormalizedVolumeMoments
public import Z6.Assembly.UniformSpatialMoments
public import Z6.Foundations.ClusterConditioning
public import Z6.Proofs.InitialNormalizedPathDeficitPolynomialBound
public import Z6.Proofs.PathAndAttachmentSpatialMomentBounds
public import Z6.Proofs.SpatialWeightAndResolvedContactPairMoments
public import Z6.Proofs.UniformPivotalTailBoundsAlt

/-! # Assembly of the initial normalized path deficit polynomial bound -/

public section

open Classical Filter MeasureTheory UnitAddTorus
open scoped NNReal ENNReal Topology

namespace Z6

/-- The initial intensity is the subcritical intensity at this susceptibility time. -/
theorem initial_normalized_path_deficit_polynomial_bound
    (N : ℕ) (Cboundary ν ce Ce : ℝ) (hν : 0 < ν) (hce : 0 < ce) (hCe : 0 < Ce)
    (δ c₀ : ℝ) (K K' : ℕ → ℝ) (hδ : δ ≤ 1e-8) (hc₀ : 0 < c₀) (hc₀₁ : c₀ ≤ 1) :
    ∀ M : ℝ, ∃ A > (0 : ℝ), ∃ C > (0 : ℝ), ∃ L₀ : ℕ,
      ∀ L ≥ L₀, ∀ T, EntryHistory L δ M c₀ K K' T →
      ∀ βs : ℝ≥0, (βs : ℝ≥0∞) < criticalIntensity L → flowTime L βs = entryS0 L / 2 →
        F20b.EarlyLossSystem Cboundary (N + 2) ν ce 1 Ce L βs →
        ∀ (n : ℕ) [NeZero n], n ≤ N + 2 → ∀ i : Fin n,
          |normalizedPathDeficit L βs n| + |normalizedSecondMomentPathDeficit L βs n| +
            |spatialPathDeficitCoeff L βs n| + |normalizedMarkedPathDeficit L βs n i| ≤
            C * flowLambda L βs ^ (-A) := by
  exact Z6.initial_normalized_path_deficit_polynomial_bound_of_inputs
    (Z6.path_and_attachment_spatial_moment_bounds_of_inputs
      (Z6.spatial_weight_and_resolved_contact_pair_moments_of_inputs
        Z6.uniform_spatial_moments
        Z6.joining_pair_moments_and_power_tails
        Z6.resolved_one_contact_polynomial_moments)
      Z6.path_switching_collapse_identity
      Z6.uniform_pivotal_tail_bounds
      Z6.phased_path_generator_positive_term_expansion
      Z6.cluster_conditioning_indep
      Z6.stopped_normalized_volume_moments)
    Z6.path_switching_collapse_identity
    Z6.stopped_normalized_volume_moments
    N Cboundary ν ce Ce hν hce hCe δ c₀ K K' hδ hc₀ hc₀₁

end Z6
