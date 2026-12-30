module

public import Mathlib
public import Z6.Defs.Sec7
public import Z6.Defs.Sec9
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.Assembly.JoiningPairMomentsAndPowerTails
public import Z6.Assembly.NormalizedRemovalPivotalMoments
public import Z6.Assembly.PathSwitchingCollapseIdentity
public import Z6.Assembly.PhasedPathGeneratorPositiveTermExpansion
public import Z6.Assembly.ResolvedOneContactPolynomialMoments
public import Z6.Assembly.StoppedNormalizedVolumeMoments
public import Z6.Assembly.UniformSpatialMoments
public import Z6.Foundations.ClusterConditioning
public import Z6.Proofs.ExteriorDeficitsNonnegAndDomainOrderAlt
public import Z6.Proofs.FiniteRankPathDeficitCrudeAndWeightedBounds
public import Z6.Proofs.PathAndAttachmentSpatialMomentBounds
public import Z6.Proofs.SpatialWeightAndResolvedContactPairMoments
public import Z6.Proofs.UniformPivotalTailBoundsAlt

/-! # Finite-rank path deficit crude and weighted bounds -/

public section
open MeasureTheory Filter Set Classical
open scoped NNReal ENNReal Topology

namespace Z6

set_option linter.unusedVariables false in
/-- The second exterior mark is raised from order two to order p+2, and the marked path factor is
|A_i| Z_i^p. The spatial test is w_j. -/
theorem finite_rank_path_deficit_crude_and_weighted_bounds
    (N : ℕ) (ν : ℝ) (hν : 0 < ν) (p j : ℕ) (hj : 1 ≤ j)
    (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (hδ : δ ≤ 1e-8) (hc₀ : 0 < c₀) (hc₀₁ : c₀ ≤ 1) :
    ∃ C > (0 : ℝ), ∃ L₀ : ℕ, ∀ L ≥ L₀, ∀ T, EntryHistory L δ M c₀ K K' T →
      ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
        entryS0 L ≤ flowTime L β → flowTime L β ≤ T →
        ∀ (n : ℕ) [NeZero n], n ≤ N + 2 →
          let lam := flowLambda L β
          let G := flowG L β
          let ζ := zetaReal L β
          let U := cycleUnitU L β (n + 1)
          let W := fun z : Fin 6 → ℤ => (1 + ‖latticeEuclid z‖ / corrLength L β) ^ (2 * j)
          let positive := fun f : (Fin n → Finset (Fin 6 → ℤ)) → ℝ≥0∞ =>
            rootBracket L β fun ω => finLift fun S =>
              ∑' A : {A : Fin n → Finset (Fin 6 → ℤ) //
                  (fun i => (A i : Set (Fin 6 → ℤ))) ∈ cycleTuples n ω S},
                pathWeight L A.val * f A.val
          let Hsp := positive fun A =>
            ∑' x, ∑' y, ∑' z, ∑' w, ENNReal.ofReal
              (attachWeight L (A 0) x * attachWeight L (A (Fin.rev 0)) y *
                W (w - z) * vertexDeficit L β (pathUnion A) x z y w)
          let Kp := positive fun A =>
            ENNReal.ofReal (pathEndDeficit L β (A 0) (A (Fin.rev 0)) (pathUnion A)
              1 (⟨p + 2, by omega⟩ : ℕ+) / ζ ^ p)
          let θ := 2 / 7 + 8 * δ
          Hsp / ENNReal.ofReal U ≤
            ENNReal.ofReal (C * lam⁻¹ * G ^ (-(2 : ℤ)) * flowB L β ^ (n - 1)) ∧
          Kp / ENNReal.ofReal (U * ζ) ≤ ENNReal.ofReal (C * lam ^ (-1 - 2 * θ)) ∧
          ∀ i : Fin n,
            let Ap := positive fun A =>
              ENNReal.ofReal ((A i).card * normalizedVolume L β (A i) ^ p *
                pathEndDeficit L β (A 0) (A (Fin.rev 0)) (pathUnion A) 1 1)
            Ap / ENNReal.ofReal (U * ζ) ≤ ENNReal.ofReal (C * lam ^ (-1 - 2 * θ)) ∧
            max (max |normalizedPathDeficit L β n| |normalizedSecondMomentPathDeficit L β n|)
              (max |spatialPathDeficitCoeff L β n| |normalizedMarkedPathDeficit L β n i|) ≤
              C * lam ^ (-ν) := by
  exact Z6.finite_rank_path_deficit_crude_and_weighted_bounds_of_inputs
    Z6.normalized_removal_pivotal_moments
    Z6.path_switching_collapse_identity
    Z6.stopped_normalized_volume_moments
    Z6.uniform_spatial_moments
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
    Z6.exterior_deficits_nonneg_and_domain_order
    Z6.uniform_pivotal_tail_bounds N ν hν p j hj δ M c₀ K K' hδ hc₀ hc₀₁

end Z6
