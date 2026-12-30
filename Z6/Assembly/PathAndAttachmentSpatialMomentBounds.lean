module

public import Mathlib
public import Z6.Defs.Sec7
public import Z6.Defs.Sec9
public import Z6.Defs.Sec10
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.Assembly.JoiningPairMomentsAndPowerTails
public import Z6.Assembly.PathSwitchingCollapseIdentity
public import Z6.Assembly.PhasedPathGeneratorPositiveTermExpansion
public import Z6.Assembly.ResolvedOneContactPolynomialMoments
public import Z6.Assembly.StoppedNormalizedVolumeMoments
public import Z6.Assembly.UniformSpatialMoments
public import Z6.Foundations.ClusterConditioning
public import Z6.Proofs.PathAndAttachmentSpatialMomentBounds
public import Z6.Proofs.SpatialWeightAndResolvedContactPairMoments
public import Z6.Proofs.UniformPivotalTailBoundsAlt

/-!
# Plain assembly of the path and attachment spatial moment bounds

loss:spatial-path-errors#path-and-attachment-bounds
-/

public section

namespace Z6

open MeasureTheory
open scoped NNReal ENNReal

set_option linter.unusedVariables false in
/-- The spatial test is nonnegative and the root attachments use the deleted path union as their
conditioning set. At rank one this is the seed in the clock generator. -/
theorem path_and_attachment_spatial_moment_bounds
    (n : ℕ) [NeZero n] (j : ℕ) (hj : 1 ≤ j)
    (δ c₀ : ℝ) (K K' : ℕ → ℝ) (hδ : δ ≤ 1e-8) (hc₀ : 0 < c₀) (hc₀₁ : c₀ ≤ 1) :
    ∀ M : ℝ, ∃ C > (0 : ℝ), ∃ L₀ : ℕ,
      ∀ L ≥ L₀, ∀ T, EntryHistory L δ M c₀ K K' T →
      ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
        entryS0 L ≤ flowTime L β → flowTime L β ≤ T →
        let Site := Fin 6 → ℤ
        let Shape := Finset Site
        let Tuple := Fin n → Shape
        let Test := Site → ℂ
        let LabelWeight := (Bond → Bool) → Tuple → Site → Site → ℝ≥0
        let one : LabelWeight := fun _ _ _ _ => 1
        let G := flowG L β
        let χ := chiReal L β
        let ξ := corrLength L β
        let U := fun A : Tuple => pathUnion A
        let path := fun (w : LabelWeight)
            (f : (A : Tuple) → {u : Site // u ∉ U A} → {v : Site // v ∉ U A} → ℂ) =>
          rootBracketComplex L β fun η => finLift fun F =>
            ∑' A : {A : Tuple // (fun i => (A i : Set Site)) ∈ cycleTuples n η F},
              ((pathWeight L A.val).toReal : ℂ) *
              ∑ b ∈ A.val 0, ∑ c ∈ A.val (Fin.rev 0),
                (w η A.val b c : ℂ) *
                ∑' u : {u : Site // u ∉ U A.val}, ∑' v : {v : Site // v ∉ U A.val},
                  (interaction L (u.val - b) : ℂ) * (interaction L (v.val - c) : ℂ) * f A.val u v
        let D := fun (f : Test) (U : Shape) (u v : Site) =>
          ∑' z, ∑' y, f (y - z) * (vertexDeficit L β U u z v y : ℂ)
        let H := fun (w : LabelWeight) (f : Test) => path w fun A u v => D f (U A) u v
        let X := fun (w : LabelWeight) (f : Test) =>
          path w fun A u v => ∫ η, labelledRootAttachment L β (U A) η u v f ∂percolationMeasure L β
        let Y := fun (w : LabelWeight) (f : Test) =>
          path w fun A u v => ∫ η, labelledRootAttachment L β (U A) η v u
            (fun z => f (-z)) ∂percolationMeasure L β
        let weight := fun z : Site => (((1 + ‖latticeEuclid z‖ / ξ) ^ (2 * j) : ℝ) : ℂ)
        let B := flowB L β

        (H one weight).re ≤ C * χ ^ (n + 2) * G ^ (n - 1) * B ^ (n - 1) ∧
        (X one weight + Y one weight).re ≤ C * χ ^ (n + 3) * G ^ (n - 1) * B ^ (n - 1) ∧
        (n = 1 →
          (labelledAttachmentX L β weight (fun _ => 1) +
            labelledAttachmentY L β weight (fun _ => 1)).re ≤ C * χ ^ 4) ∧
        let integrand := fun η : Bond → Bool => ∑' c : cluster η (0 : Site),
          ((pivotalDist η (0 : Site) c : ℝ) / clockScale L β) ^ (n - 1) * (weight c).re
        Integrable integrand (percolationMeasure L β) ∧
        (G * χ) ^ (n - 1) * (∫ η, integrand η ∂percolationMeasure L β) ≤
          C * χ * (G * χ) ^ (n - 1) * B ^ (n - 1) := by
  exact Z6.path_and_attachment_spatial_moment_bounds_of_inputs
    (Z6.spatial_weight_and_resolved_contact_pair_moments_of_inputs
      Z6.uniform_spatial_moments
      Z6.joining_pair_moments_and_power_tails
      Z6.resolved_one_contact_polynomial_moments)
    Z6.path_switching_collapse_identity
    Z6.uniform_pivotal_tail_bounds
    Z6.phased_path_generator_positive_term_expansion
    Z6.cluster_conditioning_indep
    Z6.stopped_normalized_volume_moments n j hj δ c₀ K K' hδ hc₀ hc₀₁

end Z6
