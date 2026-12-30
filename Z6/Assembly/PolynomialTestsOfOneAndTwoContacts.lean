module

public import Mathlib
public import Z6.Defs.Sec7
public import Z6.Defs.Sec9
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.Assembly.FlowGFlowVBounds
public import Z6.Assembly.JoiningPairMomentsAndPowerTails
public import Z6.Assembly.MomentGenerator
public import Z6.Assembly.ResolvedTwoContactMassAndMarginal
public import Z6.Assembly.StoppedNormalizedVolumeMoments
public import Z6.Assembly.StoppedScaleWindow
public import Z6.Assembly.UniformSpatialMoments
public import Z6.Foundations.ClusterConditioning
public import Z6.Proofs.DeletedPivotalScaledShellMoments
public import Z6.Proofs.OneContactWeightedPolynomialThreshold
public import Z6.Proofs.PolynomialTestsOfOneAndTwoContacts
public import Z6.Proofs.ResolvedOneContactPolynomialMoments
public import Z6.Proofs.TwoContactPolynomialReductionToOne
public import Z6.Proofs.UniformPivotalTailBoundsAlt

/-! Assembly of the polynomial tests of one and two contacts. -/

public section

open MeasureTheory UnitAddTorus Filter Set Classical
open scoped NNReal ENNReal Topology

namespace Z6

/-- The two-contact measure keeps two ordered bonds with replacement and one volume label on each
shape. The one-contact law integrates out the first volume label and retains the second for the
pivotal test. -/
theorem polynomial_tests_of_one_and_two_contacts
    (ε : ℝ) (hε : 0 < ε) (j₁ j₂ j₃ j₄ : ℕ)
    (δ M c₀ : ℝ) (K K' : ℕ → ℝ)
    (hδ : δ ≤ 1e-8) (hc₀ : 0 < c₀) (hc₀₁ : c₀ ≤ 1) :
    ∃ C > (0 : ℝ), ∃ L₀ : ℕ, ∀ L ≥ L₀, ∀ T : ℝ,
      EntryHistory L δ M c₀ K K' T →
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
        let one (f : (Bond → Bool) → Set Site → Set Site → Site → Site → ℝ≥0∞) :=
          rootBracket L β (fun ω A =>
            ∑' F : {F : Set Site // F ∈ clusters ω ∧ F ≠ A},
              (A.encard : ℝ≥0∞) * ∑' b : A, ∑' c : F.val,
                ENNReal.ofReal (interaction L ((c : Site) - b)) *
                  ∑' y : F.val, f ω A F c y) / ENNReal.ofReal (G * χ ^ 2)
        let Y (A F : Set Site) := mergeRate L A F / ENNReal.ofReal (G * χ)
        let g (ω : Bond → Bool) (A F : Set Site) (c y : Site) :=
          let q := (pivotalDist ω c y : ℝ) /
            (clockScale L β * Real.sqrt (normalizedVolume L β F))
          ENNReal.ofReal ((1 + normalizedVolume L β A) ^ j₁ *
            (1 + finLift (shapeSpread L β) A) ^ j₂ *
            (1 + normalizedVolume L β F) ^ j₃ * (1 + q) ^ j₄)
        two (fun ω A F _ _ _ y => g ω A F (y 0) (y 1)) ≤ ENNReal.ofReal (C * lam ^ (1 - ε)) ∧
        one (fun ω A F c y => Y A F * g ω A F c y) ≤ ENNReal.ofReal (C * lam ^ (1 - ε)) := by
  exact Z6.polynomial_tests_of_one_and_two_contacts_of_inputs
    (Z6.Auxiliary531.one_contact_weighted_polynomial_threshold_of_inputs
      (Z6.resolved_one_contact_polynomial_moments_of_inputs
        (Z6.deleted_pivotal_scaled_shell_moments_of_inputs
          @Z6.uniform_pivotal_tail_bounds @Z6.stopped_normalized_volume_moments
          @Z6.stopped_scale_window @Z6.flowG_flowV_bounds)
        @Z6.moment_generator @Z6.uniform_spatial_moments
        @Z6.resolved_two_contact_mass_and_marginal @Z6.joining_pair_moments_and_power_tails
        @Z6.stopped_scale_window @Z6.cluster_conditioning_indep
        @Z6.stopped_normalized_volume_moments))
    (Z6.two_contact_polynomial_reduction_to_one_of_inputs
      (Z6.Auxiliary531.one_contact_weighted_polynomial_threshold_of_inputs
        (Z6.resolved_one_contact_polynomial_moments_of_inputs
          (Z6.deleted_pivotal_scaled_shell_moments_of_inputs
            @Z6.uniform_pivotal_tail_bounds @Z6.stopped_normalized_volume_moments
            @Z6.stopped_scale_window @Z6.flowG_flowV_bounds)
          @Z6.moment_generator @Z6.uniform_spatial_moments
          @Z6.resolved_two_contact_mass_and_marginal @Z6.joining_pair_moments_and_power_tails
          @Z6.stopped_scale_window @Z6.cluster_conditioning_indep
          @Z6.stopped_normalized_volume_moments))
      @Z6.resolved_two_contact_mass_and_marginal)
    ε hε j₁ j₂ j₃ j₄ δ M c₀ K K' hδ hc₀ hc₀₁

end Z6
