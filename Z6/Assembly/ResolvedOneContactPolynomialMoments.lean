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
public import Z6.Proofs.ResolvedOneContactPolynomialMoments
public import Z6.Proofs.UniformPivotalTailBoundsAlt

/-! # Assembly of the resolved one-contact polynomial moments -/

public section

open MeasureTheory UnitAddTorus Filter Classical
open scoped NNReal ENNReal Topology ComplexConjugate

namespace Z6

/-- The shape marginal forgets the single contact and the sampled volume label. The two displayed
moment bounds use the same rooted pair-law normalization as cyc:pair-tails. -/
theorem resolved_one_contact_polynomial_moments (s j₁ j₂ j₃ j₄ : ℕ)
    (δ M c₀ : ℝ) (K K' : ℕ → ℝ)
    (hδ : δ ≤ 1e-8) (hc₀ : 0 < c₀) (hc₀₁ : c₀ ≤ 1) :
    ∃ C > (0 : ℝ), ∃ C' > (0 : ℝ), ∃ L₀ : ℕ, ∀ L ≥ L₀, ∀ T : ℝ,
      EntryHistory L δ M c₀ K K' T →
      ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L → entryS0 L ≤ flowTime L β →
        flowTime L β ≤ T →
        let Site := Fin 6 → ℤ
        let G := flowG L β
        let χ := chiReal L β
        let lam := flowLambda L β
        let pair (f : Set Site → Set Site → ℝ≥0∞) :=
          rootBracket L β (fun ω A =>
            ∑' F : {F : Set Site // F ∈ clusters ω ∧ F ≠ A},
              (A.encard : ℝ≥0∞) * (F.val.encard : ℝ≥0∞) * mergeRate L A F * f A F) /
            ENNReal.ofReal (G * χ ^ 2)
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
        one (fun _ _ _ _ _ => 1) = 1 ∧
        (∀ f : Set Site → Set Site → ℝ≥0∞, one (fun _ A F _ _ => f A F) = pair f) ∧
        one (fun ω A F c y => g ω A F c y ^ s) ≤
          ENNReal.ofReal (C * (1 + flowTime L β) * G⁻¹ * flowB L β ^ (s * j₄)) ∧
        ENNReal.ofReal (C * (1 + flowTime L β) * G⁻¹ * flowB L β ^ (s * j₄)) ≤
          ENNReal.ofReal (C' * lam ^ (-(2 : ℝ))) ∧
        one (fun _ A F _ _ => Y A F) ≤ ENNReal.ofReal (6 * lam) ∧
        one (fun _ A F _ _ => Y A F ^ 2) ≤ ENNReal.ofReal C := by
  exact Z6.resolved_one_contact_polynomial_moments_of_inputs
    (Z6.deleted_pivotal_scaled_shell_moments_of_inputs
      Z6.uniform_pivotal_tail_bounds
      Z6.stopped_normalized_volume_moments
      Z6.stopped_scale_window
      (fun L hL _ hβ => Z6.flowG_flowV_bounds hL hβ))
    (fun L hL β hβ => Z6.moment_generator hL hβ)
    Z6.uniform_spatial_moments
    Z6.resolved_two_contact_mass_and_marginal
    Z6.joining_pair_moments_and_power_tails
    Z6.stopped_scale_window
    (fun L β A x _ hE => Z6.cluster_conditioning_indep L β A x hE)
    Z6.stopped_normalized_volume_moments
    s j₁ j₂ j₃ j₄ δ M c₀ K K' hδ hc₀ hc₀₁

end Z6
