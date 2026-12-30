module

public import Mathlib
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.Defs.Sec8
public import Z6.Proofs.EntryCoarseEarlyForcing
public import Z6.Proofs.EntryCoarseVolumeVarianceTerms
public import Z6.Assembly.EntryCoarseSpatialCurvature
public import Z6.Assembly.ExactForcingIdentities
public import Z6.Assembly.EntryPositiveTreeContractions

open Filter MeasureTheory UnitAddTorus
open scoped DiscreteConvolution NNReal ENNReal Topology

/-! # Coarse early forcing -/

public section

namespace Z6

/-- The square and weighted-loop premises are the instantaneous consequences used in the positive loss
bound. F_V and F_S use the exact intensity-derivative forms of base:forcings. The fourth moments
refer to μ and the joining-pair law σ. -/
theorem entry_coarse_early_forcing (c₀ C₀ : ℝ) (hc₀ : 0 < c₀) (hC₀ : 0 < C₀) :
    ∃ C : ℝ, 0 < C ∧ ∀ L : ℕ, 1 ≤ L → ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
      let J := fun z => ENNReal.ofReal (interaction L z)
      let τ := twoPoint L β
      let τ2 := τ ⋆ᵣ₊ τ
      let τ3 := τ ⋆ᵣ₊ τ2
      let K2 := J ⋆ᵣ₊ τ2
      let K4 := J ⋆ᵣ₊ (τ2 ⋆ᵣ₊ τ2)
      let χ := chiReal L β
      let G := flowG L β
      let ξ2 := xiSqReal L β
      c₀ ≤ G → c₀ ≤ flowV L β →
      c₀ * entryQJ L * χ ≤ ξ2 → ξ2 ≤ C₀ * entryQJ L * χ →
      (⨆ z, K4 z) ≤ ENNReal.ofReal (C₀ * entryJ L * χ) →
      (∑' z, ENNReal.ofReal (‖latticeEuclid z‖ ^ 2) * K2 z ^ 2) ≤
        ENNReal.ofReal (C₀ * entryJ L * entryQJ L * χ ^ 2) →
      (∑' z, ENNReal.ofReal (‖latticeEuclid z‖ ^ 2) * τ z * ((J ⋆ᵣ₊ J) ⋆ᵣ₊ τ3) z) ≤
        ENNReal.ofReal (C₀ * entryJ L * entryQJ L * χ ^ 2) →
      1 / 2 ≤ G →
      Summable (fun z => ‖latticeEuclid z‖ ^ 4 * normalizedTwoPoint L β z) →
      twoPointMoment L β 4 ≤ C₀ * corrLength L β ^ 4 →
      Summable (fun z => ‖latticeEuclid z‖ ^ 4 * sigmaLaw L β z) →
      sigmaMoment L β 4 ≤ C₀ * corrLength L β ^ 4 →
      eta1 L β + (⨆ θ, markVariance L β θ) ≤ ENNReal.ofReal (C₀ * entryJ L ^ 2) →
      eta2 L β ≤ ENNReal.ofReal (C₀ * entryJ L ^ 2 * (Real.log (1 / entryJ L)) ^ 2) →
      let m₂ : ℝ → ℝ := fun b => (volumeSecondMoment L b.toNNReal).toReal
      let s₂ : ℝ → ℝ := fun b => (spatialSecondMoment L b.toNNReal).toReal
      let FV := derivWithin (derivWithin m₂ (Set.Ici 0)) (Set.Ici 0) β /
        (G ^ 2 * χ ^ 2 * m₂ β) - 12 - 6 * vRate L β - 2 / 3 * vRate L β ^ 2
      let FS := derivWithin (derivWithin s₂ (Set.Ici 0)) (Set.Ici 0) β /
        (G ^ 2 * χ ^ 2 * s₂ β) - 6 - 4 * uRate L β
      0 < ξ2 ∧ volumeSecondMoment L β < ⊤ ∧ spatialSecondMoment L β < ⊤ ∧
      0 < m₂ β ∧ 0 < s₂ β ∧
      DifferentiableWithinAt ℝ (flowTime L) (Set.Ici 0) β ∧
      DifferentiableWithinAt ℝ (fun b => Real.log (flowG L b)) (Set.Ici 0) β ∧
      DifferentiableWithinAt ℝ (fun b => Real.log (flowV L b)) (Set.Ici 0) β ∧
      DifferentiableWithinAt ℝ (fun b => Real.log (flowS L b)) (Set.Ici 0) β ∧
      (∀ᶠ b in 𝓝[Set.Ici 0] (β : ℝ), DifferentiableWithinAt ℝ m₂ (Set.Ici 0) b) ∧
      (∀ᶠ b in 𝓝[Set.Ici 0] (β : ℝ), DifferentiableWithinAt ℝ s₂ (Set.Ici 0) b) ∧
      DifferentiableWithinAt ℝ (derivWithin m₂ (Set.Ici 0)) (Set.Ici 0) β ∧
      DifferentiableWithinAt ℝ (derivWithin s₂ (Set.Ici 0)) (Set.Ici 0) β ∧
      |gRate L β| + |FV| + |FS| ≤ C * entryJ L := by
  exact entry_coarse_early_forcing_of_inputs
    entry_coarse_volume_variance_terms
    entry_coarse_spatial_curvature
    (fun L hL β hβ0 hβ =>
      exact_forcing_identities (L := L) (β := β) hL hβ0 hβ)
    entry_positive_tree_contractions
    c₀ C₀ hc₀ hC₀

end Z6
