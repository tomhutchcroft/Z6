module

public import Mathlib
public import Z6.Defs.Sec9
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.Assembly.StoppedNormalizedVolumeMoments
public import Z6.Foundations.ClusterConditioning
public import Z6.Proofs.ClockExteriorVolumeIncreasingCapSplit
public import Z6.Proofs.ClockExteriorVolumeTailByBiasedMoment

/-! # Volume tail of the exterior clock measure by the biased moment -/

public section

open MeasureTheory
open scoped NNReal ENNReal BigOperators Pointwise
open Z6.TreeWitnesses (Site)

namespace Z6

/-- The unnormalized tail measure keeps the original seed clock. -/
theorem clock_exterior_volume_tail_by_biased_moment
    (J : ℕ) (δ M_B c₀ : ℝ) (K K' : ℕ → ℝ) (hc₀ : 0 < c₀) (hc₀₁ : c₀ ≤ 1) :
    ∃ L₀ : ℕ, ∀ L ≥ L₀, ∀ T : ℝ,
      EntryHistory L δ (max 2 M_B) c₀ K K' T →
      ClockStoppedBounds L δ M_B (entryS0 L) T →
      ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
        entryS0 L ≤ flowTime L β → flowTime L β ≤ T →
        ∀ (Λ : ℝ) (φ : ℕ → ℝ≥0∞), 1 ≤ Λ → (∀ N, φ N ≤ 1) →
        let capSize := ENNReal.ofReal (Λ * zetaReal L β)
        let htail (a : ℝ≥0∞) := a * (a - capSize)
        let volume (U : Finset Site) (ω : Bond → Bool) (x : Site) :=
          ((clusterOff U ω x).encard : ℝ≥0∞)
        let deficit (h : ℝ≥0∞ → ℝ≥0∞) (U : Finset Site) (x y : Site) :=
          (offMoment L β U 1 x).toReal *
            (∫⁻ ω, h (volume U ω y) ∂percolationMeasure L β).toReal -
            (∫⁻ ω in {ω | clusterOff U ω x ≠ clusterOff U ω y},
              volume U ω x * h (volume U ω y) ∂percolationMeasure L β).toReal
        let μ (h : ℝ≥0∞ → ℝ≥0∞) := F18.seedClockSum L β fun U _ b c N =>
          ENNReal.ofReal (F18.contactSum L U b c (deficit h U)) • Measure.dirac N
        let moment := volumeBiased L β (fun A => ENNReal.ofReal (normalizedVolume L β A ^ (J + 1)))
        0 < zetaReal L β ∧ 0 < cycleUnitU L β 2 ∧ 0 < flowG L β ∧ 0 < flowLambda L β ∧
        moment < ⊤ ∧
        (∫⁻ N, φ N ∂μ htail) / ENNReal.ofReal (cycleUnitU L β 2 * zetaReal L β) ≤
          moment / ENNReal.ofReal (Λ ^ J * flowG L β ^ 2 * flowLambda L β) := by
  exact Z6.clock_exterior_volume_tail_by_biased_moment_of_inputs
    (Z6.clock_exterior_volume_increasing_cap_split_of_inputs
      Z6.stopped_normalized_volume_moments
      Z6.cluster_conditioning_indep) J δ M_B c₀ K K' hc₀ hc₀₁

end Z6
