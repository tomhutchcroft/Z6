module

public import Mathlib
public import Z6.Defs.Sec9
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.Proofs.ClockBiasedClusterShapeFourthMoment
public import Z6.Assembly.UniformSpatialMoments
public import Z6.Assembly.StoppedNormalizedVolumeMoments

/-! # Assembly of the clock-biased cluster shape fourth moment -/

public section

open MeasureTheory UnitAddTorus Filter
open Z6.TreeWitnesses (Site)
open scoped NNReal ENNReal BigOperators Pointwise Topology ComplexConjugate

namespace Z6

/-- The squared shape moment uses the pair average of squared normalized displacement on each nonempty
finite cluster. -/
theorem clock_biased_cluster_shape_fourth_moment
    (δ M_B c₀ : ℝ) (K K' : ℕ → ℝ) (hc₀ : 0 < c₀) (hc₀₁ : c₀ ≤ 1) :
    ∃ C > (0 : ℝ), ∃ L₀ : ℕ, ∀ L ≥ L₀, ∀ T : ℝ,
      EntryHistory L δ (max 2 M_B) c₀ K K' T →
      ClockStoppedBounds L δ M_B (entryS0 L) T →
      ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
        entryS0 L ≤ flowTime L β → flowTime L β ≤ T →
          let ξ := corrLength L β
          let shape := finLift fun A : Finset Site =>
            (((A.card : ℝ) ^ 2 * ξ ^ 2)⁻¹ * ∑ u ∈ A, ∑ v ∈ A, ‖latticeEuclid (u - v)‖ ^ 2)
          let fourth := volumeBiased L β (fun A => ENNReal.ofReal (normalizedVolume L β A ^ 4))
          let square := volumeBiased L β (fun A => ENNReal.ofReal (shape A ^ 2))
          let mixed := volumeBiased L β (fun A =>
            ENNReal.ofReal (normalizedVolume L β A ^ 2 * shape A))
          0 < ξ ∧ 0 < chiReal L β ∧ fourth < ⊤ ∧ mixed < ⊤ ∧ square < ⊤ ∧
          Summable (fun x : Site => ‖latticeEuclid x‖ ^ 4 * (twoPoint L β x).toReal) ∧
          square.toReal ≤ twoPointMoment L β 4 / ξ ^ 4 ∧
          twoPointMoment L β 4 / ξ ^ 4 ≤ C ∧
          mixed.toReal ≤ Real.sqrt (fourth.toReal * square.toReal) ∧
          Real.sqrt (fourth.toReal * square.toReal) ≤ C := by
  exact clock_biased_cluster_shape_fourth_moment_of_inputs
    uniform_spatial_moments stopped_normalized_volume_moments δ M_B c₀ K K' hc₀ hc₀₁

end Z6
