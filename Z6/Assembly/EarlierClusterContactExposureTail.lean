module

public import Mathlib
public import Z6.Defs.Sec3
public import Z6.Defs.Frontier
public import Z6.Foundations.EntryParameters
public import Z6.Proofs.EarlierClusterContactExposureTail
public import Z6.Proofs.SeparatedTripleContactInitialValue
import Z6.Proofs.BetaDifferenceOnCommonBoundaryWindow
import Z6.Evolution.StoppedScaleWindow
import Z6.Evolution.StoppedReciprocalCoupling
import Z6.Evolution.StoppedScalarRatios
import Z6.Evolution.StoppedGrowthLowerBound
import Z6.Evolution.StoppedHistoryComparisons
import Z6.Evolution.StoppedHistoryAvailability
import Z6.Evolution.StoppedPositiveLossBounds
import Z6.Evolution.StoppedRangeSmallness
import Z6.Assembly.LambdaFlow
import Z6.Assembly.ExplorationScore
import Z6.Assembly.ChiBijection
import Z6.Assembly.GForcingIdentity
import Z6.Assembly.DeficitPositivity
import Z6.Assembly.MomentGenerator
import Z6.Assembly.ExteriorDeletionLossNonneg
import Z6.Assembly.SwitchingLemma

/-!
# Earlier cluster contact exposure tail

The exposure estimate uses the separated triple contact initial value and the intensity difference
bound on the common-boundary window. The latter follows from the stopped scale window.
-/

public section

open MeasureTheory UnitAddTorus Filter
open Classical
open scoped NNReal ENNReal Topology ComplexConjugate

namespace Z6

/-- The retained endpoints are summed before observing the earlier cluster at u. F is a shape test, so
it is invariant under translation. -/
theorem earlier_cluster_contact_exposure_tail (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (hδ : δ ≤ 1e-8) (hc₀ : 0 < c₀) (hc₀₁ : c₀ ≤ 1) :
    ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → ∀ T : ℝ,
      EntryHistory L δ M c₀ K K' T →
      ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L → entryS0 L ≤ flowTime L β →
        flowTime L β ≤ T →
        let d := flowLambda L β
        let κ : ℝ := 11/5000
        let x := chiReal L β
        let y := x * d ^ (2 * κ)
        ∀ βy : ℝ≥0, βy ≤ β → chiReal L βy = y →
          let joint (b : ℝ≥0) := (percolationMeasure L βy).prod (percolationMeasure L (b - βy))
          let late (p : (Bond → Bool) × (Bond → Bool)) := fun e => p.1 e || p.2 e
          ∀ b ∈ Set.Icc βy β,
            let z := chiReal L b
            let Gz := flowG L b
            let Δ := (b : ℝ) - βy
            let selected (F : Set (Fin 6 → ℤ) → Set (Fin 6 → ℤ) → ℝ≥0∞) :=
              (∫⁻ p, let A := cluster (late p) 0
                     ∑' B : {B : Set (Fin 6 → ℤ) // B ∈ clusters (late p) ∧ B ≠ A},
                       ((B : Set (Fin 6 → ℤ)).encard : ℝ≥0∞) *
                         ∑' u : A, ∑' v : (B : Set (Fin 6 → ℤ)),
                           ENNReal.ofReal (interaction L (v.1 - u.1)) * F (cluster p.1 u) B
                ∂joint b) / ENNReal.ofReal (Gz * z ^ 2)
            (∀ (F : Set (Fin 6 → ℤ) → ℝ≥0∞), (∀ (x : Fin 6 → ℤ) A, F ((· + x) '' A) = F A) →
              ∀ R : ℝ, 0 < R →
                selected (fun C B => if ENNReal.ofReal R < mergeRate L C B then F C else 0) ≤
                  ENNReal.ofReal ((1 + Δ*z) / (Gz*z) * Real.exp (-Δ*R)) *
                    ∫⁻ ω, ((cluster ω 0).encard : ℝ≥0∞) * F (cluster ω 0) ∂percolationMeasure L βy) ∧
            ∀ a : ℝ, 0 < a →
              selected (fun C B => if ENNReal.ofReal (a*Gz*z) < mergeRate L C B then 1 else 0) ≤
                ENNReal.ofReal (2 * Gz⁻¹ ^ 2 * Real.exp (-(a/2) * (z/y-1))) := by
  exact earlier_cluster_contact_exposure_tail_of_inputs separated_triple_contact_initial_value
    (beta_difference_on_common_boundary_window_of_inputs
      (let ratios := stopped_scalar_ratios_of_inputs @lambda_flow
       let availability := stopped_history_availability_of_inputs
         stopped_reciprocal_coupling stopped_growth_lower_bound @chi_bijection
       stopped_scale_window_of_inputs stopped_reciprocal_coupling ratios
         stopped_growth_lower_bound @exploration_score
         (stopped_history_comparisons_of_inputs stopped_reciprocal_coupling ratios)
         availability
         (stopped_positive_loss_bounds_of_inputs @g_forcing_identity @deficit_positivity
           @moment_generator @exterior_deletion_loss_nonneg)
         (stopped_range_smallness_of_inputs stopped_growth_lower_bound
           stopped_reciprocal_coupling availability @switching_lemma)))
    δ M c₀ K K' hδ hc₀ hc₀₁

end Z6
