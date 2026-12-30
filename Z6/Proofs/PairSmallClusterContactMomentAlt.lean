module

public import Mathlib
public import Z6.Defs.Sec3
public import Z6.Defs.Entry
public import Z6.Defs.Frontier
public import Z6.Foundations.EntryParameters
public import Z6.Combinatorics.PivotalMonotone
public import Z6.External.Russo
import Z6.Proofs.PairSmallClusterContactMoment
import Z6.Proofs.ClusterShapeScoreDifference
import Z6.Assembly.ShapeScoreTruncated
import Z6.Assembly.ShapeScoreWeighted
import Z6.Assembly.MomentGenerator
import Z6.Assembly.StoppedScaleWindow

/-! # Small-cluster contact moments -/

public section

open MeasureTheory Filter Set
open Classical
open scoped NNReal ENNReal Topology

namespace Z6

theorem pair_small_cluster_contact_moment (j : ℕ) (hj : 1 ≤ j)
    (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (hδ : δ ≤ 1e-8) (hc₀ : 0 < c₀) (hc₀₁ : c₀ ≤ 1) :
    ∃ C₁ : ℝ, ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → ∀ T : ℝ,
      EntryHistory L δ M c₀ K K' T →
      ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L → entryS0 L ≤ flowTime L β →
        flowTime L β ≤ T →
        let G := flowG L β
        let χ := chiReal L β
        let pair (F : Set (Fin 6 → ℤ) → Set (Fin 6 → ℤ) → ℝ≥0∞) : ℝ≥0∞ :=
          rootBracket L β (fun ω A =>
            ∑' C : {C : Set (Fin 6 → ℤ) // C ∈ clusters ω ∧ C ≠ A},
              (A.encard : ℝ≥0∞) * ((C : Set (Fin 6 → ℤ)).encard : ℝ≥0∞) *
                mergeRate L A C * F A C) / ENNReal.ofReal (G * χ ^ 2)
        ∀ R : ℝ, 0 ≤ R →
          pair (fun A C => if (min A.encard C.encard : ℝ≥0∞) ≤ ENNReal.ofReal R then
            mergeRate L A C ^ j else 0) ≤
            ENNReal.ofReal (C₁ * R ^ ((j : ℝ) / 2)) * (1 + eta1 L β) ^ (1 / 2 : ℝ) := by
  exact pair_small_cluster_contact_moment_of_inputs
    (fun L hL β hβ U A C u hu hA hC =>
      @cluster_shape_score_difference L hL β hβ U A C u hu hA hC)
    shape_score_truncated shape_score_weighted
    (fun L hL β hβ => @moment_generator L hL β hβ)
    stopped_scale_window j hj δ M c₀ K K' hδ hc₀ hc₀₁

end Z6
