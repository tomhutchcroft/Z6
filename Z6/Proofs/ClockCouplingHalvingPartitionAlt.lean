module

public import Mathlib
public import Z6.Defs.Sec10
public import Z6.Defs.Sec9
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.Proofs.ClockStoppedScaleConsequencesAlt
import Z6.Proofs.ClockCouplingHalvingPartition

open Filter MeasureTheory UnitAddTorus
open scoped NNReal ENNReal Topology RealInnerProductSpace

/-! # Clock coupling halving partition -/

public section

namespace Z6

/-- For each terminal intensity use a finite ordered sequence of subcritical endpoint intensities.
Each full block ends at the next halving level and only the last block can end earlier. -/
theorem clock_coupling_halving_partition
    (δ M_B c₀ : ℝ) (K K' : ℕ → ℝ) (hc₀ : 0 < c₀) (hc₀₁ : c₀ ≤ 1) :
    ∃ L₀ : ℕ, 1 ≤ L₀ ∧ ∀ L ≥ L₀, ∀ T : ℝ,
      EntryHistory L δ (max 2 M_B) c₀ K K' T →
      ClockStoppedBounds L δ M_B (entryS0 L) T →
      ∀ β₀ βt : ℝ≥0, β₀ ≤ βt → (βt : ℝ≥0∞) < criticalIntensity L →
        flowTime L β₀ = entryS0 L → flowTime L βt ≤ T →
        let lamStar := flowLambda L β₀
        0 < lamStar ∧
        ∃ n : ℕ, ∃ b : Fin (n + 1) → ℝ≥0,
          b 0 = β₀ ∧ b (Fin.last n) = βt ∧ StrictMono b ∧
          ∀ i : Fin n,
            let s := b i.castSucc
            let t := b i.succ
            let level := (2 : ℝ) ^ (- (i.val : ℝ)) * lamStar
            flowLambda L s = level ∧ level / 2 ≤ flowLambda L t ∧
            (i.val + 1 < n → flowLambda L t = level / 2) ∧
            IntervalIntegrable (fun b : ℝ => flowLambda L b * (flowG L b * chiReal L b))
              volume (s : ℝ) (t : ℝ) ∧
            F18.weightedTimeIntegral L (flowTime L s) (flowTime L t) (fun _ => 1) ≤
              Real.log 2 / 10 := by
  exact clock_coupling_halving_partition_of_inputs
    clock_stopped_scale_consequences δ M_B c₀ K K' hc₀ hc₀₁

end Z6

end
