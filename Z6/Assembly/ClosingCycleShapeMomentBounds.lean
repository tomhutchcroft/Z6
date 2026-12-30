module

public import Mathlib
public import Z6.Defs.Sec7
public import Z6.Defs.Sec9
public import Z6.Defs.Sec10
public import Z6.Proofs.ClosingCycleShapeMomentBounds
public import Z6.Assembly.StoppedNormalizedVolumeMoments
public import Z6.Assembly.UniformSpatialMoments

/-! # Assembly of the closing cycle shape moment bounds -/

public section

open MeasureTheory UnitAddTorus
open scoped NNReal ENNReal ComplexConjugate

namespace Z6

set_option linter.unusedVariables false in
/-- The volume-biased moments use the shape spread of Sec. 7 on finite clusters. The constant is
chosen without a rank parameter. -/
theorem closing_cycle_shape_moment_bounds
    (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (hδ : δ ≤ 1e-8) (hc₀ : 0 < c₀) (hc₀₁ : c₀ ≤ 1) :
    ∃ C > (0 : ℝ), ∃ L₀ : ℕ, ∀ L ≥ L₀, ∀ T, EntryHistory L δ M c₀ K K' T →
      ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
        entryS0 L ≤ flowTime L β → flowTime L β ≤ T →
        let Z := fun A : Finset (Fin 6 → ℤ) => normalizedVolume L β A
        let S := shapeSpread L β
        let E := fun f : Finset (Fin 6 → ℤ) → ℝ =>
          volumeBiased L β (finLift fun A => ENNReal.ofReal (f A))
        E (fun A => Z A ^ 2) ≤ ENNReal.ofReal C ∧ E (fun A => Z A ^ 3) ≤ ENNReal.ofReal C ∧
        E (fun A => Z A ^ 4) < ⊤ ∧ E (fun A => S A ^ 2) < ⊤ ∧
        E (fun A => Z A ^ 2 * S A) ≤
          E (fun A => Z A ^ 4) ^ (1 / 2 : ℝ) * E (fun A => S A ^ 2) ^ (1 / 2 : ℝ) ∧
        E (fun A => Z A ^ 4) ^ (1 / 2 : ℝ) * E (fun A => S A ^ 2) ^ (1 / 2 : ℝ) ≤
          ENNReal.ofReal C := by
  exact closing_cycle_shape_moment_bounds_of_inputs
    (fun n δ M c₀ K K' hc₀ hc₀1 => stopped_normalized_volume_moments n δ M c₀ K K' hc₀ hc₀1)
    (fun n hn δ M c₀ K K' hc₀ hc₀1 => uniform_spatial_moments n hn δ M c₀ K K' hc₀ hc₀1)
    δ M c₀ K K' hδ hc₀ hc₀₁

end Z6
