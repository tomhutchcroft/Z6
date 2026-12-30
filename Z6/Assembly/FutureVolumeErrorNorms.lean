module

public import Mathlib
public import Z6.Defs.Sec3
public import Z6.Foundations.EntryParameters
public import Z6.Foundations.RootedLaw
public import Z6.Evolution.FutureVolumeErrorNorms
public import Z6.Proofs.FutureVolumeTerminalDerivative
public import Z6.Assembly.FutureVolumeSemigroupMean
public import Z6.Assembly.FutureVolumeSprinkling
public import Z6.Assembly.MomentGenerator

/-! # Assembly of the future-volume error norm bounds -/

public section

open MeasureTheory UnitAddTorus
open scoped NNReal ENNReal ComplexConjugate

namespace Z6

/-- The norms use the cluster marginal of rootedLaw, which is the volume-biased law.
Time integrals are in the intensity coordinate with Jacobian Gχ. -/
theorem future_volume_error_norms
    (κ : ℝ) (hκ : κ < 1) :
  ∃ C > (0 : ℝ), ∀ L : ℕ, 1 ≤ L → ∀ βs βt : ℝ≥0, βs ≤ βt → (βt : ℝ≥0∞) < criticalIntensity L →
    (∀ b : ℝ≥0, βs ≤ b → b ≤ βt → |gRate L b| ≤ κ) →
      let Site := Fin 6 → ℤ
      let D := fun b c A => (seedSpatialMoment L b c 0 A).toReal
      let J := fun b : ℝ => flowG L b * chiReal L b * Real.sqrt ((eta1 L b.toNNReal).toReal)
      let e := fun (p : Set Site × Site) => finLift (fun A => D βs βt A - 1) p.1
      IntervalIntegrable J volume (βs : ℝ) (βt : ℝ) ∧
      eLpNorm e 1 (rootedLaw L βs) ≤ ENNReal.ofReal (∫ b in (βs : ℝ)..(βt : ℝ), J b) ∧
      eLpNorm e 2 (rootedLaw L βs) ≤
        ENNReal.ofReal (C * (∫ b in (βs : ℝ)..(βt : ℝ), J b) / Real.sqrt (flowG L βs)) := by
  exact future_volume_error_norms_of_inputs
    (fun _ hL _ _ hst hβt => future_volume_terminal_derivative hL hst hβt)
    (fun _ hL _ _ hst hβt => future_volume_semigroup_mean hL hst hβt)
    (fun κ hκ => future_volume_sprinkling κ hκ)
    (fun _ hL _ hβ => moment_generator hL hβ) κ hκ

end Z6
