module

public import Mathlib
public import Z6.Defs.Sec3
public import Z6.Defs.Frontier
public import Z6.Foundations.EntryParameters
public import Z6.Foundations.RootedLaw
public import Z6.Proofs.FutureVolumeSquareRootTransport
public import Z6.Assembly.FutureVolumeTransport
public import Z6.Assembly.StoppedScaleWindow

/-! # Assembly of the future volume square-root transport -/

public section

open MeasureTheory UnitAddTorus Filter Set
open scoped NNReal ENNReal Topology ComplexConjugate

namespace Z6

/-- The paper integrates in log-susceptibility time. The integral is pulled back to intensity with
the Jacobian `G χ`, retaining the full available history. -/
theorem future_volume_square_root_transport
    (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (hδ : δ ≤ 1e-8) (hc₀ : 0 < c₀) (hc₀₁ : c₀ ≤ 1) :
    ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → ∀ T : ℝ,
      EntryHistory L δ M c₀ K K' T →
      ∀ βs βt : ℝ≥0, βs ≤ βt → (βt : ℝ≥0∞) < criticalIntensity L →
        entryS0 L / 2 ≤ flowTime L βs → flowTime L βt ≤ T →
        let integrand (b : ℝ) :=
          Real.sqrt (eta1 L b.toNNReal).toReal * (flowG L b * chiReal L b)
        let D := seedSpatialMoment L βs βt 0
        (∀ A : Finset (Fin 6 → ℤ), A.Nonempty → D A < ⊤) ∧
        IntervalIntegrable integrand volume (βs : ℝ) (βt : ℝ) ∧
        (volumeBiased L βs (finLift fun A => ENNReal.ofReal ((Real.sqrt (D A).toReal - 1) ^ 2))) ^
            (1 / 2 : ℝ) ≤
          ENNReal.ofReal ((1 / 2) * ∫ b in (βs : ℝ)..(βt : ℝ), integrand b) := by

  exact future_volume_square_root_transport_of_inputs
    (fun κ hκ => future_volume_transport κ hκ)
    (fun W a hW ha δ M c₀ K K' hc₀ hc₀1 => stopped_scale_window W a hW ha δ M c₀ K K' hc₀ hc₀1)
    δ M c₀ K K' hδ hc₀ hc₀₁

end Z6
