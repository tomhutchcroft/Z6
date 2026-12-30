module

public import Mathlib
public import Z6.Defs.Sec6
public import Z6.Defs.Frontier
public import Z6.Foundations.EntryParameters
public import Z6.Foundations.SquareDiagram
public import Z6.Defs.Sec3
public import Z6.Foundations.RootedLaw
public import Z6.Defs.Entry
public import Z6.Proofs.MixedWindowFutureVolumeEstimates
public import Z6.Assembly.FutureVolumeTransport
public import Z6.Assembly.StoppedScaleWindow

/-! # Assembly of the mixed-window future-volume estimates -/

public section

open MeasureTheory UnitAddTorus Filter
open scoped NNReal ENNReal Topology ComplexConjugate

namespace Z6

theorem mixed_window_future_volume_estimates (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (hc₀ : 0 < c₀) (hc₀₁ : c₀ ≤ 1) :
  ∃ C > (0 : ℝ), ∃ L₀ : ℕ, ∀ L ≥ L₀, ∀ T : ℝ,
    EntryHistory L δ M c₀ K K' T →
    ∀ βs β : ℝ≥0, βs < β → (β : ℝ≥0∞) < criticalIntensity L →
    entryS0 L ≤ flowTime L β → flowTime L β ≤ T →
    let h := flowTime L β - flowTime L βs
    let d := flowLambda L β
    h ≤ Real.log (1 / d) / 2 →
    let ϑ := Real.exp (-h)
    let q := 1 + ϑ / 4
    let G := flowG L β
    let D := attachRate L βs 1
    let F A := (seedSpatialMoment L βs β 0 A).toReal
    let U A := (F A - ϑ) / (1 - ϑ)
    let E (f : Finset (Fin 6 → ℤ) → ℝ) := volumeBiased L βs (finLift fun A => ENNReal.ofReal (f A))
    E (fun A => D A * |U A - 1|) ≤ ENNReal.ofReal (C * (1 + h) * Real.sqrt d) ∧
    E (fun A => if q < D A then D A * F A else 0) ≤
      ENNReal.ofReal (C * (d / ϑ ^ 2 + h * d / (ϑ * Real.sqrt G))) ∧
    E (fun A => if q < D A then D A + D A ^ 2 else 0) ≤ ENNReal.ofReal (C * d / ϑ ^ 2) := by
  exact mixed_window_future_volume_estimates_of_inputs
    (fun κ hκ => future_volume_transport κ hκ)
    (fun W a hW ha δ M c₀ K K' hc₀ hc₀1 => stopped_scale_window W a hW ha δ M c₀ K K' hc₀ hc₀1)
    δ M c₀ K K' hc₀ hc₀₁

end Z6
