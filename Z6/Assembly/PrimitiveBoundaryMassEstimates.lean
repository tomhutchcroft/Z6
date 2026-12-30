module

public import Mathlib
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.Defs.Sec6
public import Z6.Proofs.PrimitiveBoundaryMassEstimates
public import Z6.Assembly.CommonBoundaryMassBound
public import Z6.Assembly.StoppedScaleWindow

/-! # Assembly of the primitive common-boundary mass estimates -/

public section

open MeasureTheory
open scoped NNReal ENNReal

namespace Z6

theorem primitive_boundary_mass_estimates (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (hδ : δ ≤ 1e-8) (hc₀ : 0 < c₀) (hc₀₁ : c₀ ≤ 1)
    (Cb CopAbs Klook Cop : ℝ) :
  ∃ C > (0 : ℝ), ∃ L₀ : ℕ, ∀ L ≥ L₀, ∀ T : ℝ,
    EntryHistory L δ M c₀ K K' T →
    EntryOperatorProfiles Cb CopAbs Klook Cop L →
    ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
    entryS0 L / 2 ≤ flowTime L β → flowTime L β ≤ T →
    let d := flowLambda L β
    boundaryMass L β ≤ ENNReal.ofReal (C * d ^ (3 / 5 : ℝ)) ∧
    boundaryMass L β ≤ ENNReal.ofReal (C * flowG L β * d ^ (1 / 8 : ℝ)) := by
  exact primitive_boundary_mass_estimates_of_inputs
    (fun δ M c₀ K K' hδ hc₀ hc₀₁ => common_boundary_mass_bound δ M c₀ K K' hδ hc₀ hc₀₁)
    (fun W a hW ha δ M c₀ K K' hc₀ hc₀1 => stopped_scale_window W a hW ha δ M c₀ K K' hc₀ hc₀1)
    δ M c₀ K K' hδ hc₀ hc₀₁ Cb CopAbs Klook Cop

end Z6
