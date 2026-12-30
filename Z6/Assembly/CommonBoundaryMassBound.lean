module

public import Mathlib
public import Z6.Defs.Sec3
public import Z6.Defs.Frontier
public import Z6.Foundations.EntryParameters
public import Z6.Proofs.CommonBoundaryMassBound
public import Z6.Proofs.CommonBoundarySmallMiddleMassAlt
public import Z6.Proofs.CommonBoundaryLargeMiddleMassAlt
public import Z6.Assembly.CommonBoundaryDyadicShellSum

/-! # Assembly of the common boundary mass bound -/

public section

open MeasureTheory
open scoped NNReal ENNReal

namespace Z6

theorem common_boundary_mass_bound
    (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (hδ : δ ≤ 1e-8) (hc₀ : 0 < c₀) (hc₀₁ : c₀ ≤ 1) :
    ∃ C₁ : ℝ, ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → ∀ T : ℝ,
      EntryHistory L δ M c₀ K K' T →
      ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L → entryS0 L ≤ flowTime L β →
        flowTime L β ≤ T →
        boundaryMass L β ≤ ENNReal.ofReal (C₁ * flowLambda L β ^ (3 / 5 : ℝ)) := by
  exact common_boundary_mass_bound_of_inputs
    (fun δ M c₀ K K' hδ hc₀ hc₀₁ =>
      common_boundary_small_middle_mass δ M c₀ K K' hδ hc₀ hc₀₁)
    (fun δ M c₀ K K' hδ hc₀ hc₀₁ =>
      common_boundary_large_middle_mass δ M c₀ K K' hδ hc₀ hc₀₁)
    (fun δ M c₀ K K' hδ hc₀ hc₀₁ =>
      common_boundary_dyadic_shell_sum δ M c₀ K K' hδ hc₀ hc₀₁)
    δ M c₀ K K' hδ hc₀ hc₀₁

end Z6
