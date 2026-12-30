module

public import Mathlib
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.Defs.Sec10
public import Z6.Defs.Sec9
public import Z6.External.Prokhorov
public import Z6.Statements.IsISELaw
public import Z6.Proofs.CriticalTruncatedClusterMeanAndTailUpperBounds

open Filter MeasureTheory UnitAddTorus Asymptotics
open MeasureTheory ProbabilityTheory Filter Asymptotics
open Z6.TreeWitnesses (Site)
open scoped NNReal ENNReal Topology BoundedContinuousFunction Nat Classical

/-! # Critical truncated cluster mean and tail upper bounds -/

public section

namespace Z6

set_option linter.unusedVariables false in
theorem critical_truncated_cluster_mean_and_tail_upper_bounds_of_inputs
    (h_truncated_cluster_size_intensity_derivative_bound :
      ∀ (L : ℕ) (hL : 1 ≤ L) (m : ℕ) (β : ℝ≥0) (hβ : 0 < β)
        (hβc : (β : ℝ≥0∞) ≤ criticalIntensity L),
        let X := fun ω : Bond → Bool => ((min (cluster ω 0).encard (m : ℕ∞)).toNat : ℝ)
        let mean := fun b : ℝ => ∫ ω, X ω ∂percolationMeasure L b.toNNReal
        DifferentiableAt ℝ mean (β : ℝ) ∧
        |deriv mean (β : ℝ)| ≤ (β : ℝ)⁻¹ * Real.sqrt m * mean β)
    (h_three_amplitude_intensity_asymptotics :
      ∃ L₀ : ℕ, 1 ≤ L₀ ∧ ∀ L ≥ L₀,
        ∃ βc : ℝ≥0, criticalIntensity L = βc ∧ 0 < βc ∧
        ∃ cG cV cS : ℝ, 0 < cG ∧ 0 < cV ∧ 0 < cS ∧
          let F := 𝓝[<] βc
          let ε (β : ℝ≥0) := (βc : ℝ) - (β : ℝ)
          (∀ᶠ β : ℝ≥0 in F, DifferentiableAt ℝ (chiReal L) (β : ℝ)) ∧
          Tendsto (fun β : ℝ≥0 => flowTime L β) F atTop ∧
          (fun β : ℝ≥0 => flowG L β) ~[F]
            (fun β => cG * flowTime L β ^ (-(2 / 7) : ℝ)) ∧
          (fun β : ℝ≥0 => flowV L β) ~[F]
            (fun β => cV * flowTime L β ^ (-(4 / 7) : ℝ)) ∧
          (fun β : ℝ≥0 => flowS L β) ~[F]
            (fun β => cS * flowTime L β ^ (-(1 / 21) : ℝ)) ∧
          (fun β : ℝ≥0 => chiReal L β) ~[F]
            (fun β => |Real.log (ε β)| ^ (2 / 7 : ℝ) / (cG * ε β)) ∧
          (fun β : ℝ≥0 => zetaReal L β) ~[F] (fun β => cV / (cG ^ 2 * (ε β) ^ 2)) ∧
          (fun β : ℝ≥0 => corrLength L β) ~[F]
            (fun β => Real.sqrt (cS / cG) * (ε β) ^ (-(1 / 2) : ℝ) *
              |Real.log (ε β)| ^ (5 / 42 : ℝ))) :
    ∃ L₀ : ℕ, ∀ L ≥ L₀, ∃ βc : ℝ≥0, criticalIntensity L = βc ∧ 0 < βc ∧
      ∃ C > (0 : ℝ), ∃ m₀ : ℕ, 2 ≤ m₀ ∧ ∀ m ≥ m₀,
        let ell := (Real.log m / 2) ^ (2 / 7 : ℝ)
        (∫ ω, ((min (cluster ω 0).encard (m : ℕ∞)).toNat : ℝ)
            ∂percolationMeasure L βc) ≤ C * Real.sqrt m * ell ∧
        percolationMeasure L βc {ω | (m : ℕ∞) ≤ (cluster ω 0).encard} ≤
          ENNReal.ofReal (C * ell / Real.sqrt m) := by
  exact Z6.critical_truncated_cluster_mean_and_tail_upper_bounds_alt_of_inputs
    h_truncated_cluster_size_intensity_derivative_bound h_three_amplitude_intensity_asymptotics

end Z6
