module

public import Mathlib
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.Defs.Sec6
public import Z6.Proofs.ScalarRatioInitialTaylorEstimates
public import Z6.Assembly.UniformSpatialMoments
public import Z6.Assembly.SpatialMomentFlow
public import Z6.Assembly.StoppedScaleWindow

/-! # Assembly of the initial Taylor estimates for the scalar ratios -/

public section

open MeasureTheory UnitAddTorus Filter
open scoped NNReal ENNReal Topology ComplexConjugate

namespace Z6

theorem scalar_ratio_initial_taylor_estimates (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (hδ : δ ≤ 1e-8) (hc₀ : 0 < c₀) (hc₀₁ : c₀ ≤ 1)
    (Cσ : ℝ) :
  ∃ C > (0 : ℝ), ∃ L₀ : ℕ, ∀ L ≥ L₀, ∀ T : ℝ,
    EntryHistory L δ M c₀ K K' T →
    EntrySigmaFourthMoment Cσ L →
    ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
    entryS0 L ≤ flowTime L β → flowTime L β ≤ T →
    ∀ θ : UnitAddTorus (Fin 6),
    let d := flowLambda L β
    let R := max 1 (torusFreqNorm θ * corrLength L β)
    R ≤ 4 * d ^ (-(1 / 128 : ℝ)) →
    let H := Real.log (1 / d)
    let ω (b : ℝ) := (∑' z, (sigmaLaw L b z : ℂ) • mFourier z θ).re
    let a (b : ℝ) := ω b / phi L b.toNNReal θ ^ 2
    let ρ (b : ℝ≥0) := (torusFreqNorm θ * corrLength L b) ^ 2 / 12
    ∀ b y : ℝ≥0, b ≤ β → flowTime L β - H / 2 ≤ flowTime L b →
      y ≤ b → flowTime L y = flowTime L b - H / 2 →
      Summable (fun z => (sigmaLaw L y z : ℂ) • mFourier z θ) ∧
      |(phi L y θ)⁻¹ - 1 - ρ y| ≤ C * ρ y ^ 2 ∧
      |a y - 1| ≤ C * (d * ρ y + ρ y ^ 2) ∧
      |phi L y θ - 1 + ρ y| ≤ C * ρ y ^ 2 ∧
      |ω y - 1 + (2 + uRate L y) * ρ y| ≤ C * ρ y ^ 2 ∧
      torusFreqNorm θ * corrLength L y ≤ C * R * d ^ (1 / 4 : ℝ) := by
  exact scalar_ratio_initial_taylor_estimates_of_inputs
    uniform_spatial_moments
    (fun L hL β hβ0 hβ p => spatial_moment_flow hL hβ0 hβ p)
    stopped_scale_window δ M c₀ K K' hδ hc₀ hc₀₁ Cσ

end Z6
