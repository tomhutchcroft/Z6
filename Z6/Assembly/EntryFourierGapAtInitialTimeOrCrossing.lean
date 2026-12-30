module

public import Mathlib
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.Defs.Sec8
public import Z6.Proofs.EntryFourierGapAtInitialTimeOrCrossing
public import Z6.Proofs.EntryWalkHeatKernel
public import Z6.Proofs.EntryInitialSpatialScaleAlt
public import Z6.Assembly.EntryStoppedVolumeAndSpatialMoments
public import Z6.Assembly.EntryCoarseBootstrapSetup
public import Z6.Proofs.EntryWalkPathDomination
public import Z6.Foundations.FourierMarkNorm
public import Z6.Assembly.EntryWalkInitialBounds

/-! # Assembly of the entry Fourier gap at the initial time or crossing -/

public section

open MeasureTheory UnitAddTorus
open scoped NNReal ENNReal ComplexConjugate DiscreteConvolution

namespace Z6

/-- The crossing is asserted when it has occurred before the stopped endpoint, equivalently by any
eligible evaluation time at which χd ≥ ρ. -/
theorem entry_fourier_gap_at_initial_time_or_crossing :
    ∃ εmax ρmax c : ℝ, 0 < εmax ∧ εmax ≤ 1 / 10 ∧ 0 < ρmax ∧ 0 < c ∧
    ∀ ρ ε₀ Cstar : ℝ, 0 < ρ → ρ ≤ ρmax → 0 < ε₀ → ε₀ ≤ εmax → 0 < Cstar →
    ∃ L₀ : ℕ, 1 ≤ L₀ ∧ ∀ L : ℕ, L₀ ≤ L →
      let βe := (1 - entryJ L ^ (1 / 100 : ℝ)).toNNReal
      let te := flowTime L βe
      let J := fun z => ENNReal.ofReal (interaction L z)
      let K4 := fun β : ℝ≥0 =>
        let τ := twoPoint L β
        let τ2 := τ ⋆ᵣ₊ τ
        J ⋆ᵣ₊ (τ2 ⋆ᵣ₊ τ2)
      let stop₁ := fun β : ℝ≥0 =>
        |flowG L β - 1| + |flowV L β - 1| + |flowS L β / entryQJ L - 1|
      let stop₂ := fun β : ℝ≥0 => |gRate L β| + |vRate L β| + |uRate L β|
      let stop₃ := fun β : ℝ≥0 => ⨆ z, K4 β z
      let good := fun β : ℝ≥0 => stop₁ β ≤ ε₀ ∧ stop₂ β ≤ ε₀ ∧
        stop₃ β ≤ ENNReal.ofReal (Cstar * entryJ L * chiReal L β)
      ∀ T : ℝ, te ≤ T → T ≤ entryS0 L →
      (∀ b : ℝ≥0, (b : ℝ≥0∞) < criticalIntensity L →
        te ≤ flowTime L b → flowTime L b ≤ T → good b) →
      let Jhat := fun θ : UnitAddTorus (Fin 6) => ∑' z, (interaction L z : ℂ) * mFourier z θ
      let d := fun θ => 1 - (Jhat θ).re
      let βstar : ℝ≥0 := 1 / 2
      let j := entryJ L
      (βstar : ℝ≥0∞) < criticalIntensity L ∧ chiReal L βstar ≤ 2 ∧
      (∀ x : Fin 6 → ℤ, 0 < interaction L x →
        percolationMeasure L βstar {ω | cluster ω 0 = {0, x}} =
          ENNReal.ofReal ((1 - Real.exp (-(βstar : ℝ) * j)) *
            Real.exp (-(βstar : ℝ) * (2 - 2 * j))) ∧
        ENNReal.ofReal (c * j) ≤ percolationMeasure L βstar {ω | cluster ω 0 = {0, x}}) ∧
      (∀ θ, c * d θ ≤ 1 - phi L βstar θ) ∧
      ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L → βstar ≤ β → flowTime L β ≤ T →
        ∀ θ, ρ ≤ chiReal L β * d θ →
          ∃ b ∈ Set.Icc βstar β, phi L b θ ≤ 1 - c * ρ ∧
            (if ρ ≤ chiReal L βstar * d θ then b = βstar else
              chiReal L b * d θ = ρ ∧ ∀ a ∈ Set.Ico βstar b, chiReal L a * d θ < ρ) := by
  exact entry_fourier_gap_at_initial_time_or_crossing_of_inputs
    entry_walk_heat_kernel entry_initial_spatial_scale
    entry_stopped_volume_and_spatial_moments entry_coarse_bootstrap_setup
    entry_walk_path_domination
    (fun L β hβ θ => fourier_mark_norm hβ θ) entry_walk_initial_bounds

end Z6
