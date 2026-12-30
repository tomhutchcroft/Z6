module

public import Mathlib
public import Z6.Defs.Sec3
public import Z6.Defs.Frontier
public import Z6.Foundations.EntryParameters
public import Z6.Proofs.CommonBoundaryShellFutureVolumeMoment
public import Z6.Proofs.SmallSeedIntensityAndLikelihoodAlt
public import Z6.Assembly.FutureVolumeSquareRootTransport
public import Z6.Assembly.BetaDifferenceOnCommonBoundaryWindow
public import Z6.Assembly.CommonBoundaryShellContactRateComparison
public import Z6.Assembly.StoppedScaleWindow

open MeasureTheory UnitAddTorus Filter Set
open Classical
open scoped NNReal ENNReal Topology ComplexConjugate

/-! # Future-volume moment on the common-boundary shells -/

public section

namespace Z6

/-- The quotient `c₀` is continued by its value one at rate zero. The dyadic fraction and its double
determine the two earlier intensities. -/
theorem common_boundary_shell_future_volume_moment
    (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (hδ : δ ≤ 1e-8) (hc₀ : 0 < c₀) (hc₀₁ : c₀ ≤ 1) :
    ∃ C₁ : ℝ, ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → ∀ T : ℝ,
      EntryHistory L δ M c₀ K K' T →
      ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L → entryS0 L ≤ flowTime L β →
        flowTime L β ≤ T →
        let G := flowG L β
        let x := chiReal L β
        let d := flowLambda L β
        let D := attachRate L β 1
        let R (r : ℝ) := (G * x * r) ^ 2
        let rstar := d ^ (3 / 5 : ℝ)
        let r (j : ℕ) := (2 : ℝ)⁻¹ ^ j / 8
        let c₀fun (u : ℝ) := if u = 0 then 1 else (1 - Real.exp (-u)) / u
        let S (b : ℝ≥0) (C : Finset (Fin 6 → ℤ)) :=
          (∫⁻ ω, ∑' A : clustersOff C ω,
            ((A : Set (Fin 6 → ℤ)).encard : ℝ≥0∞) * mergeRate L C A *
              ENNReal.ofReal (c₀fun (((β : ℝ) - (b : ℝ)) * (mergeRate L C A).toReal))
            ∂percolationMeasure L β) / ENNReal.ofReal (G * x * C.card)
        ∀ j : ℕ, rstar ≤ r j →
        let ρ := r j
        ∀ β₁ β₂ : ℝ≥0,
          (β₁ : ℝ≥0∞) < criticalIntensity L → (β₂ : ℝ≥0∞) < criticalIntensity L →
          entryS0 L / 2 ≤ flowTime L β₁ → entryS0 L / 2 ≤ flowTime L β₂ →
          chiReal L β₁ = ρ * x → chiReal L β₂ = 2 * ρ * x →
          ∀ b : ℝ≥0, b = β₁ ∨ b = β₂ →
            (∀ C : Finset (Fin 6 → ℤ), C.Nonempty → S b C < ⊤) ∧
            volumeBiased L β (finLift fun C =>
              if (C.card : ℝ) ≤ R ρ ∧ D C ≤ 2 then ENNReal.ofReal (((S b C).toReal - 1) ^ 2)
              else 0) ≤ ENNReal.ofReal
                (C₁ * ρ * (d * Real.log (2 / ρ) ^ 2) ^ (399 / 400 : ℝ)) := by
  exact common_boundary_shell_future_volume_moment_of_inputs
    small_seed_intensity_and_likelihood
    future_volume_square_root_transport
    beta_difference_on_common_boundary_window
    common_boundary_shell_contact_rate_comparison
    stopped_scale_window
    δ M c₀ K K' hδ hc₀ hc₀₁

end Z6
