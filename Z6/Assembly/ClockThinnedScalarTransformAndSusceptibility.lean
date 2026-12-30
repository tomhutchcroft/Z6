module

public import Mathlib
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.Defs.Sec9
public import Z6.Assembly.BoxTruncation
public import Z6.Assembly.ClockDisplacementPairLossAndMass
public import Z6.Assembly.ClockFiniteOpenBondExpectationDerivative
public import Z6.Foundations.UniformIntegrability
public import Z6.Proofs.ClockConnectionThinningInequality
public import Z6.Proofs.ClockExpectedOrderedTwoBondCutCountAlt
public import Z6.Proofs.ClockStoppedScaleConsequencesAlt
public import Z6.Proofs.ClockThinnedScalarTransformAndSusceptibility
public import Z6.Proofs.ClockThinningExactIntensityShift
public import Z6.Proofs.ClockThinningInequalityFreeBoxLimit
public import Z6.Proofs.ClockThinningPastLogTimeWindowAlt
public import Z6.Proofs.ThinnedConnectionScaleAndErrorMass

/-! # Assembly of the clock thinned scalar transform and susceptibility bound -/

public section

open MeasureTheory Filter
open Z6.TreeWitnesses (Site)
open scoped NNReal ENNReal Topology

namespace Z6

theorem clock_thinned_scalar_transform_and_susceptibility
    (δ M_B c₀ : ℝ) (K K' : ℕ → ℝ) (hc₀ : 0 < c₀) (hc₀₁ : c₀ ≤ 1) :
    ∃ C > (0 : ℝ), ∃ L₀ : ℕ, ∀ L ≥ L₀, ∀ T : ℝ,
      EntryHistory L δ (max 2 M_B) c₀ K K' T →
      ClockStoppedBounds L δ M_B (entryS0 L) T →
      ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
        entryS0 L ≤ flowTime L β → flowTime L β ≤ T →
        ∀ z ∈ Set.Icc (0 : ℝ) 1,
          let p (r : ℝ≥0) := 1 - Real.exp (-((r : ℝ) * entryJ L))
          let w (ω : Bond → Bool) :=
            ∑' x : cluster ω 0, clockTest (clockScale L β) z (pivotalDist ω 0 x)
          let f₀ := (∫ ω, w ω ∂percolationMeasure L β) / chiReal L β
          z < clockScale L β ∧ 0 < chiReal L β ∧
          Integrable w (percolationMeasure L β) ∧
          |f₀ - (1 + z)⁻¹| ≤ C * flowLambda L β ∧
          ∃ γ : ℝ≥0, 0 < γ ∧ γ ≤ β ∧ p γ = p β * (1 - z / clockScale L β) ∧
            0 < chiReal L γ ∧
            |chiReal L β / chiReal L γ - (1 + z)| ≤ C * flowLambda L β := by
  exact (Z6.clock_thinned_scalar_transform_and_susceptibility_of_inputs
    (Z6.thinned_connection_scale_and_error_mass_of_inputs
      Z6.clock_thinning_past_log_time_window
      (fun L hL β γ hβ0 hβ z hz hγ =>
        Z6.clock_thinning_exact_intensity_shift (β := β) (γ := γ) hL hβ0 hβ z hz hγ)
      (fun L hL γ β hγ hγβ hβ x =>
        Z6.clock_connection_thinning_inequality_of_inputs
        (fun L hL E hE f β hβ =>
          Z6.clock_finite_open_bond_expectation_derivative (β := β) hL E hE f hβ)
        (fun L hL β hβ0 E hE x =>
          Z6.clock_expected_ordered_two_bond_cut_count (β := β) hL hβ0 E hE x)
        (fun L hL γ β hγ hγβ hβ x =>
          Z6.clock_thinning_inequality_free_box_limit_of_inputs
            Z6.box_truncation
            (fun L hL β₂ hβ₂ =>
              Z6.subcritical_uniform_integrability (β₂ := β₂) hL hβ₂)
            hL hγ hγβ hβ x)
          hL hγ hγβ hβ x)
      Z6.clock_displacement_pair_loss_and_mass
      Z6.clock_stopped_scale_consequences)
    Z6.clock_stopped_scale_consequences) δ M_B c₀ K K' hc₀ hc₀₁

end Z6
