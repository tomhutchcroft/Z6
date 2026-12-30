module

public import Mathlib
public import Z6.Defs.Sec9
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.Assembly.BoxTruncation
public import Z6.Assembly.ClockDisplacementPairLossAndMass
public import Z6.Assembly.ClockFiniteOpenBondExpectationDerivative
public import Z6.Foundations.UniformIntegrability
public import Z6.Proofs.ClockConnectionThinningInequality
public import Z6.Proofs.ClockExpectedOrderedTwoBondCutCountAlt
public import Z6.Proofs.ClockStoppedScaleConsequencesAlt
public import Z6.Proofs.ClockThinningExactIntensityShift
public import Z6.Proofs.ClockThinningInequalityFreeBoxLimit
public import Z6.Proofs.ClockThinningPastLogTimeWindowAlt
public import Z6.Proofs.ThinnedConnectionScaleAndErrorMass

/-! # Assembly of the thinned connection scale and error mass -/

public section

open MeasureTheory UnitAddTorus Classical
open Z6.TreeWitnesses (Site)
open scoped NNReal ENNReal Topology ComplexConjugate

namespace Z6

set_option linter.unusedVariables false in
/-- The time parametrization is a subcritical inverse on the range actually integrated. -/
theorem thinned_connection_scale_and_error_mass
    (δ M_B c₀ : ℝ) (K K' : ℕ → ℝ)
    (hc₀ : 0 < c₀) (hc₀₁ : c₀ ≤ 1) :
    ∃ C > (0 : ℝ), ∃ L₀ : ℕ, ∀ L ≥ L₀, ∀ T : ℝ,
      EntryHistory L δ (max 2 M_B) c₀ K K' T →
      ClockStoppedBounds L δ M_B (entryS0 L) T →
      ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
        entryS0 L ≤ flowTime L β → flowTime L β ≤ T →
      ∀ z : ℝ, 0 ≤ z → z ≤ flowLambda L β ^ (-(1 / 10 : ℝ)) →
      ∀ γ : ℝ≥0, 0 < γ → γ ≤ β →
        let p (b : ℝ≥0) := 1 - Real.exp (-((b : ℝ) * entryJ L))
        let χ := chiReal L β
        let G := flowG L β
        let n := clockScale L β
        p γ = p β * (1 - z / n) →
        let t := flowTime L β
        let r := χ / chiReal L γ
        let v₀ := Real.log r
        let vStar := Real.log (1 + 4 * z)
        let test (x : Site) (ω : Bond → Bool) := clockTest n z (pivotalDist ω 0 x)
        let err (x : Site) :=
          (∫ ω in {ω | x ∈ cluster ω 0}, test x ω ∂percolationMeasure L β) -
            (twoPoint L γ x).toReal
        (∃ g₀ gS : ℝ, 0 ≤ g₀ ∧ 0 ≤ gS ∧ g₀ + gS ≤ C * flowLambda L β ∧
          (∀ b : ℝ≥0, (b : ℝ≥0∞) < criticalIntensity L →
            flowTime L b ∈ Set.Icc (t - vStar) t →
            |gRate L b| ≤ g₀ ∧ |uRate L b| ≤ gS) ∧
          g₀ * v₀ ≤ 1 / 4 ∧ gS * v₀ ≤ 1 / 4 ∧
          |r - 1 - z| ≤ 4 * g₀ * v₀ * z +
            z ^ 2 / (2 * (rangeCount L : ℝ) * G * χ)) ∧
        (∃ intensity : ℝ → ℝ≥0, intensity t = β ∧ intensity (t - v₀) = γ ∧
          (∀ v ∈ Set.Icc (0 : ℝ) v₀, (intensity (t - v) : ℝ≥0∞) < criticalIntensity L ∧
            flowTime L (intensity (t - v)) = t - v) ∧
          (let f (v : ℝ) := Real.exp v * G / flowG L (intensity (t - v))
           IntervalIntegrable f volume 0 v₀ ∧
             G * χ * ((β : ℝ) - γ) = ∫ v in (0 : ℝ)..v₀, f v)) ∧
        0 ≤ v₀ ∧ v₀ ≤ Real.log (1 + 2 * z) ∧
        (∀ x : Site, IntegrableOn (test x) {ω | x ∈ cluster ω 0} (percolationMeasure L β) ∧
          0 ≤ err x) ∧
        Summable err ∧
        (∀ θ : UnitAddTorus (Fin 6), Summable (fun x => (err x : ℂ) * mFourier x θ) ∧
          ‖∑' x, (err x : ℂ) * mFourier x θ‖ ≤ ∑' x, err x) ∧
        (∑' x, err x) / χ ≤ C * flowLambda L β * z * min 1 (4 * z) := by
  exact Z6.thinned_connection_scale_and_error_mass_of_inputs
    Z6.clock_thinning_past_log_time_window
    (fun L hL β γ hβ0 hβ z hz hγ =>
      Z6.clock_thinning_exact_intensity_shift hL hβ0 hβ z hz hγ)
    (fun L hL γ β hγ hγβ hβ x =>
      Z6.clock_connection_thinning_inequality_of_inputs
      (fun L hL E hE f β hβ =>
        Z6.clock_finite_open_bond_expectation_derivative hL E hE f hβ)
      (fun L hL β hβ0 E hE x =>
        Z6.clock_expected_ordered_two_bond_cut_count hL hβ0 E hE x)
      (fun L hL γ β hγ hγβ hβ x =>
        Z6.clock_thinning_inequality_free_box_limit_of_inputs
          Z6.box_truncation
          (fun L hL β₂ hβ₂ => Z6.subcritical_uniform_integrability hL hβ₂)
          hL hγ hγβ hβ x)
      hL hγ hγβ hβ x)
    Z6.clock_displacement_pair_loss_and_mass
    Z6.clock_stopped_scale_consequences δ M_B c₀ K K' hc₀ hc₀₁

end Z6
