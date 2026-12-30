module

public import Mathlib
public import Z6.Defs.Sec9
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
import Z6.Clocks.IncreasingLower
import Z6.Proofs.ClockSmoothedSquareMeasureComparison

open MeasureTheory UnitAddTorus Classical
open Z6.TreeWitnesses (Site)
open scoped NNReal ENNReal Topology ComplexConjugate

/-! # Unconditional smoothed square measure comparison -/

public section

namespace Z6

/-- Use the same four measure hypotheses as clk:monotone-transfer. The smoothed square is evaluated at
a positive a, and the inverse powers are real. -/
theorem clock_smoothed_square_measure_comparison (k : ℕ) (C₀ : ℝ) (hC₀ : 0 ≤ C₀) :
    ∃ C > (0 : ℝ), ∀ (Ω : Type*) [MeasurableSpace Ω],
      ∀ (μ ν : Measure (Ω × (Fin k → ℝ≥0))) [IsFiniteMeasure μ] [IsFiniteMeasure ν],
      ∀ (π : Measure (Fin k → ℝ≥0)) (ε : ℝ), 0 < ε → ε ≤ 1 →
      (∫⁻ s, ENNReal.ofReal (1 + ∑ i, ((s i : ℝ) ^ 3)) ∂π) ≤ ENNReal.ofReal C₀ →
      |μ.real Set.univ - ν.real Set.univ| ≤ C₀ * ε →
      (∀ (b : Ω → ℝ) (h : (Fin k → ℝ≥0) → ℝ),
        Measurable b → Measurable h → Antitone h →
        (∀ x, b x ∈ Set.Icc 0 1) → (∀ s, h s ∈ Set.Icc 0 1) →
        (∫ p, b p.1 * h p.2 ∂μ) - (∫ p, b p.1 * h p.2 ∂ν) ≤ C₀ * ε) →
      (∀ i : Fin k,
        (∫⁻ p, ENNReal.ofReal ((p.2 i : ℝ) ^ 2) ∂μ) ≤
          (∫⁻ s, ENNReal.ofReal ((s i : ℝ) ^ 2) ∂π) + ENNReal.ofReal (C₀ * ε)) →
      (∀ i : Fin k, ∀ a' ∈ Set.Ioc (0 : ℝ) (1 / 4),
        ∀ a : ℝ, a = 0 ∨ a = a' ∨ a = 2 * a' →
        |(∫ p, Real.exp (-a * p.2 i) ∂ν) - (∫ s, Real.exp (-a * s i) ∂π)| ≤
          C₀ * ε / a' ^ 4) →
      ∀ a ∈ Set.Ioc (0 : ℝ) (1 / 4),
        let D (s : ℝ≥0) := (1 - Real.exp (-a * s)) ^ 2 / a ^ 2
        let err := C * (a + ε / a ^ 6)
        Monotone D ∧ (∀ s : ℝ≥0,
          (s : ℝ) ^ 2 * (1 - a * s) ≤ D s ∧ D s ≤ (s : ℝ) ^ 2 ∧ D s ≤ (a ^ 2)⁻¹) ∧
        ∀ i : Fin k,
          Integrable (fun s => (s i : ℝ) ^ 2) π ∧
          |(∫ p, D (p.2 i) ∂ν) - (∫ s, (s i : ℝ) ^ 2 ∂π)| ≤ err ∧
          ∀ b : Ω → ℝ, Measurable b → (∀ x, b x ∈ Set.Icc 0 1) →
            (∫ p, b p.1 * D (p.2 i) ∂μ) - (∫ p, b p.1 * D (p.2 i) ∂ν) ≤ err := by
  refine clock_smoothed_square_measure_comparison_of_inputs ?_ k C₀ hC₀
  intro Ω _ k μ ν _ _ π C₀ ε hε hε1 h1π h1 h2
  exact increasing_lower_bound μ ν π hε hε1 h1π h1 h2

end Z6
