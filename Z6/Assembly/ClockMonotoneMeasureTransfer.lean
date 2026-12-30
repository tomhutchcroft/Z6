module

public import Mathlib
public import Z6.Defs.Sec9
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.Proofs.ClockMonotoneMeasureTransfer
public import Z6.Clocks.IncreasingLower
public import Z6.Proofs.ClockSmoothedSquareMeasureComparisonAlt

open MeasureTheory UnitAddTorus Classical
open Z6.TreeWitnesses (Site)
open scoped NNReal ENNReal Topology ComplexConjugate

/-! # Unconditional monotone measure transfer -/

public section

namespace Z6

/-- The coordinates are nonnegative real numbers. The Lipschitz premise is the pointwise inequality
for the sum distance. The third-moment and second-moment hypotheses use extended integrals to
exclude infinite moments. Label tests are measurable, as is required to integrate them over an
arbitrary measurable space. -/
theorem clock_monotone_measure_transfer (k : ℕ) (C₀ : ℝ) (hC₀ : 0 ≤ C₀) :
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
      ∀ (b : Ω → ℝ) (h : (Fin k → ℝ≥0) → ℝ),
        Measurable b → Measurable h →
        (∀ x, b x ∈ Set.Icc 0 1) → (∀ s, |h s| ≤ 1) →
        (∀ s t, |h s - h t| ≤ ∑ i, |(s i : ℝ) - t i|) →
        |(∫ p, b p.1 * h p.2 ∂μ) - (∫ p, b p.1 * h p.2 ∂ν)| ≤ C * ε ^ (1 / 16 : ℝ) := by
  exact Z6.clock_monotone_measure_transfer_of_inputs
    (fun Ω _ k μ ν _ _ π C₀ ε hε hε1 h1π h1 h2 =>
      Z6.increasing_lower_bound μ ν π hε hε1 h1π h1 h2)
    (fun k C₀ hC₀ => Z6.clock_smoothed_square_measure_comparison k C₀ hC₀) k C₀ hC₀

end Z6
