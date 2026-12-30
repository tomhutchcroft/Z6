module

public import Mathlib
public import Z6.Defs.Sec9
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.Proofs.ClockLabelledDisplacementPolynomialMoment
public import Z6.Assembly.UniformSpatialMoments
public import Z6.Assembly.RangeLeCorrLengthHistory

/-! # Assembly of the clock-labelled displacement polynomial moment -/

public section

open MeasureTheory
open scoped NNReal ENNReal BigOperators Pointwise
open Z6.TreeWitnesses (Site)

namespace Z6

/-- Use the Euclidean interaction range below ξ from the entry history. The unnormalized labelled
moment uses the constant clock test. -/
theorem clock_labelled_displacement_polynomial_moment
    (j : ℕ) (δ M_B c₀ : ℝ) (K K' : ℕ → ℝ) (hc₀ : 0 < c₀) (hc₀₁ : c₀ ≤ 1) :
    ∃ C C' : ℝ, 0 < C ∧ 0 < C' ∧ ∃ L₀ : ℕ, ∀ L ≥ L₀, ∀ T : ℝ,
      EntryHistory L δ (max 2 M_B) c₀ K K' T →
      ClockStoppedBounds L δ M_B (entryS0 L) T →
      ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
        entryS0 L ≤ flowTime L β → flowTime L β ≤ T →
          let ξ := corrLength L β
          let χ := chiReal L β
          let w (v : Site) : ℝ := (1 + ‖latticeEuclid v‖ / ξ) ^ (2 * j)
          let seed := finLift fun A : Finset Site => ∑ b ∈ A, ∑ c ∈ A, w (c - b)
          let spatial (x : Site) := w x * (twoPoint L β x).toReal
          0 < ξ ∧
          Integrable (fun p : (Finset Site × Finset Bond) × ℕ × Site × Site =>
            w (p.2.2.2 - p.2.2.1)) (clockLabelledMeasure L β) ∧
          Integrable (fun ω => seed (cluster ω 0) / ((cluster ω 0).encard : ℝ≥0∞).toReal)
            (percolationMeasure L β) ∧
          Summable spatial ∧
          clockLabelledH L β w (fun _ => 1) ≤ C * χ ^ 2 * clusterAverageReal L β seed ∧
          C * χ ^ 2 * clusterAverageReal L β seed = C * χ ^ 2 * (∑' x, spatial x) ∧
          C * χ ^ 2 * (∑' x, spatial x) ≤ C' * χ ^ 3 := by
  exact clock_labelled_displacement_polynomial_moment_of_inputs
    (fun n hn δ M c₀ K K' hc₀ hc₀1 =>
      uniform_spatial_moments n hn δ M c₀ K K' hc₀ hc₀1)
    (fun δ M c₀ K K' hc₀ hc₀1 => range_le_corrLength_history δ M c₀ K K' hc₀ hc₀1)
    j δ M_B c₀ K K' hc₀ hc₀₁

end Z6
