module

public import Mathlib
public import Z6.Defs.Sec9
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
import Z6.Proofs.ClockExteriorDisplacementCapAndTail

public section

open MeasureTheory
open scoped NNReal ENNReal BigOperators Pointwise
open Z6.TreeWitnesses (Site)

namespace Z6

set_option linter.unusedVariables false in
/-- The capped mark sums an increasing fixed-label weight on the closing cluster. Its tail uses the
unnormalized labelled H measure with the constant clock test.
clk:exterior-cap#labelled-moment-bound -/
theorem clock_exterior_displacement_cap_and_tail_of_inputs_v2
    (h_clock_labelled_displacement_polynomial_moment : ∀ (j : ℕ) (δ M_B c₀ : ℝ) (K K' : ℕ → ℝ) (hc₀ : 0 < c₀) (hc₀₁ : c₀ ≤ 1),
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
            C * χ ^ 2 * (∑' x, spatial x) ≤ C' * χ ^ 3)
    (J : ℕ) (δ M_B c₀ : ℝ) (K K' : ℕ → ℝ) (hc₀ : 0 < c₀) (hc₀₁ : c₀ ≤ 1) :
    ∃ L₀ : ℕ, ∀ L ≥ L₀, ∀ T : ℝ,
      EntryHistory L δ (max 2 M_B) c₀ K K' T →
      ClockStoppedBounds L δ M_B (entryS0 L) T →
      ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
        entryS0 L ≤ flowTime L β → flowTime L β ≤ T →
        ∀ (Λ : ℝ) (φ : ℕ → ℝ≥0∞), 1 ≤ Λ → (∀ N, φ N ≤ 1) →
        let ξ := corrLength L β
        let ζ := zetaReal L β
        let ySq (v : Site) := ‖latticeEuclid v‖ ^ 2 / ξ ^ 2
        let cap (_ : Finset Site) (u v : Site) := Real.toNNReal (min (ySq (v - u)) Λ / Λ)
        let mark (A : Finset Site) := (∑ u ∈ A, ∑ v ∈ A, (cap A u v : ℝ)) / ζ ^ 2
        let shape (A : Finset Site) :=
          (∑ u ∈ A, ∑ v ∈ A, ySq (v - u)) / (A.card : ℝ) ^ 2
        let tail (v : Site) := ENNReal.ofReal ((1 + ‖latticeEuclid v‖ / ξ) ^ (2 * (J + 1)))
        let capClosure := F18.seedClockSum L β fun U _ b c N =>
          let weight := ∑' x : {x : Site // x ∉ U}, ∑' y : {y : Site // y ∉ U},
            ENNReal.ofReal (interaction L (x.val - b) * interaction L (y.val - c)) *
              (∫⁻ ω in {ω | y.val ∈ clusterOff U ω x},
                finLift (fun A : Finset Site => ∑ u ∈ A, ∑ v ∈ A, (cap A u v : ℝ≥0∞))
                  (clusterOff U ω x) ∂percolationMeasure L β)
          (weight * ENNReal.ofReal ((cycleUnitU L β 2)⁻¹)) • Measure.dirac N
        let μ := clockLabelledMeasure L β
        0 < ξ ∧ 0 < ζ ∧ 0 < cycleUnitU L β 2 ∧
        (∀ A u v, cap A u v ≤ 1) ∧
        (∀ (A B : Finset Site) (u v : Site), A ⊆ B → u ∈ A → v ∈ A → cap A u v ≤ cap B u v) ∧
        (∀ A : Finset Site, A.Nonempty → let Z := normalizedVolume L β A
          0 ≤ mark A ∧ mark A ≤ Z ^ 2 ∧ Λ * mark A ≤ Z ^ 2 * shape A) ∧
        (∀ (U : Finset Site) (x x' y y' : Site), x ∉ U → y ∉ U →
          vertexDeficit L β U x x' y y' ≤ (percolationMeasure L β
            {cfg | x' ∈ clusterOff U cfg x ∧ y' ∈ clusterOff U cfg y ∧
              y ∈ clusterOff U cfg x}).toReal) ∧
        (∫⁻ p, tail (p.2.2.2 - p.2.2.1) ∂μ) < ⊤ ∧
        (∫⁻ p, ENNReal.ofReal (ySq (p.2.2.2 - p.2.2.1)) * φ p.2.1 ∂μ) /
            ENNReal.ofReal (cycleUnitU L β 2) ≤
          ENNReal.ofReal Λ * (∫⁻ N, φ N ∂capClosure) +
            ENNReal.ofReal ((Λ ^ J)⁻¹) * (∫⁻ p, tail (p.2.2.2 - p.2.2.1) ∂μ) /
              ENNReal.ofReal (cycleUnitU L β 2) := by
  exact clock_exterior_displacement_cap_and_tail_of_inputs
    h_clock_labelled_displacement_polynomial_moment J δ M_B c₀ K K' hc₀ hc₀₁

end Z6
