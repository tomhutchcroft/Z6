module

public import Mathlib
public import Z6.Defs.Sec3
public import Z6.Defs.Frontier
public import Z6.Foundations.EntryParameters
public import Z6.Proofs.SeparatedTripleSourceFormula
import Z6.Proofs.SeparatedTripleContactInitialValue
import Z6.Assembly.SeparatedTripleTransportParameters

/-! # Assembly of the separated triple source formula -/

public section

open MeasureTheory UnitAddTorus Filter
open Classical
open scoped NNReal ENNReal Topology ComplexConjugate

namespace Z6

theorem separated_triple_source_formula {L : ℕ} (hL : 1 ≤ L) {β : ℝ≥0} (hβ : (β : ℝ≥0∞) < criticalIntensity L) :
        let d := flowLambda L β
        let κ : ℝ := 11/5000
        let ι₀ : ℝ := 1/100000
        let κM := 4 * κ + 3 * ι₀
        let x := chiReal L β
        let y := x * d ^ (2 * κ)
        let M₀ := zetaReal L β * d ^ κM
        let n (b : ℝ≥0) := flowG L b * chiReal L b /
          (entryJ L / (Real.exp ((b : ℝ) * entryJ L) - 1))
        let mS (b : ℝ≥0) := ⌈n b * d ^ (23/1000 : ℝ)⌉₊
        let RS (b : ℝ≥0) := zetaReal L b * d ^ (2 * (23/1000 : ℝ) + 2 * ι₀)
        let I_J (b : ℝ≥0) := ∫⁻ θ : UnitAddTorus (Fin 6),
          (‖∑' z, (interaction L z : ℂ) * mFourier z θ‖₊ : ℝ≥0∞) ^ 2 *
            ENNReal.ofReal ((markedKernelHat L b θ).re ^ 2) ∂nuMeasure L b
        let pairYZ (b : ℝ≥0) :=
          rootBracket L b (fun ω A =>
            ∑' B : {B : Set (Fin 6 → ℤ) // B ∈ clusters ω ∧ B ≠ A},
              (A.encard : ℝ≥0∞) * ((B : Set (Fin 6 → ℤ)).encard : ℝ≥0∞) * mergeRate L A B *
                (mergeRate L A B / ENNReal.ofReal (flowG L b * chiReal L b) *
                  (((B : Set (Fin 6 → ℤ)).encard : ℝ≥0∞) / ENNReal.ofReal (zetaReal L b)))) /
            ENNReal.ofReal (flowG L b * chiReal L b ^ 2)
        let U (b : ℝ≥0) := ENNReal.ofReal (24 * n b * M₀ /
          (continuumC4 * mS b * zetaReal L b) * (zetaReal L b / RS b) ^ 2 *
          flowLambda L b / flowG L b ^ 3) * pairYZ b * I_J b
        ∀ b : ℝ≥0, b ≤ β → y ≤ chiReal L b →
          Integrable (fun θ => (markedKernelHat L b θ).re ^ 2) (nuMeasure L b) ∧
          I_J b ≤ ENNReal.ofReal (markedSquareIntegral L b) ∧
          U b = ENNReal.ofReal (24 * n b * M₀ * (zetaReal L b / RS b) ^ 2 * flowLambda L b /
            (continuumC4 * mS b * zetaReal L b * flowG L b ^ 3)) * pairYZ b * I_J b := by
  exact separated_triple_source_formula_of_inputs
    separated_triple_contact_initial_value separated_triple_transport_parameters hL hβ

end Z6
