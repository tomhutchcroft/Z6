module

public import Mathlib
public import Z6.Defs.Sec2
public import Z6.Defs.Frontier
public import Z6.External.Russo
public import Z6.Combinatorics.PivotalMonotone
public import Z6.Foundations.EntryParameters
public import Z6.Defs.Sec3
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.Defs.Sec5
public import Z6.Defs.Sec6
public import Z6.Foundations.SquareDiagram
import Z6.Proofs.DeletedTwoPointIntensityDerivativeOfInputsAux

/-!
# Deleted two-point intensity derivative from its inputs

Conditional on the box truncation and the uniform integrability of subcritical tails; the proof is
in the Aux file.
-/

public section

open MeasureTheory UnitAddTorus Filter Set
open scoped NNReal ENNReal Topology ComplexConjugate

namespace Z6

/-- At a positive subcritical intensity the real derivative is two-sided. The definition of `sigmaOff`
divides by Gχ². Variation of constants uses both the derivative identity and continuity of the
quotient at each point. -/
theorem deleted_two_point_intensity_derivative_of_inputs
    (h_box_truncation : ∀ (L : ℕ),
    let cfg : ℕ → (Bond → Bool) → Bond → Bool := fun n ω e =>
      open Classical in if ∀ a ∈ (e : Bond).1, ∀ i, |a i| ≤ (n : ℤ) then ω e else false
    (∀ (n R : ℕ) (x : Fin 6 → ℤ) (ω : Bond → Bool), (∀ i, |x i| + R + L ≤ (n : ℤ)) →
      ((∀ e : Bond, ω e = true → ∀ a ∈ e.1, ∀ b ∈ e.1, ∀ i, |a i - b i| ≤ (L : ℤ)) →
        ((∃ y ∈ cluster (cfg n ω) x, ∃ i, (R : ℤ) < |y i - x i|) ↔
          (∃ y ∈ cluster ω x, ∃ i, (R : ℤ) < |y i - x i|))) ∧
      ((∀ y ∈ cluster ω x, ∀ i, |y i - x i| ≤ (R : ℤ)) → cluster (cfg n ω) x = cluster ω x)) ∧
    (∀ R : ℕ, Tendsto (fun n : ℕ =>
        (((Finset.Icc (fun _ : Fin 6 => -(n : ℤ)) fun _ => (n : ℤ)).filter
            fun x => ¬ ∀ i, |x i| + R + L ≤ (n : ℤ)).card : ℝ) /
          ((Finset.Icc (fun _ : Fin 6 => -(n : ℤ)) fun _ => (n : ℤ)).card : ℝ))
        atTop (𝓝 0)) ∧
    (∀ β₂ : ℝ≥0, (β₂ : ℝ≥0∞) < criticalIntensity L → ∀ k : ℕ,
      Tendsto (fun R : ℕ => ⨆ (β : ℝ≥0) (_ : β ≤ β₂),
          ∫⁻ ω in {ω | ∃ y ∈ cluster ω 0, ∃ i, (R : ℤ) < |y i|},
            ((cluster ω 0).encard : ℝ≥0∞) ^ k ∂percolationMeasure L β)
        atTop (𝓝 0)))
    (h_subcritical_uniform_integrability :
      ∀ (L : ℕ) (_hL : 1 ≤ L) (β₂ : ℝ≥0)
        (_hβ₂ : (β₂ : ℝ≥0∞) < criticalIntensity L),
        (∃ c : ℝ, 0 < c ∧ ∃ C : ℝ, ∀ β : ℝ≥0, β ≤ β₂ →
          susceptibility L β ≤ ENNReal.ofReal C ∧
          (∀ n : ℕ, percolationMeasure L β {ω | (n : ℕ∞) ≤ (cluster ω 0).encard} ≤
            ENNReal.ofReal (C * Real.exp (-(c * n)))) ∧
          (∀ n : ℕ, percolationMeasure L β {ω | ∃ y ∈ cluster ω 0, (n : ℝ) ≤ ‖y‖} ≤
            ENNReal.ofReal (C * Real.exp (-(c * n))))) ∧
        (∀ k : ℕ, Tendsto (fun M : ℕ => ⨆ (β : ℝ≥0) (_ : β ≤ β₂),
            ∫⁻ ω in {ω | (M : ℝ≥0∞) ≤ ((cluster ω 0).encard : ℝ≥0∞) ^ k},
              ((cluster ω 0).encard : ℝ≥0∞) ^ k ∂percolationMeasure L β) atTop (𝓝 0)) ∧
        (∀ k : ℕ, Tendsto (fun M : ℕ => ⨆ (β : ℝ≥0) (_ : β ≤ β₂),
            ∫⁻ ω in {ω | (M : ℝ≥0∞) ≤
                ∑' x : cluster ω 0, ENNReal.ofReal (‖latticeEuclid x‖ ^ k)},
              ∑' x : cluster ω 0, ENNReal.ofReal (‖latticeEuclid x‖ ^ k)
              ∂percolationMeasure L β) atTop (𝓝 0)))
    {L : ℕ} (hL : 1 ≤ L) {β : ℝ≥0} (hβ0 : 0 < β)
    (hβ : (β : ℝ≥0∞) < criticalIntensity L) (U : Finset (Fin 6 → ℤ)) (u v : Fin 6 → ℤ) :
    HasDerivAt (fun b : ℝ => (twoPointOff L b.toNNReal U u v).toReal)
      (sigmaOff L β U u v * (flowG L β * chiReal L β ^ 2)) (β : ℝ) ∧
    ContinuousAt (fun b : ℝ => sigmaOff L b U u v) (β : ℝ) :=
  Auxiliary2420.hasDerivAt_and_continuousAt h_box_truncation h_subcritical_uniform_integrability hL hβ0 hβ
    U u v

end Z6
