module

public import Mathlib
public import Z6.Defs.Sec3
public import Z6.Defs.Frontier
public import Z6.Foundations.EntryParameters
public import Z6.Assembly.MomentGenerator
public import Z6.Assembly.StoppedNormalizedVolumeMoments
public import Z6.Assembly.StoppedScaleWindow
public import Z6.Proofs.PairContactInterpolationBounds
public import Z6.Proofs.PairNormalizedContactMomentAlt
public import Z6.Proofs.SeparatedTripleContactInitialValue
public import Z6.Proofs.TripleContactRemovePoissonCap

/-! # Plain assembly of triple-contact Poisson-cap removal -/

public section

open MeasureTheory
open scoped NNReal ENNReal

namespace Z6

set_option linter.unusedVariables false in
theorem triple_contact_remove_poisson_cap (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (hδ : δ ≤ 1e-8) (hc₀ : 0 < c₀) (hc₀₁ : c₀ ≤ 1) :
    ∃ C : ℝ, 0 < C ∧ ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → ∀ T : ℝ,
      EntryHistory L δ M c₀ K K' T →
      ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L → entryS0 L ≤ flowTime L β →
        flowTime L β ≤ T →
        let d := flowLambda L β
        let κ : ℝ := 11/5000
        let ι₀ : ℝ := 1/100000
        let κM := 4 * κ + 3 * ι₀
        let x := chiReal L β
        let y := x * d ^ (2 * κ)
        let M₀ := zetaReal L β * d ^ κM
        ∀ βy : ℝ≥0, βy ≤ β → chiReal L βy = y →
          let joint (b : ℝ≥0) := (percolationMeasure L βy).prod (percolationMeasure L (b - βy))
          let late (p : (Bond → Bool) × (Bond → Bool)) := fun e => p.1 e || p.2 e
          let triples (ω : Bond → Bool) (A B : Set (Fin 6 → ℤ)) : ℝ≥0∞ :=
            ∑' u : Fin 3 → A, ∑' v : Fin 3 → B,
              if Function.Injective (fun i => cluster ω (u i)) ∧
                  Function.Injective (fun i => cluster ω (v i)) then
                ∏ i, ENNReal.ofReal (interaction L ((v i).1 - (u i).1)) else 0
          let count (b : ℝ≥0) (F : (Bond → Bool) → Set (Fin 6 → ℤ) → Set (Fin 6 → ℤ) → ℝ≥0∞) :=
            (∫⁻ p, let A := cluster (late p) 0
                   (∑' B : {B : Set (Fin 6 → ℤ) // B ∈ clusters (late p) ∧ B ≠ A},
                     F p.1 A B) / (A.encard : ℝ≥0∞) ∂joint b) /
              ENNReal.ofReal (flowG L b ^ 3 * chiReal L b ^ 4)
          let cap (a : ℝ) := ENNReal.ofReal (M₀ * (1 - Real.exp (-a / M₀)))
          let h (b : ℝ≥0) := count b (fun ω A B =>
            cap (A.encard : ℝ≥0∞).toReal * cap (B.encard : ℝ≥0∞).toReal * triples ω A B)
          let separated (b : ℝ≥0) := count b (fun ω A B =>
            (A.encard : ℝ≥0∞) * (B.encard : ℝ≥0∞) * triples ω A B)
          let total (b : ℝ≥0) := count b (fun _ A B =>
            (A.encard : ℝ≥0∞) * (B.encard : ℝ≥0∞) * (mergeRate L A B) ^ 3)
          let ns (b : ℝ≥0) := total b - separated b
          let ι₂ : ℝ := 3/2000
          (∀ a b : ℝ, 0 ≤ a → 0 ≤ b → a ≤ zetaReal L β * d ^ (-ι₂) →
            b ≤ zetaReal L β * d ^ (-ι₂) →
            ENNReal.ofReal (a*b) ≤ ENNReal.ofReal (4 * d ^ (-2*ι₂ - 2*κM)) * cap a * cap b) ∧
          total β ≤ ns β + ENNReal.ofReal (4 * d ^ (-2*ι₂ - 2*κM)) * h β +
            ENNReal.ofReal (C * d ^ (1.005 : ℝ)) := by
  exact Z6.triple_contact_remove_poisson_cap_of_inputs
    Z6.separated_triple_contact_initial_value
    (Z6.pair_contact_interpolation_bounds_of_inputs
      Z6.stopped_normalized_volume_moments
      Z6.stopped_scale_window
      Z6.pair_normalized_contact_moment
      (fun _ hL _ hβ => Z6.moment_generator hL hβ))
    δ M c₀ K K' hδ hc₀ hc₀₁

end Z6
