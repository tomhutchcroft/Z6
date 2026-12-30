module

public import Mathlib
public import Z6.Defs.Sec6
public import Z6.Defs.Frontier
public import Z6.Foundations.EntryParameters
public import Z6.Proofs.LargeContactLowFrequencyCap
public import Z6.Assembly.ScaleExponentLowerBound

open MeasureTheory UnitAddTorus Filter
open Classical
open scoped NNReal ENNReal Topology ComplexConjugate

/-! # Low-frequency cap for independent large contacts -/

public section

namespace Z6

theorem large_contact_low_frequency_cap (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (hδ : δ ≤ 1e-8) (hc₀ : 0 < c₀) (hc₀₁ : c₀ ≤ 1) :
    ∃ C C' : ℝ, 0 < C ∧ 0 < C' ∧ ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → ∀ T : ℝ,
      EntryHistory L δ M c₀ K K' T →
      ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L → entryS0 L ≤ flowTime L β →
        flowTime L β ≤ T →
        let G := flowG L β
        let χ := chiReal L β
        let d := flowLambda L β
        let ξ := corrLength L β
        let ζ := zetaReal L β
        let R := d ^ (-(1/12) : ℝ)
        let ℓ := Real.sqrt G * d ^ (1/40 : ℝ)
        ∀ A B : Finset (Fin 6 → ℤ), (A.card : ℝ) ≤ ζ * d ^ (-(1/100) : ℝ) →
          (B.card : ℝ) ≤ ζ * d ^ (-(1/100) : ℝ) →
          let W (x : Fin 6 → ℤ) := (mergeRate L A (B.image (· + x))).toReal
          let fourierW (θ : UnitAddTorus (Fin 6)) := ∑' z, (W z : ℂ) * mFourier z θ
          (∀ θ, Summable (fun z => (W z : ℂ) * mFourier z θ)) ∧
          ∀ x : Fin 6 → ℤ,
            let ball := {θ : UnitAddTorus (Fin 6) | torusFreqNorm θ * ξ ≤ R}
            let low := ∫ θ in ball, fourierW θ * conj (mFourier x θ)
            IntegrableOn (fun θ => fourierW θ * conj (mFourier x θ)) ball ∧
            ‖low‖ ≤ C * A.card * B.card * R ^ 6 / ξ ^ 6 ∧
            C * A.card * B.card * R ^ 6 / ξ ^ 6 ≤ C' * χ * d ^ (1/2 - 1/50 : ℝ) ∧
            C' * χ * d ^ (1/2 - 1/50 : ℝ) < ℓ * G * χ / 2 ∧
            (if ℓ * G * χ < W x then W x else 0) ≤
              4 * ‖(W x : ℂ) - low‖ ^ 2 / (ℓ * G * χ) := by
  exact large_contact_low_frequency_cap_of_inputs
    (fun δ M c₀ K K' hc₀ hc₀₁ hδ =>
      scale_exponent_lower_bound δ M c₀ K K' hc₀ hc₀₁ hδ)
    δ M c₀ K K' hδ hc₀ hc₀₁

end Z6
