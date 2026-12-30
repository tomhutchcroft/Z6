module

public import Mathlib
public import Z6.Defs.Sec3
public import Z6.Defs.Frontier
public import Z6.Foundations.EntryParameters
public import Z6.Proofs.NormalizedRemovalMomentHolderBound
public import Z6.Assembly.NormalizedRemovalHighMoments
public import Z6.Assembly.StoppedScaleWindow
public import Z6.Assembly.ScaleExponentLowerBound

/-! # Assembly of the normalized removal moment Holder bound -/

public section

open MeasureTheory UnitAddTorus
open scoped NNReal ENNReal ComplexConjugate

namespace Z6

set_option linter.unusedVariables false in
/-- `H q` and `C q` are the moments already divided by `G²χ³`. The double contact retains the pair of
endpoints on the exposed side, with its volume vertex integrated out. -/
theorem normalized_removal_moment_holder_bound (q ν₀ : ℝ) (hq : 0 ≤ q) (hν : 0 < ν₀) (J : ℕ) (hJ : q < (J : ℝ))
    (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (hδ : δ ≤ 1e-8) (hc₀ : 0 < c₀) (hc₀₁ : c₀ ≤ 1)
    (horder : (1 + 2 * (2 / 7 + 8 * δ)) * q / ν₀ ≤ (J : ℝ)) :
    ∃ C₁ C₂ : ℝ, ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → ∀ T : ℝ,
      EntryHistory L δ M c₀ K K' T →
      ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L → entryS0 L ≤ flowTime L β →
        flowTime L β ≤ T →
        let G := flowG L β
        let χ := chiReal L β
        let ν (j : ℕ)
            (F : (Bond → Bool) → Set (Fin 6 → ℤ) → (Fin (j + 1) → Fin 6 → ℤ) →
              (Fin 6 → ℤ) → ℝ≥0∞) : ℝ≥0∞ :=
          rootBracket L β (fun _ C => finLift (fun C : Finset (Fin 6 → ℤ) =>
            (C.card : ℝ≥0∞) * ∫⁻ ω,
              ∑' A : clustersOff C ω,
                ∑' u : Fin (j + 1) → (A : Set (Fin 6 → ℤ)),
                  (∏ i, ENNReal.ofReal (attachWeight L C (u i))) *
                    ∑' w : (A : Set (Fin 6 → ℤ)), F (closeAt C ω) A (fun i => (u i).1) w
              ∂percolationMeasure L β) C) /
            ENNReal.ofReal (G ^ (j + 1) * χ ^ (j + 2))
        let a := entryJ L / (Real.exp ((β : ℝ) * entryJ L) - 1)
        let nχ := G * χ / a
        let normalizer := ENNReal.ofReal (G ^ 2 * χ ^ 3)
        let H (q : ℝ) :=
          (∫⁻ ω, finLift (fun A : Finset (Fin 6 → ℤ) =>
            ∑ c ∈ A, ENNReal.ofReal ((pivotalDist ω 0 c : ℝ) / nχ) ^ q *
              ∑' (i : {i : Fin 6 → ℤ // i ∉ A}) (j : {j : Fin 6 → ℤ // j ∉ A}),
                ENNReal.ofReal (interaction L i * interaction L ((j : Fin 6 → ℤ) - c) *
                  offDeficit L β A 1 1 i j)) (cluster ω 0) ∂percolationMeasure L β) / normalizer
        let C (q : ℝ) :=
          ν 1 (fun ω _ u _ => ENNReal.ofReal ((pivotalDist ω (u 0) (u 1) : ℝ) / nχ) ^ q)
        let d := flowLambda L β
        let bound := ENNReal.ofReal (C₁ * d ^ (1 - q / J) * G ^ (-(2 * q / J)))
        H 0 ≤ ENNReal.ofReal (3 * d) ∧ C 0 ≤ ENNReal.ofReal (6 * d) ∧
          H q ≤ bound ∧ C q ≤ bound ∧ bound ≤ ENNReal.ofReal (C₂ * d ^ (1 - ν₀)) := by
  exact normalized_removal_moment_holder_bound_of_inputs normalized_removal_high_moments
    stopped_scale_window scale_exponent_lower_bound q ν₀ hq hν J hJ δ M c₀ K K' hδ hc₀ hc₀₁ horder

end Z6
