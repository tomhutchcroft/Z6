module

public import Mathlib
public import Z6.Defs.Sec3
public import Z6.Defs.Frontier
public import Z6.Foundations.EntryParameters
public import Z6.Foundations.RootedLaw
public import Z6.Proofs.PairContactInterpolationBounds
public import Z6.Assembly.StoppedNormalizedVolumeMoments
public import Z6.Assembly.StoppedScaleWindow
public import Z6.Proofs.PairNormalizedContactMomentAlt
public import Z6.Assembly.MomentGenerator

/-! # Assembly of the pair contact interpolation bounds -/

public section

open MeasureTheory UnitAddTorus
open scoped NNReal ENNReal ComplexConjugate

namespace Z6

/-- The truncation exponent `a` is any positive real, and `N` is a natural moment order. The third
constant is uniform in `a`. Each constant is indexed only by its displayed orders or tolerance,
before the range threshold is chosen. -/
theorem pair_contact_interpolation_bounds
    (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (hδ : δ ≤ 1e-8) (hc₀ : 0 < c₀) (hc₀₁ : c₀ ≤ 1) :
    ∃ (C₁ C₂ : ℕ → ℝ → ℝ) (C₃ : ℕ → ℕ → ℝ),
      ∀ (j r N : ℕ), 1 ≤ j → ∀ ε : ℝ, 0 < ε →
      ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → ∀ T : ℝ,
        EntryHistory L δ M c₀ K K' T →
        ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L → entryS0 L ≤ flowTime L β →
          flowTime L β ≤ T →
          let G := flowG L β
          let χ := chiReal L β
          let pair (F : Set (Fin 6 → ℤ) → Set (Fin 6 → ℤ) → ℝ≥0∞) : ℝ≥0∞ :=
            rootBracket L β (fun ω A =>
              ∑' C : {C : Set (Fin 6 → ℤ) // C ∈ clusters ω ∧ C ≠ A},
                (A.encard : ℝ≥0∞) * ((C : Set (Fin 6 → ℤ)).encard : ℝ≥0∞) *
                  mergeRate L A C * F A C) / ENNReal.ofReal (G * χ ^ 2)
          let Y (A C : Set (Fin 6 → ℤ)) := mergeRate L A C / ENNReal.ofReal (G * χ)
          let Z (A : Set (Fin 6 → ℤ)) := (A.encard : ℝ≥0∞) / ENNReal.ofReal (zetaReal L β)
          let d := flowLambda L β
          pair (fun A C => Y A C ^ j) ≤ ENNReal.ofReal (C₁ j ε * d ^ (1 - ε)) ∧
            pair (fun A C => Y A C * Z A ^ r) ≤ ENNReal.ofReal (C₂ r ε * d ^ (1 - ε)) ∧
            ∀ a : ℝ, 0 < a →
              pair (fun A C => if ENNReal.ofReal (d ^ (-a)) < max (Z A) (Z C) then
                Y A C ^ j else 0) ≤ ENNReal.ofReal (C₃ j N * d ^ (a * N)) := by
  exact pair_contact_interpolation_bounds_of_inputs
    (fun n δ M c₀ K K' hc₀ hc₀1 =>
      stopped_normalized_volume_moments n δ M c₀ K K' hc₀ hc₀1)
    (fun W a hW ha δ M c₀ K K' hc₀ hc₀1 =>
      stopped_scale_window W a hW ha δ M c₀ K K' hc₀ hc₀1)
    (fun j hj δ M c₀ K K' hδ hc₀ hc₀₁ =>
      pair_normalized_contact_moment j hj δ M c₀ K K' hδ hc₀ hc₀₁)
    (fun _L hL _β hβ => moment_generator hL hβ)
    δ M c₀ K K' hδ hc₀ hc₀₁

end Z6
