module

public import Mathlib
public import Z6.Defs.Sec3
public import Z6.Defs.Frontier
public import Z6.Foundations.EntryParameters
public import Z6.Foundations.RootedLaw
public import Z6.Proofs.CommonBoundaryShellContactRateComparison
public import Z6.Assembly.FutureVolumeExteriorFormula
public import Z6.Assembly.FutureVolumeTransport
public import Z6.Assembly.BetaDifferenceOnCommonBoundaryWindow
public import Z6.Assembly.StoppedScaleWindow

/-! # Assembly of the common-boundary shell contact-rate comparison -/

public section

open MeasureTheory UnitAddTorus Filter Set
open Classical
open scoped NNReal ENNReal Topology ComplexConjugate

namespace Z6

/-- The quotient `c₀` is continued by its value one at rate zero. The dyadic fraction and its double
determine the two earlier intensities. -/
theorem common_boundary_shell_contact_rate_comparison
    (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (hδ : δ ≤ 1e-8) (hc₀ : 0 < c₀) (hc₀₁ : c₀ ≤ 1) :
    ∃ C₁ : ℝ, ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → ∀ T : ℝ,
      EntryHistory L δ M c₀ K K' T →
      ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L → entryS0 L ≤ flowTime L β →
        flowTime L β ≤ T →
        let G := flowG L β
        let x := chiReal L β
        let d := flowLambda L β
        let D := attachRate L β 1
        let Y (C : Finset (Fin 6 → ℤ)) (A : Set (Fin 6 → ℤ)) :=
          mergeRate L C A / ENNReal.ofReal (G * x)
        let H (I : Set ℝ≥0∞) (C : Finset (Fin 6 → ℤ)) :=
          (∫⁻ ω, ∑' A : clustersOff C ω,
            if Y C A ∈ I then ((A : Set (Fin 6 → ℤ)).encard : ℝ≥0∞) * mergeRate L C A else 0
            ∂percolationMeasure L β) / ENNReal.ofReal (G * x * C.card)
        let R (r : ℝ) := (G * x * r) ^ 2
        let rstar := d ^ (3 / 5 : ℝ)
        let r (j : ℕ) := (2 : ℝ)⁻¹ ^ j / 8
        let c₀fun (u : ℝ) := if u = 0 then 1 else (1 - Real.exp (-u)) / u
        let S (b : ℝ≥0) (C : Finset (Fin 6 → ℤ)) :=
          (∫⁻ ω, ∑' A : clustersOff C ω,
            ((A : Set (Fin 6 → ℤ)).encard : ℝ≥0∞) * mergeRate L C A *
              ENNReal.ofReal (c₀fun (((β : ℝ) - (b : ℝ)) * (mergeRate L C A).toReal))
            ∂percolationMeasure L β) / ENNReal.ofReal (G * x * C.card)
        ∀ j : ℕ, rstar ≤ r j →
        let ρ := r j
        ∀ β₁ β₂ : ℝ≥0,
          (β₁ : ℝ≥0∞) < criticalIntensity L → (β₂ : ℝ≥0∞) < criticalIntensity L →
          entryS0 L / 2 ≤ flowTime L β₁ → entryS0 L / 2 ≤ flowTime L β₂ →
          chiReal L β₁ = ρ * x → chiReal L β₂ = 2 * ρ * x →
          ∀ (C : Finset (Fin 6 → ℤ)), C.Nonempty → R ρ / 4 < (C.card : ℝ) → (C.card : ℝ) ≤ R ρ →
          let v₁ := (β : ℝ) - (β₁ : ℝ)
          let v₂ := (β : ℝ) - (β₂ : ℝ)
          let k₁ := v₁ * G * ρ * x
          let k₂ := v₂ * G * (2 * ρ) * x
          let S₁ := (S β₁ C).toReal
          let S₂ := (S β₂ C).toReal
          S β₁ C < ⊤ ∧ S β₂ C < ⊤ ∧
          seedSpatialMoment L β₁ β 0 C = ENNReal.ofReal (ρ + k₁ * S₁) ∧
          seedSpatialMoment L β₂ β 0 C = ENNReal.ofReal (2 * ρ + k₂ * S₂) ∧
          0 ≤ S₁ ∧ S₁ ≤ S₂ ∧ S₂ ≤ D C ∧
          1 / 2 ≤ k₁ ∧ 1 / 2 ≤ k₂ ∧
          |1 - ρ - k₁| ≤ C₁ * d * Real.log (1 / ρ) ∧
          |1 - 2 * ρ - k₂| ≤ C₁ * d * Real.log (1 / ρ) ∧
          (∀ y : ℝ, ρ < y → 1 / 5 ≤ 1 - c₀fun (v₁ * G * x * y)) ∧
          ∀ ℓ : ℝ, 0 < ℓ → ℓ ≤ ρ →
            (∀ y : ℝ, ℓ < y → y ≤ ρ →
              ℓ / (4 * ρ) ≤ v₁ * G * x * y - v₂ * G * x * y ∧
              v₁ * G * x * y ≤ 1 ∧ v₂ * G * x * y ≤ 1 ∧
              ℓ / (8 * Real.exp 1 * ρ) ≤ c₀fun (v₂ * G * x * y) - c₀fun (v₁ * G * x * y)) ∧
            H (Set.Ioi (ENNReal.ofReal ℓ)) C ≤
              ENNReal.ofReal (8 * Real.exp 1 * (ρ / ℓ) * (S₂ - S₁) + 5 * (D C - S₁)) ∧
            H (Set.Ioi (ENNReal.ofReal ℓ)) C ^ 2 ≤
              ENNReal.ofReal (C₁ * (ρ / ℓ) ^ 2 * ((S₁ - 1) ^ 2 + (S₂ - 1) ^ 2) +
                C₁ * (D C - 1) ^ 2) := by
  exact common_boundary_shell_contact_rate_comparison_of_inputs
    (fun L hL _ _ hst hβt A hA => future_volume_exterior_formula hL hst hβt A hA)
    (fun κ hκ => future_volume_transport κ hκ)
    (fun A hA δ M c₀ K K' hδ hc₀ hc₀₁ =>
      beta_difference_on_common_boundary_window A hA δ M c₀ K K' hδ hc₀ hc₀₁)
    (fun W a hW ha δ M c₀ K K' hc₀ hc₀1 => stopped_scale_window W a hW ha δ M c₀ K K' hc₀ hc₀1)
    δ M c₀ K K' hδ hc₀ hc₀₁

end Z6
