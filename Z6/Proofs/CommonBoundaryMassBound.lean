module

public import Mathlib
public import Z6.Defs.Frontier
public import Z6.Defs.Sec3
public import Z6.Foundations.EntryParameters
public import Z6.Defs.Entry

/-!
# Common-boundary mass bound

The dyadic shell closure includes the bounds for both extreme cluster sizes in its estimate of the
total mass.
-/

public section

open Classical
open MeasureTheory UnitAddTorus Filter Set
open scoped NNReal ENNReal Topology ComplexConjugate

namespace Z6

set_option linter.unusedVariables false in
theorem common_boundary_mass_bound_of_inputs
    (h_common_boundary_small_middle_mass :
      ∀ (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (hδ : δ ≤ 1e-8) (hc₀ : 0 < c₀) (hc₀₁ : c₀ ≤ 1),
        ∃ C₁ : ℝ, ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → ∀ T : ℝ,
          EntryHistory L δ M c₀ K K' T →
          ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L → entryS0 L ≤ flowTime L β →
            flowTime L β ≤ T →
            let G := flowG L β
            let x := chiReal L β
            let d := flowLambda L β
            let R (r : ℝ) := (G * x * r) ^ 2
            let rstar := d ^ (3 / 5 : ℝ)
            volumeBiased L β (fun C =>
                if (C.encard : ℝ≥0∞) ≤ ENNReal.ofReal (R rstar) then 1 else 0) ≤
              ENNReal.ofReal (C₁ * rstar))
    (h_common_boundary_large_middle_mass :
      ∀ (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (hδ : δ ≤ 1e-8) (hc₀ : 0 < c₀) (hc₀₁ : c₀ ≤ 1),
        ∃ C₁ : ℝ, ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → ∀ T : ℝ,
          EntryHistory L δ M c₀ K K' T →
          ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L → entryS0 L ≤ flowTime L β →
            flowTime L β ≤ T →
            let G := flowG L β
            let x := chiReal L β
            let μ := boundaryMeasure L β
            let D := attachRate L β 1
            let p₂ := lossP L β / ENNReal.ofReal (G ^ 2 * x ^ 3)
            let Y (C : Finset (Fin 6 → ℤ)) (A : Set (Fin 6 → ℤ)) :=
              mergeRate L C A / ENNReal.ofReal (G * x)
            let P (q : Finset (Fin 6 → ℤ) × Set (Fin 6 → ℤ) × Set (Fin 6 → ℤ)) :=
              ENNReal.ofReal (1 - Real.exp (-((β : ℝ) *
                (mergeRate L q.1 (q.2.1 ∩ q.2.2)).toReal)))
            let H (I : Set ℝ≥0∞) (C : Finset (Fin 6 → ℤ)) :=
              (∫⁻ ω, ∑' A : clustersOff C ω,
                if Y C A ∈ I then ((A : Set (Fin 6 → ℤ)).encard : ℝ≥0∞) * mergeRate L C A else 0
                ∂percolationMeasure L β) / ENNReal.ofReal (G * x * C.card)
            let R (r : ℝ) := (G * x * r) ^ 2
            let high := volumeBiased L β (finLift (H (Set.Ioi 1)))
            let E := {q : Finset (Fin 6 → ℤ) × Set (Fin 6 → ℤ) × Set (Fin 6 → ℤ) |
              R (1 / 8) < (q.1.card : ℝ) ∧ D q.1 ≤ 2}
            (∫⁻ q in {q ∈ E | 1 < Y q.1 q.2.1 ∧ 1 < Y q.1 q.2.2}, P q ∂μ) ≤ 2 * high ∧
            2 * high ≤ 2 * p₂ ∧
            (∫⁻ q in {q ∈ E | Y q.1 q.2.1 ≤ 1 ∨ Y q.1 q.2.2 ≤ 1}, P q ∂μ) ≤
                ENNReal.ofReal (C₁ / G) * p₂ ∧
            (∫⁻ q in E, P q ∂μ) ≤ 2 * high + ENNReal.ofReal (C₁ / G) * p₂)
    (h_common_boundary_dyadic_shell_sum :
      ∀ (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (hδ : δ ≤ 1e-8) (hc₀ : 0 < c₀) (hc₀₁ : c₀ ≤ 1),
        ∃ C₁ C₂ : ℝ, ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → ∀ T : ℝ,
          EntryHistory L δ M c₀ K K' T →
          ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L → entryS0 L ≤ flowTime L β →
            flowTime L β ≤ T →
            let G := flowG L β
            let x := chiReal L β
            let d := flowLambda L β
            let μ := boundaryMeasure L β
            let p₂ := lossP L β / ENNReal.ofReal (G ^ 2 * x ^ 3)
            let P (q : Finset (Fin 6 → ℤ) × Set (Fin 6 → ℤ) × Set (Fin 6 → ℤ)) :=
              ENNReal.ofReal (1 - Real.exp (-((β : ℝ) *
                (mergeRate L q.1 (q.2.1 ∩ q.2.2)).toReal)))
            let R (r : ℝ) := (G * x * r) ^ 2
            let rstar := d ^ (3 / 5 : ℝ)
            let r (j : ℕ) := (2 : ℝ)⁻¹ ^ j / 8
            let shellMass (ρ : ℝ) :=
              ∫⁻ q in {q | R ρ / 4 < (q.1.card : ℝ) ∧ (q.1.card : ℝ) ≤ R ρ}, P q ∂μ
            let ℓ₀ (ρ : ℝ) := G ^ (1 / 3 : ℝ) * ρ ^ (5 / 3 : ℝ)
            let logd := Real.log (1 / d)
            let tail := G ^ (-(2 / 3) : ℝ) * rstar ^ (-(1 / 3) : ℝ) *
              (d * logd ^ 2) ^ (399 / 400 : ℝ) * logd ^ 2
            let shellBound := ENNReal.ofReal C₁ * (eta1 L β * ENNReal.ofReal logd + ENNReal.ofReal tail)
            let totalBound := ENNReal.ofReal C₁ *
              (ENNReal.ofReal (rstar + d / G) + eta1 L β * ENNReal.ofReal logd + ENNReal.ofReal tail)
            (∀ j : ℕ, rstar ≤ r j →
              0 < ℓ₀ (r j) ∧ ℓ₀ (r j) ≤ r j ∧
              ∀ ℓ : ℝ, 0 < ℓ → ℓ ≤ r j →
                shellMass (r j) ≤ ENNReal.ofReal C₁ *
                  (ENNReal.ofReal ((r j / ℓ) ^ 2 * r j *
                    (d * Real.log (2 / r j) ^ 2) ^ (399 / 400 : ℝ)) +
                      eta1 L β + ENNReal.ofReal (ℓ / (G * r j ^ 2)) * p₂)) ∧
            (∑' j : ℕ, if rstar ≤ r j then shellMass (r j) else 0) ≤ shellBound ∧
            boundaryMass L β ≤ totalBound ∧
            shellBound ≤ ENNReal.ofReal (C₂ * d ^ (3 / 5 : ℝ)) ∧
            totalBound ≤ ENNReal.ofReal (C₂ * d ^ (3 / 5 : ℝ)) ∧
            (3 / 5 : ℝ) < 399 / 400 - 1 / 5 - (2 / 3) * (2 / 7 + 8 * δ))
    (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (hδ : δ ≤ 1e-8) (hc₀ : 0 < c₀) (hc₀₁ : c₀ ≤ 1) :
    ∃ C₁ : ℝ, ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → ∀ T : ℝ,
      EntryHistory L δ M c₀ K K' T →
      ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L → entryS0 L ≤ flowTime L β →
        flowTime L β ≤ T →
        boundaryMass L β ≤ ENNReal.ofReal (C₁ * flowLambda L β ^ (3 / 5 : ℝ)) := by
  obtain ⟨_, C₂, L₀, hclosure⟩ := h_common_boundary_dyadic_shell_sum δ M c₀ K K' hδ hc₀ hc₀₁
  refine ⟨C₂, L₀, ?_⟩
  intro L hL T hhistory β hβ hentry htime
  obtain ⟨_, _, hmass, _, htotal, _⟩ := hclosure L hL T hhistory β hβ hentry htime
  exact hmass.trans htotal

end Z6
