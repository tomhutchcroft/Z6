module

public import Mathlib
public import Z6.Defs.Sec5
public import Z6.Defs.Frontier
public import Z6.Foundations.EntryParameters
public import Z6.Proofs.RareShapeReturnReduction
public import Z6.Assembly.LastVisitPairDeletionBound
public import Z6.Proofs.RareShapeExitAndPairBoundsAlt

open MeasureTheory UnitAddTorus Filter
open Classical
open scoped NNReal ENNReal Topology ComplexConjugate

/-! # Rare-shape return reduction -/

public section

namespace Z6

theorem rare_shape_return_reduction (C₀ : ℝ) (hC₀ : 0 < C₀)
    (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (hδ : δ ≤ 1e-8) (hc₀ : 0 < c₀) (hc₀₁ : c₀ ≤ 1) :
    ∃ C : ℝ, 0 < C ∧ ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → ∀ T : ℝ,
      EntryHistory L δ M c₀ K K' T →
      ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L → entryS0 L ≤ flowTime L β →
        flowTime L β ≤ T →
        let G := flowG L β
        let χ := chiReal L β
        let d := flowLambda L β
        let pair (F : Set (Fin 6 → ℤ) → Set (Fin 6 → ℤ) → ℝ≥0∞) : ℝ≥0∞ :=
          rootBracket L β (fun ω A =>
            ∑' C : {C : Set (Fin 6 → ℤ) // C ∈ clusters ω ∧ C ≠ A},
              (A.encard : ℝ≥0∞) * ((C : Set (Fin 6 → ℤ)).encard : ℝ≥0∞) *
                mergeRate L A C * F A C) / ENNReal.ofReal (G * χ ^ 2)
        let lossAC (m : ℕ) (A C : Set (Fin 6 → ℤ)) :=
          finLift (fun a => finLift (fun c => ENNReal.ofReal (contactLoss L β m a c)) C) A
        let V := flowV L β
        let rowNorm (g : (Fin 6 → ℤ) → ℝ≥0∞) (m : ℝ) :=
          (∫⁻ p, (explorationRateNorm L β β g p.1 p.2) ^ m ∂rootedLaw L β) ^ (1 / m)
        let Jμ (x : Fin 6 → ℤ) := ∑' z, ENNReal.ofReal (interaction L z) *
          ENNReal.ofReal (normalizedTwoPoint L β (x - z))
        ∀ f : Set (Fin 6 → ℤ) → ℝ≥0∞,
          (∀ (x : Fin 6 → ℤ) A, f ((· + x) '' A) = f A) →
          (∀ A, f A ≤ ENNReal.ofReal (C₀ / G)) →
          volumeBiased L β (fun A => f A ^ 2) ≤ ENNReal.ofReal d →
          let F (A : Set (Fin 6 → ℤ)) := if ENNReal.ofReal (d ^ (1/155 : ℝ)) < f A then f A else 0
          rowNorm Jμ 100000 < ⊤ ∧ pair (fun A B => F B * lossAC 1 A B) ≤
            ENNReal.ofReal (C * d ^ (2 - 1/155 - 3/100000 : ℝ) / (G * V ^ 2)) *
              rowNorm Jμ 100000 := by
  exact rare_shape_return_reduction_of_inputs
    last_visit_pair_deletion_bound rare_shape_exit_and_pair_bounds
    C₀ hC₀ δ M c₀ K K' hδ hc₀ hc₀₁

end Z6
