module

public import Mathlib
public import Z6.Defs.Sec3
public import Z6.Defs.Frontier
public import Z6.Foundations.EntryParameters
public import Z6.Proofs.EarlierClusterAttachmentException
public import Z6.Proofs.ShellSeedGrowthLowerBoundAlt
public import Z6.Assembly.StoppedNormalizedVolumeMoments

/-! # Assembly of the earlier cluster attachment exception -/

public section

open MeasureTheory UnitAddTorus
open scoped NNReal ENNReal ComplexConjugate

namespace Z6

set_option linter.unusedVariables false in
/-- The earlier law tests the terminal row and terminal volume scale on its own cluster. -/
theorem earlier_cluster_attachment_exception (ε : ℝ) (hε : 0 < ε) (hε₁ : ε ≤ 1 / 10) (j : ℕ) (hj : 1 ≤ j)
    (δ M c₀ : ℝ) (K K' : ℕ → ℝ)
    (hc₀ : 0 < c₀) (hc₀₁ : c₀ ≤ 1) (hδ : δ ≤ 1e-8) :
    ∃ C > (0 : ℝ), ∃ L₀ : ℕ,
      ∀ L : ℕ, L₀ ≤ L → ∀ T : ℝ, EntryHistory L δ M c₀ K K' T →
        ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
          entryS0 L ≤ flowTime L β → flowTime L β ≤ T →
          let Site := Fin 6 → ℤ
          let G := flowG L β
          let χ := chiReal L β
          let ζ := zetaReal L β
          let lam := flowLambda L β
          let Y (A C : Set Site) := mergeRate L A C / ENNReal.ofReal (G * χ)
          let Z (A : Set Site) := (A.encard : ℝ≥0∞) / ENNReal.ofReal ζ
          let R (A : Finset Site) (f : Set Site → ℝ≥0∞) : ℝ≥0∞ :=
            (∫⁻ ω, ∑' C : clustersOff A ω, ((C : Set Site).encard : ℝ≥0∞) *
                mergeRate L A C * f C ∂percolationMeasure L β) /
              ENNReal.ofReal (G * χ * A.card)
          ∀ m : ℕ, (m = 1 ∨ m = 2) → ∀ z : ℝ, lam ^ 2 ≤ z → z ≤ lam⁻¹ →
            let ystar := lam ^ (-(ε / 2)) * Real.sqrt z
            let h := lam ^ ε / Real.sqrt z
            let y := χ / (1 + h)
            ∀ βy : ℝ≥0, (βy : ℝ≥0∞) < criticalIntensity L → chiReal L βy = y →
              let Δ := (β : ℝ) - βy
              let low (A : Finset Site) := R A (fun C =>
                if Y A C ≤ ENNReal.ofReal ystar then Z C ^ (m - 1) else 0)
              let seedLaw := (percolationMeasure L β).prod (percolationMeasure L (β - βy))
              let later (A : Finset Site) (q : (Bond → Bool) × (Bond → Bool)) :=
                ⋃ a ∈ A, cluster (seedConfig A q.1 q.2) a
              let F (A : Finset Site) := ∫⁻ q,
                (((later A q).encard : ℝ≥0∞) / ENNReal.ofReal ζ) ^ m ∂seedLaw
              let exceptional := fun A : Set Site => ENNReal.ofReal z < Z A ∧
                ENNReal.ofReal (lam ^ (-2 * ε) * z ^ (-(1 / 2 : ℝ))) < finLift low A
              volumeBiased L βy (fun A => finLift F A ^ j) ≤ ENNReal.ofReal (C * (1 + h)) ∧
              volumeBiased L βy (fun A => if exceptional A then 1 else 0) ≤
                ENNReal.ofReal (C * lam ^ ((j : ℝ) * ε - 1)) := by
  exact earlier_cluster_attachment_exception_of_inputs shell_seed_growth_lower_bound
    stopped_normalized_volume_moments ε hε hε₁ j hj δ M c₀ K K' hc₀ hc₀₁ hδ

end Z6
