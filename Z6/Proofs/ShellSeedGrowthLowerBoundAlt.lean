module

public import Mathlib
public import Z6.Defs.Sec3
public import Z6.Defs.Entry
public import Z6.Defs.Frontier
public import Z6.Foundations.EntryParameters
public import Z6.Combinatorics.PivotalMonotone
import Z6.Proofs.ShellSeedGrowthLowerBound
import Z6.Assembly.BetaDifferenceOnCommonBoundaryWindow
import Z6.Assembly.StoppedScaleWindow
import Z6.Assembly.FutureVolumeExteriorFormula
import Z6.Assembly.StoppedHistoryComparisons

open MeasureTheory UnitAddTorus Filter Classical
open scoped NNReal ENNReal Topology ComplexConjugate

/-! # Growth lower bound for a shell seed -/

public section

namespace Z6

theorem shell_seed_growth_lower_bound (ε : ℝ) (hε : 0 < ε) (hε₁ : ε ≤ 1 / 10)
    (δ M c₀ : ℝ) (K K' : ℕ → ℝ)
    (hc₀ : 0 < c₀) (hc₀₁ : c₀ ≤ 1) (hδ : δ ≤ 1e-8) :
    ∃ L₀ : ℕ,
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
              h / (2 * G * χ) ≤ Δ ∧ Δ ≤ 2 * h / (G * χ) ∧
              Δ * G * χ * ystar ≤ 2 * lam ^ (ε / 2) ∧
              ∀ A : Finset Site, A.Nonempty →
                F A < ⊤ ∧ ENNReal.ofReal (h / 4) * Z (A : Set Site) * low A ≤ F A := by
  exact shell_seed_growth_lower_bound_of_inputs
    beta_difference_on_common_boundary_window stopped_scale_window
    (fun L hL βs βt hst hβt A hA => future_volume_exterior_formula hL hst hβt A hA)
    stopped_history_comparisons ε hε hε₁ δ M c₀ K K' hc₀ hc₀₁ hδ

end Z6
