module

public import Mathlib
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.Defs.Sec8
public import Z6.Proofs.EntryStoppedDyadicHistoryAndKernelBounds
import Z6.Proofs.EntryStoppedVolumeAndSpatialMoments
import Z6.Assembly.EntryPositiveScaleDecomposition
import Z6.Assembly.EntryCoarseBootstrapSetup
import Z6.Assembly.EntryWalkWeightedDyadicBound
import Z6.Proofs.EntryFirstMergerLoss
import Z6.Assembly.EntryWalkInitialBounds
import Z6.Assembly.EntryPivotalPointwiseInequalities
import Z6.Assembly.EntryInitialWalkComparison

/-! # Assembly of the entry stopped dyadic history and kernel bounds -/

public section

open Filter MeasureTheory UnitAddTorus
open scoped DiscreteConvolution NNReal ENNReal Topology

namespace Z6

/-- The positive decomposition and weighted bounds apply up to the current susceptibility, including
the walk history. The square hypothesis uses the fixed stop constant, up to an absolute multiplier
for the walk history. -/
theorem entry_stopped_dyadic_history_and_kernel_bounds :
    ∃ εmax C₀ : ℝ, 0 < εmax ∧ εmax ≤ 1 / 10 ∧ 0 < C₀ ∧
    ∀ a b r s m : ℕ, 1 ≤ r → r ≤ 3 → 1 ≤ s → s ≤ 3 → 1 ≤ m → m ≤ 2 →
    ∃ C > (0 : ℝ),
    ∀ ε₀ Cstar : ℝ, 0 < ε₀ → ε₀ ≤ εmax → 1 ≤ Cstar →
    ∃ L₀ : ℕ, 1 ≤ L₀ ∧ ∀ L : ℕ, L₀ ≤ L →
      let βe := (1 - entryJ L ^ (1 / 100 : ℝ)).toNNReal
      let te := flowTime L βe
      let J := fun z => ENNReal.ofReal (interaction L z)
      let K4 := fun β : ℝ≥0 =>
        let τ := twoPoint L β
        let τ2 := τ ⋆ᵣ₊ τ
        J ⋆ᵣ₊ (τ2 ⋆ᵣ₊ τ2)
      let stop₁ := fun β : ℝ≥0 =>
        |flowG L β - 1| + |flowV L β - 1| + |flowS L β / entryQJ L - 1|
      let stop₂ := fun β : ℝ≥0 => |gRate L β| + |vRate L β| + |uRate L β|
      let stop₃ := fun β : ℝ≥0 => ⨆ z, K4 β z
      let good := fun β : ℝ≥0 => stop₁ β ≤ ε₀ ∧ stop₂ β ≤ ε₀ ∧
        stop₃ β ≤ ENNReal.ofReal (Cstar * entryJ L * chiReal L β)
      ∀ T : ℝ, te ≤ T → T ≤ entryS0 L →
      (∀ b : ℝ≥0, (b : ℝ≥0∞) < criticalIntensity L →
        te ≤ flowTime L b → flowTime L b ≤ T → good b) →
      ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L → 1 ≤ chiReal L β → flowTime L β ≤ T →
      let τ := twoPoint L β
      let χ := chiReal L β
      let j := entryJ L
      let qJ := entryQJ L
      let atom : (Fin 6 → ℤ) → ℝ≥0∞ := fun z => if z = 0 then 1 else 0
      let convPow (K : (Fin 6 → ℤ) → ℝ≥0∞) : ℕ → (Fin 6 → ℤ) → ℝ≥0∞
        | 0 => atom
        | n + 1 => ((fun f => K ⋆ᵣ₊ f)^[n]) K
      (∀ γ : ℝ≥0, (γ : ℝ≥0∞) < criticalIntensity L →
        1 ≤ chiReal L γ → chiReal L γ ≤ χ →
        1 / 2 ≤ flowG L γ ∧
        Summable (fun z => ‖latticeEuclid z‖ ^ 4 * normalizedTwoPoint L γ z) ∧
        twoPointMoment L γ 4 ≤ C₀ * (qJ * chiReal L γ) ^ 2 ∧
        stop₃ γ ≤ ENNReal.ofReal (C₀ * Cstar * j * chiReal L γ)) ∧
      (∃ pieces : ℕ → (Fin 6 → ℤ) → ℝ≥0∞,
        (∀ z, (convPow J a ⋆ᵣ₊ convPow τ r) z ≤
          (if a = 0 then atom z else 0) + ∑' n : {n : ℕ // (2 : ℝ) ^ n ≤ χ}, pieces n z) ∧
        ∀ n : ℕ, (2 : ℝ) ^ n ≤ χ →
          let Y := (2 : ℝ) ^ n
          (∑' z, pieces n z) ≤ ENNReal.ofReal (C * Cstar * Y ^ r) ∧
          (⨆ z, pieces n z) ≤ ENNReal.ofReal (C * Cstar * j * Y ^ r / Y ^ 3) ∧
          ∀ m' : ℕ, 1 ≤ m' → m' ≤ 2 →
            (∑' z, ENNReal.ofReal (‖latticeEuclid z‖ ^ (2 * m')) * pieces n z) ≤
              ENNReal.ofReal (C * Cstar * Y ^ r * (qJ * Y) ^ m')) ∧
      (3 < r + s + m →
        (∑' z, ENNReal.ofReal (‖latticeEuclid z‖ ^ (2 * m)) *
          (convPow J a ⋆ᵣ₊ convPow τ r) z * (convPow J b ⋆ᵣ₊ convPow τ s) z) ≤
            ENNReal.ofReal (C * Cstar ^ 2 * j * qJ ^ m * χ ^ (r + s + m - 3))) ∧
      (let K1 := J ⋆ᵣ₊ τ
       let K2 := J ⋆ᵣ₊ (τ ⋆ᵣ₊ τ)
       let K3 := J ⋆ᵣ₊ (τ ⋆ᵣ₊ (τ ⋆ᵣ₊ τ))
       (⨆ z, K1 z) + (⨆ z, K2 z) ≤ ENNReal.ofReal (C₀ * Cstar * j) ∧
       (⨆ z, K3 z) ≤ ENNReal.ofReal (C₀ * Cstar * j * (1 + flowTime L β)) ∧
       (∑' z, K3 z ^ 4) ^ (1 / 4 : ℝ) ≤ ENNReal.ofReal (C₀ * Cstar * (j * χ) ^ (3 / 4 : ℝ)) ∧
       (∑' z, K1 z * K3 z ^ 2) ≤ ENNReal.ofReal (C₀ * Cstar ^ 3 * j ^ 2 * χ) ∧
       (∑' z, K2 z * K3 z ^ 2) ≤ ENNReal.ofReal (C₀ * Cstar ^ 3 * j ^ 2 * χ ^ 2) ∧
       0 ≤ 1 - flowG L β ∧ ENNReal.ofReal (1 - flowG L β) ≤ K3 0) := by
  exact entry_stopped_dyadic_history_and_kernel_bounds_of_inputs
    entry_positive_scale_decomposition
    (entry_stopped_volume_and_spatial_moments_of_inputs
      (fun L hL β hβ => entry_pivotal_pointwise_inequalities (L := L) (β := β) hL hβ)
      entry_coarse_bootstrap_setup entry_initial_walk_comparison)
    entry_coarse_bootstrap_setup entry_walk_weighted_dyadic_bound
    (fun L β hβ => entry_first_merger_loss (L := L) (β := β) hβ)
    entry_walk_initial_bounds

end Z6
