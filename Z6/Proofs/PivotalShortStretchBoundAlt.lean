module

public import Mathlib
public import Z6.Defs.Sec3
public import Z6.Defs.Frontier
public import Z6.Foundations.EntryParameters
public import Z6.Combinatorics.PivotalMonotone
public import Z6.External.Russo
public import Z6.Combinatorics.PivotalOrder
public import Z6.Assembly.SwitchingLemma
public import Z6.Proofs.PivotalTruncatedExponentialBoundAlt
public import Z6.Proofs.PivotalShortStretchBound

open MeasureTheory Filter Set
open Classical
open scoped NNReal ENNReal Topology

/-! # Unconditional short stretch bound for pivotal bonds -/

public section

namespace Z6

/-- A witnessing stretch is the contiguous block of pivotal bonds between its two end bonds,
inclusive, in the order of a simple open path. The intervening volume is the size of the middle
component after those two end bonds are closed. The susceptibility normalization uses extended
nonnegative reals for all intensities. -/
theorem pivotal_short_stretch_bound :
    ∀ (L : ℕ), 1 ≤ L → ∀ (β : ℝ≥0), 0 < β →
    ∀ (U : Finset (Fin 6 → ℤ)) (u : Fin 6 → ℤ) (m : ℕ) (R : ℝ), 8 ≤ m → 2 ≤ R →
    let a := entryJ L / (Real.exp ((β : ℝ) * entryJ L) - 1)
    let E : (Bond → Bool) → (Fin 6 → ℤ) → Prop := fun ω v =>
      let σ := closeAt U ω
      ∃ p : (TreeWitnesses.openGraph σ).Walk u v, p.IsPath ∧
        ∃ e₁ e₂ : Bond, e₁ ∈ pivotalBonds σ u v ∧ e₂ ∈ pivotalBonds σ u v ∧
          p.edges.idxOf e₁.1 < p.edges.idxOf e₂.1 ∧
          m ≤ ({e ∈ pivotalBonds σ u v |
            p.edges.idxOf e₁.1 ≤ p.edges.idxOf e.1 ∧
              p.edges.idxOf e.1 ≤ p.edges.idxOf e₂.1} : Set Bond).ncard ∧
          ∃ w ∈ e₁.1, w ∉ cluster (Function.update σ e₁ false) u ∧
            ((cluster (Function.update (Function.update σ e₁ false) e₂ false) w).encard :
              ℝ≥0∞) ≤ ENNReal.ofReal R
    (∫⁻ ω, ∑' v : clusterOff U ω u,
        (if E ω v then 1 else 0 : ℝ≥0∞) ∂percolationMeasure L β) / susceptibility L β ≤
      ENNReal.ofReal (128 * Real.exp 1 * Real.exp (-((β : ℝ) * a * m / (8 * Real.sqrt R)))) *
        (susceptibility L β / ENNReal.ofReal (a * m)) ^ 2 := by
  exact pivotal_short_stretch_bound_of_inputs
    (@pivotal_path_order)
    (fun L hL β hβ0 hβ =>
      switching_lemma (L := L) (β := β) hL hβ0 hβ)
    pivotal_truncated_exponential_bound

end Z6
