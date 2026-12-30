module

public import Mathlib
public import Z6.Defs.Sec2
public import Z6.Defs.Frontier
public import Z6.External.Russo
public import Z6.Combinatorics.PivotalMonotone
public import Z6.Foundations.EntryParameters
public import Z6.Evolution.BoxTruncation
public import Z6.Foundations.UniformIntegrability

/-! # Assembly of the free-box truncation -/

public section

open MeasureTheory UnitAddTorus Filter Set
open scoped NNReal ENNReal Topology ComplexConjugate

namespace Z6

/-- **Truncation.** With the free box `Λ_n` (bonds with an endpoint outside `Λ_n` closed): (1) for a
root `x` at sup-distance more than `R + L` inside `Λ_n` and a configuration whose open bonds have
range at most `L` (almost every configuration), the event that the explored cluster of `x` leaves
the sup-ball of radius `R` about `x` is the same in the box and on the lattice, and on its
complement the two clusters coincide; (2) for fixed `R` the proportion of the other roots of `Λ_n`
tends to `0`; (3) on every compact subcritical interval `[0, β₂]`, the probability of a discarded
exploration (the root cluster leaves radius `R`) times any fixed polynomial weight `|K|^k` tends
to `0` as `R → ∞`, uniformly in `β`.
Truncation of marked sums to at most `R` marks is the same statement with the weight `|K|^k`; the
boundary margin is `R + L` (finite range `L`). -/
theorem box_truncation (L : ℕ) :
    let cfg : ℕ → (Bond → Bool) → Bond → Bool := fun n ω e =>
      open Classical in if ∀ a ∈ (e : Bond).1, ∀ i, |a i| ≤ (n : ℤ) then ω e else false
    (∀ (n R : ℕ) (x : Fin 6 → ℤ) (ω : Bond → Bool), (∀ i, |x i| + R + L ≤ (n : ℤ)) →
      ((∀ e : Bond, ω e = true → ∀ a ∈ e.1, ∀ b ∈ e.1, ∀ i, |a i - b i| ≤ (L : ℤ)) →
        ((∃ y ∈ cluster (cfg n ω) x, ∃ i, (R : ℤ) < |y i - x i|) ↔
          (∃ y ∈ cluster ω x, ∃ i, (R : ℤ) < |y i - x i|))) ∧
      ((∀ y ∈ cluster ω x, ∀ i, |y i - x i| ≤ (R : ℤ)) → cluster (cfg n ω) x = cluster ω x)) ∧
    (∀ R : ℕ, Tendsto (fun n : ℕ =>
        (((Finset.Icc (fun _ : Fin 6 => -(n : ℤ)) fun _ => (n : ℤ)).filter
            fun x => ¬ ∀ i, |x i| + R + L ≤ (n : ℤ)).card : ℝ) /
          ((Finset.Icc (fun _ : Fin 6 => -(n : ℤ)) fun _ => (n : ℤ)).card : ℝ))
        atTop (𝓝 0)) ∧
    (∀ β₂ : ℝ≥0, (β₂ : ℝ≥0∞) < criticalIntensity L → ∀ k : ℕ,
      Tendsto (fun R : ℕ => ⨆ (β : ℝ≥0) (_ : β ≤ β₂),
          ∫⁻ ω in {ω | ∃ y ∈ cluster ω 0, ∃ i, (R : ℤ) < |y i|},
            ((cluster ω 0).encard : ℝ≥0∞) ^ k ∂percolationMeasure L β)
        atTop (𝓝 0)) :=
  box_truncation_of_inputs
    (fun _L hL _β₂ hβ₂ => subcritical_uniform_integrability hL hβ₂) L

end Z6
