module

public import Mathlib
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.Defs.Sec6
public import Z6.Defs.Frontier
public import Z6.Foundations.EntryParameters
public import Z6.Foundations.SquareDiagram
public import Z6.Proofs.ContinuityAndNonattainmentOfCoarseStops
import Z6.Foundations.UniformIntegrability

/-!
# Assembly of continuity and strict entry bounds for the coarse stopping quantities

The proof supplies subcritical uniform integrability to the conditional theorem.
-/

public section

open MeasureTheory UnitAddTorus Filter Classical
open scoped NNReal ENNReal Topology ComplexConjugate

namespace Z6

/-- The moving high-frequency supremum is used from time s₀/2 onward, where the frequency set is
nonempty for large L. -/
theorem continuity_and_nonattainment_of_coarse_stops (τ R₀ : ℝ) (hτ : 0 < τ) (hR₀ : 0 < R₀)
    (hcut : (1 / (1 + R₀ ^ 2 / 12)) ^ 2 < 1 / 1000)
    (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (hδ : δ ≤ 1e-8) (hc₀ : 0 < c₀) (hc₀₁ : c₀ ≤ 1)
    (Cb CopAbs Klook Cop : ℝ) (Cprofile Cmark : ℝ) (Cform : ℕ → ℝ) :
  open Classical in
  let quantities (L : ℕ) :=
    let Mark := Set (Fin 6 → ℤ) → ℂ
    let op := F22.clusterOperatorNorm L
    let B (b : ℝ≥0) := markedBlock L b (fun _ _ _ _ => 1)
    let perp (b : ℝ≥0) k (f : Mark) := f - markProjection L b k f
    let left (b : ℝ≥0) k (f : Mark) := perp b k (B b f)
    let both (b : ℝ≥0) k (f : Mark) := left b k (perp b k f)
    let square (b : ℝ≥0) := ∑' (x : Fin 6 → ℤ) (y : Fin 6 → ℤ) (z : Fin 6 → ℤ),
      twoPoint L b x * twoPoint L b (y - x) * twoPoint L b (z - y) * twoPoint L b (-z)
    let ratio (b : ℝ≥0) := flowV L b ^ 2 * (square b).toReal / chiReal L b / flowLambda L b
    let pstop (b : ℝ≥0) := ⨆ k, op b k (both b k)
    let fstop (b : ℝ≥0) := ⨆ k, ⨆ (_ : R₀ ≤ torusFreqNorm k * corrLength L b), op b k (B b)
    (ratio, pstop, fstop)
  (∀ L : ℕ, 1 ≤ L →
    let z := quantities L
    let subcritical := {b : ℝ≥0 | 0 < b ∧ (b : ℝ≥0∞) < criticalIntensity L}
    ContinuousOn z.1 subcritical ∧ ContinuousOn z.2.1 subcritical) ∧
  ∃ L₀ : ℕ, ∀ L ≥ L₀,
    let z := quantities L
    ContinuousOn z.2.2 {b : ℝ≥0 | 0 < b ∧ (b : ℝ≥0∞) < criticalIntensity L ∧
      entryS0 L / 2 ≤ flowTime L b} ∧
    ∀ T : ℝ, EntryHistory L δ M c₀ K K' T →
    EntryOperatorProfiles Cb CopAbs Klook Cop L →
    EntryCycleProfiles Klook 0 Cprofile Cmark Cform L →
    ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
    entryS0 L / 2 ≤ flowTime L β → flowTime L β ≤ entryS0 L →
    |z.1 β - 1| < τ ∧ z.2.1 β < 1 / 16 ∧ z.2.2 β < 1 / 100 := by
  exact continuity_and_nonattainment_of_coarse_stops_of_inputs
    (fun _L hL _β₂ hβ₂ => subcritical_uniform_integrability hL hβ₂)
    τ R₀ hτ hR₀ hcut δ M c₀ K K' hδ hc₀ hc₀₁ Cb CopAbs Klook Cop Cprofile Cmark Cform

end Z6
