module

public import Mathlib
public import Z6.Defs.Sec3
public import Z6.Defs.Frontier
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.Defs.Sec5
public import Z6.Foundations.EntryParameters
public import Z6.Combinatorics.PivotalMonotone
public import Z6.External.Russo
public import Z6.Proofs.RootedTestRefinedTreeNorm
import Z6.Concentration.TreeConsumers
import Z6.Concentration.FourierTree

/-! # Refined tree norm for rooted tests -/

public section

open MeasureTheory UnitAddTorus Filter
open scoped NNReal ENNReal Topology ComplexConjugate

namespace Z6

/-- The spatial kernel is summable so its Fourier series represents its transform. -/
theorem rooted_test_refined_tree_norm (n : ℕ) (hn : 1 ≤ n) (q₀ ε Cₑ : ℝ) (hq₂ : 2 < q₀) (hq₄ : q₀ ≤ 4)
    (hε : 0 < ε) (hCₑ : 0 < Cₑ) (hdecay : 6 < q₀ * (2 - ε)) (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (hc₀ : 0 < c₀) (hc₀1 : c₀ ≤ 1) :
    ∃ C > (0 : ℝ), ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → ∀ T : ℝ,
      EntryHistory L δ M c₀ K K' T →
    ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
      entryS0 L ≤ flowTime L β → flowTime L β ≤ T →
    ∀ (R : ℝ), 1 ≤ R → flowV L β * R ^ 2 ≤ 1 →
      (∀ θ : UnitAddTorus (Fin 6), torusFreqNorm θ * corrLength L β ≤ (n : ℝ) * R →
        phi L β θ ≤ Cₑ * (1 + torusFreqNorm θ * corrLength L β) ^ (-2 + ε) ∧
        (markedKernelHat L β θ).re ≤ Cₑ * (1 + torusFreqNorm θ * corrLength L β) ^ (-4 + 2 * ε)) →
      ∀ (g : (Fin 6 → ℤ) → ℝ≥0∞), (∀ x, g x < ⊤) → Summable (fun x => (g x).toReal) →
      (∀ θ : UnitAddTorus (Fin 6), R < torusFreqNorm θ * corrLength L β → (∑' x : Fin 6 → ℤ, ((g x).toReal : ℂ) • mFourier x θ) = 0) →
      let Hg := fun p : Set (Fin 6 → ℤ) × (Fin 6 → ℤ) => testedSum g p.1 p.2
      eLpNorm Hg (ENNReal.ofReal (n : ℝ)) (rootedLaw L β) ≤
        ENNReal.ofReal (C * Real.sqrt (flowV L β * R ^ 2) *
          chiReal L β ^ 2 / corrLength L β ^ 6) *
          scaledNorm L β (ENNReal.ofReal (q₀ / 2)) (fun x => (g x).toReal) := by
  exact rooted_test_refined_tree_norm_of_inputs.{0}
    (fun L β => @rooted_moment_tree_bound L β)
    (fun ι q => @fourier_tree_estimate ι q)
    n hn q₀ ε Cₑ hq₂ hq₄ hε hCₑ hdecay δ M c₀ K K' hc₀ hc₀1

end Z6
