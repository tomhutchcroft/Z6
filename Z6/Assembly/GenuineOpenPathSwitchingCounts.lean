module

public import Mathlib
public import Z6.Defs.Sec6
public import Z6.Foundations.EntryParameters
public import Z6.Proofs.GenuineOpenPathSwitchingCounts
import Z6.Assembly.SwitchingLemma

/-!
# Switching counts for genuine open paths

The switching lemma supplies the counting theorem's sole premise.
-/

public section

open MeasureTheory UnitAddTorus Filter Set Classical
open scoped NNReal ENNReal Topology ComplexConjugate Pointwise BigOperators

namespace Z6

theorem genuine_open_path_switching_counts (n : ℕ) (hn : 2 ≤ n) (heven : Even n)
    (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (hc₀ : 0 < c₀) (hc₀1 : c₀ ≤ 1) :
     ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → ∀ T : ℝ,
      EntryHistory L δ M c₀ K K' T →
      ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
        entryS0 L ≤ flowTime L β → flowTime L β ≤ T →
        let g := ContactGraph.path n false
        let root : Fin g.n := ⟨0, Nat.zero_lt_succ n⟩
        let baseMarks : Fin g.n → ℕ := markVector [root, Fin.last n]
        let marks : Option (Fin g.n) → Fin g.n → ℕ :=
          fun j => j.elim baseMarks (fun i => markVector [root, Fin.last n, i])
        let mass := fun j => exposureG L β g root (marks j) (fun _ _ _ _ => 1)
        let aβ := entryJ L / (Real.exp ((β : ℝ) * entryJ L) - 1)
        let nχ := flowG L β * chiReal L β / aβ
        let binom := fun (ω : Bond → Bool) =>
          ∑' x : cluster ω 0, (Nat.choose (pivotalDist ω 0 x) n : ℝ≥0∞)
        let wbinom := fun (ω : Bond → Bool) =>
          ENNReal.ofReal (normalizedVolume L β (cluster ω 0)) * binom ω
        let μ := percolationMeasure L β
        (∫⁻ ω, binom ω ∂μ) < ⊤ ∧ (∫⁻ ω, wbinom ω ∂μ) < ⊤ ∧
        mass none = nχ⁻¹ ^ n * (∫⁻ ω, binom ω ∂μ).toReal / chiReal L β ∧
        (∑ j : Fin g.n, mass (some j)) =
          nχ⁻¹ ^ n * (∫⁻ ω, wbinom ω ∂μ).toReal / chiReal L β := by
  exact genuine_open_path_switching_counts_of_inputs
    (fun L hL β hβ0 hβ => switching_lemma (L := L) (β := β) hL hβ0 hβ)
    n hn heven δ M c₀ K K' hc₀ hc₀1

end Z6
