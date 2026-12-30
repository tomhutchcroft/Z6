module

public import Mathlib
public import Z6.Defs.Sec6
public import Z6.Foundations.EntryParameters
public import Z6.Proofs.GenuineOpenPathCoefficientBounds
public import Z6.Assembly.GenuineOpenPathSwitchingCounts
public import Z6.Assembly.OpenPathThinnedPivotalTransforms

/-!
# Coefficient bounds for genuine open paths

Plain assembly: the conditional form is discharged by the switching counts and the thinned pivotal
transforms.
-/

public section

open MeasureTheory UnitAddTorus Filter Set Classical
open scoped NNReal ENNReal Topology ComplexConjugate Pointwise BigOperators

namespace Z6

theorem genuine_open_path_coefficient_bounds (n : ℕ) (hn : 2 ≤ n) (heven : Even n)
    (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (hc₀ : 0 < c₀) (hc₀1 : c₀ ≤ 1) :
    ∃ C > (0 : ℝ), ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → ∀ T : ℝ,
      EntryHistory L δ M c₀ K K' T →
      ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
        entryS0 L ≤ flowTime L β → flowTime L β ≤ T →
        let lam := flowLambda L β
        let g := ContactGraph.path n false
        let root : Fin g.n := ⟨0, Nat.zero_lt_succ n⟩
        let baseMarks : Fin g.n → ℕ := markVector [root, Fin.last n]
        let marks : Option (Fin g.n) → Fin g.n → ℕ :=
          fun j => j.elim baseMarks (fun i => markVector [root, Fin.last n, i])
        let mass := fun j => exposureG L β g root (marks j) (fun _ _ _ _ => 1)
        |mass none - 1| ≤ C * lam ^ (1 / (2 * ((n : ℝ) + 1))) ∧
        |(∑ j : Fin g.n, mass (some j)) - ((n : ℝ) + 1)| ≤
          C * lam ^ (1 / (6 * ((n : ℝ) + 1))) := by
  exact genuine_open_path_coefficient_bounds_of_inputs
    (fun n hn heven δ M c₀ K K' hc₀ hc₀1 =>
      genuine_open_path_switching_counts n hn heven δ M c₀ K K' hc₀ hc₀1)
    (fun j δ M c₀ K K' hc₀ hc₀1 =>
      open_path_thinned_pivotal_transforms j δ M c₀ K K' hc₀ hc₀1)
    n hn heven δ M c₀ K K' hc₀ hc₀1

end Z6
