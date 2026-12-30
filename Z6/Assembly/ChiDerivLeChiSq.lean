module

public import Mathlib
public import Z6.Defs.Sec2
public import Z6.Defs.Frontier
public import Z6.External.Russo
public import Z6.Combinatorics.PivotalMonotone
public import Z6.Foundations.EntryParameters
public import Z6.Proofs.ChiDerivLeChiSq
import Z6.Assembly.BoxTruncation
import Z6.Foundations.UniformIntegrability
import Z6.Assembly.EntryPivotalPointwiseInequalities

/-! # Assembly of the first-derivative tree bound -/

public section

open MeasureTheory UnitAddTorus Filter Set
open scoped NNReal ENNReal Topology ComplexConjugate

namespace Z6

/-- **First-derivative tree bound.** Below `β_c`, `χ` is differentiable (one-sided at `0`) and `∂_β χ
≤ χ²`. -/
theorem chi_deriv_le_chi_sq {L : ℕ} (hL : 1 ≤ L) {β : ℝ≥0}
    (hβ : (β : ℝ≥0∞) < criticalIntensity L) :
    DifferentiableWithinAt ℝ (chiReal L) (Set.Ici 0) β ∧
    derivWithin (chiReal L) (Set.Ici 0) β ≤ chiReal L β ^ 2 := by
  exact chi_deriv_le_chi_sq_of_inputs box_truncation
    @subcritical_uniform_integrability @entry_pivotal_pointwise_inequalities hL hβ

end Z6
