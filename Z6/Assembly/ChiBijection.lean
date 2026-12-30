module

public import Mathlib
public import Z6.Defs.Sec2
public import Z6.Defs.Frontier
public import Z6.External.Russo
public import Z6.Combinatorics.PivotalMonotone
public import Z6.Foundations.EntryParameters
public import Z6.Proofs.ChiBijection
import Z6.Assembly.BoxTruncation
import Z6.Assembly.ChiDivergence
import Z6.Assembly.FlowGFlowVBounds
import Z6.Foundations.UniformIntegrability

/-! # Susceptibility as a time parameter -/

public section

open MeasureTheory UnitAddTorus Filter Set
open scoped NNReal ENNReal Topology ComplexConjugate

namespace Z6

/-- **`χ` as a time.** `χ` is a strictly increasing bijection `[0, β_c) → [1, ∞)`, and `t = log χ`
ranges over `[0, ∞)`. -/
theorem chi_bijection {L : ℕ} (hL : 1 ≤ L) :
    let I : Set ℝ := {b | 0 ≤ b ∧ ENNReal.ofReal b < criticalIntensity L}
    StrictMonoOn (chiReal L) I ∧ chiReal L '' I = Set.Ici 1 ∧ flowTime L '' I = Set.Ici 0 := by
  exact chi_bijection_of_inputs @flowG_flowV_bounds box_truncation
    @subcritical_uniform_integrability @chi_divergence hL

end Z6
