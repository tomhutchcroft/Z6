module

public import Mathlib
public import Z6.Defs.Sec3
public import Z6.Defs.Frontier
public import Z6.Foundations.EntryParameters
public import Z6.Proofs.SeparatedTripleTransportParameters
public import Z6.Proofs.SeparatedTripleContactInitialValue

/-!
# Separated triple contacts: transport parameters

Assembles the conditional theorem with the proved initial-value theorem.
-/

public section

open MeasureTheory UnitAddTorus Filter
open Classical
open scoped NNReal ENNReal Topology ComplexConjugate

namespace Z6

/-- The four explicit parameter choices are given as witnesses of their defining equations. -/
theorem separated_triple_transport_parameters (L : ℕ) (β b : ℝ≥0) :
        let d := flowLambda L β
        let n (b : ℝ≥0) := flowG L b * chiReal L b /
          (entryJ L / (Real.exp ((b : ℝ) * entryJ L) - 1))
        let x := chiReal L β
        let y := x * d ^ (2 * (11/5000) : ℝ)
        chiReal L b ∈ Set.Icc y x →
        ∃ (mV mS : ℕ) (RV RS : ℝ), mV = ⌈n b / 100⌉₊ ∧
          mS = ⌈n b * d ^ (23/1000 : ℝ)⌉₊ ∧
          RV = zetaReal L b * d ^ (2/100000 : ℝ) ∧
          RS = zetaReal L b * d ^ (2*(23/1000) + 2/100000 : ℝ) :=
  separated_triple_transport_parameters_of_inputs
    (fun δ M c₀ K K' hδ hc₀ hc₀₁ =>
      separated_triple_contact_initial_value δ M c₀ K K' hδ hc₀ hc₀₁) L β b

end Z6
