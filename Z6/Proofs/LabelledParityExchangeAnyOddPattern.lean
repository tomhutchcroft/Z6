module

public import Mathlib
public import Z6.Defs.Sec6
public import Z6.Defs.Frontier
public import Z6.Foundations.EntryParameters
import Z6.Proofs.LabelledParityExchangeAnyOddPatternAux

/-! Labelled parity exchange for arbitrary identification patterns of the odd positions. -/

public section

open MeasureTheory UnitAddTorus Filter Classical
open scoped NNReal ENNReal Topology ComplexConjugate

namespace Z6

set_option linter.unusedVariables false in
/-- labelled_parity_exchange requires the odd positions to be distinct clusters (`Set.InjOn` on the
odd class). The paper applies the same exchange to each odd identification. Here the odd positions
are clusters of one configuration that may coincide, so every identification pattern is included; a
single pattern is obtained by putting its indicator, a function of `A` only, into `F`. 𝔅 =
`sharedBoundary` depends on the odd positions only through their union. -/
theorem labelled_parity_exchange_any_odd_pattern (L : ℕ) (β : ℝ≥0)
    (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (g : ContactGraph) (hg : (∃ m, g = ContactGraph.cycle m) ∨ (∃ n c, g = ContactGraph.path n c))
    (root : Fin g.n) (a : Fin g.n → ℕ) (F : LabelledTest g a)
    (hF : ∀ η η' A ℓ v, (∀ i e, (∀ x ∈ e.1, x ∈ A i) → η i e = η' i e) →
      F η A ℓ v = F η' A ℓ v) :
    let tilted : LabelledTest g a := fun η A ℓ v => F η A ℓ v *
      ENNReal.ofReal (Real.exp (-(β : ℝ) * sharedBoundary L g A))
    exposureSum L β g root
        (fun ω A => (∀ i ∈ g.parityClass false, (A i : Set (Fin 6 → ℤ)) ∈ clusters (ω (some i))) ∧
          (∀ i ∈ g.parityClass true, (A i : Set (Fin 6 → ℤ)) ∈ clustersOff (g.evenUnion A) (ω none)))
        (fun ω A i => if g.odd i then closeAt (g.evenUnion A) (ω none) else ω (some i)) a F =
      exposureSum L β g root
        (fun ω A => (∀ i ∈ g.parityClass true, (A i : Set (Fin 6 → ℤ)) ∈ clusters (ω none)) ∧
          ∀ i ∈ g.parityClass false, (A i : Set (Fin 6 → ℤ)) ∈ clustersOff (g.oddUnion A) (ω (some i)))
        (fun ω A i => if g.odd i then ω none else closeAt (g.oddUnion A) (ω (some i))) a tilted := by
  exact Auxiliary2424.any_pattern_core L β hβ g root a F hF

end Z6
