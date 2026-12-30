module

public import Mathlib
public import Z6.Defs.Sec6
public import Z6.Defs.Frontier
public import Z6.Combinatorics.PivotalMonotone
public import Z6.Foundations.EntryParameters
public import Z6.Proofs.LabelledParityExchange
import Z6.Assembly.ParityExchangeLatticeExhaustion

/-!
# Labelled parity exchange

Lattice exhaustion supplies the input for the conditional labelled parity-exchange identity.
-/

public section

open MeasureTheory UnitAddTorus Filter Classical
open scoped NNReal ENNReal Topology ComplexConjugate Pointwise

namespace Z6

/-- Testing the labelled measures on all positive functions identifies them on every integrable signed
or complex test. The configuration argument of a tuple test is its internal open configuration. -/
theorem labelled_parity_exchange (L : ℕ) (β : ℝ≥0) (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (g : ContactGraph) (hg : (∃ m, g = ContactGraph.cycle m) ∨ (∃ n c, g = ContactGraph.path n c))
    (root : Fin g.n) (a : Fin g.n → ℕ) (F : LabelledTest g a)
    (hF : ∀ η η' A ℓ v, (∀ i e, (∀ x ∈ e.1, x ∈ A i) → η i e = η' i e) →
      F η A ℓ v = F η' A ℓ v) :
    let tilted : LabelledTest g a := fun η A ℓ v => F η A ℓ v *
      ENNReal.ofReal (Real.exp (-(β : ℝ) * sharedBoundary L g A))
    exposureI L β g root a F = exposureJo L β g root a tilted ∧
      (exposureSum L β g root
        (fun ω A => (∀ i ∈ g.parityClass false, (A i : Set (Fin 6 → ℤ)) ∈ clusters (ω (some i))) ∧
          (∀ i ∈ g.parityClass true, (A i : Set (Fin 6 → ℤ)) ∈ clustersOff (g.evenUnion A) (ω none)) ∧
          Set.InjOn A (g.parityClass true : Set (Fin g.n)))
        (fun ω A i => if g.odd i then closeAt (g.evenUnion A) (ω none) else ω (some i)) a F =
      exposureSum L β g root
        (fun ω A => (∀ i ∈ g.parityClass true, (A i : Set (Fin 6 → ℤ)) ∈ clusters (ω none)) ∧
          Set.InjOn A (g.parityClass true : Set (Fin g.n)) ∧
          ∀ i ∈ g.parityClass false, (A i : Set (Fin 6 → ℤ)) ∈ clustersOff (g.oddUnion A) (ω (some i)))
        (fun ω A i => if g.odd i then ω none else closeAt (g.oddUnion A) (ω (some i))) a tilted) := by
  exact labelled_parity_exchange_of_inputs
    (fun L β hβ g r V hV hex =>
      parity_exchange_lattice_exhaustion L β hβ g r V hV hex)
    L β hβ g hg root a F hF

end Z6
