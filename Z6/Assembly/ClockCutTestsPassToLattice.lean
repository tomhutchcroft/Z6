module

public import Mathlib
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.Defs.Sec9
public import Z6.Combinatorics.PivotalOrder
public import Z6.Proofs.ClockCutTestsPassToLattice
import Z6.Assembly.BoxTruncation
import Z6.Foundations.UniformIntegrability

/-! # Clock cut tests pass to the lattice -/

public section

open MeasureTheory Filter
open Z6.TreeWitnesses (Site)
open scoped NNReal ENNReal Topology

namespace Z6

/-- The free boxes close every bond with an endpoint outside the box, as in the Sec. 2 transfer. A
fixed set of selected bonds tests part of the pivotal set. The clock factors are polynomially
bounded in the cluster size, including the finite signed combinations in the cut expansion. -/
theorem clock_cut_tests_pass_to_lattice {L : ℕ} (hL : 1 ≤ L) {β : ℝ≥0} (hβ0 : 0 < β)
    (hβ : (β : ℝ≥0∞) < criticalIntensity L) (x y : Site) (R : Finset Bond)
    (hR : ∀ e ∈ R, bondRate L e = entryJ L)
    (ψ : ℕ → ℝ) (a : ℕ) (C : ℝ) (hψ : ∀ N, |ψ N| ≤ C * (1 + (N : ℝ)) ^ a) :
    open Classical in
    let cfg (m : ℕ) (ω : Bond → Bool) : Bond → Bool := fun e =>
      if ∀ u ∈ e.val, ∀ i, |u i| ≤ (m : ℤ) then ω e else false
    let opened (ω : Bond → Bool) : Bond → Bool := fun e => if e ∈ R then true else ω e
    let test (ω : Bond → Bool) : ℝ :=
      if y ∈ cluster ω x ∧ (↑R : Set Bond) ⊆ pivotalBonds ω x y then
        ψ (pivotalDist ω x y) else 0
    let closedTest (ω : Bond → Bool) : ℝ :=
      if ∀ e ∈ R, ω e = false then test (opened ω) else 0
    let μ := percolationMeasure L β
    Integrable test μ ∧ Integrable closedTest μ ∧
    (∀ m, Integrable (test ∘ cfg m) μ ∧ Integrable (closedTest ∘ cfg m) μ) ∧
    Tendsto (fun m => ∫ ω, test (cfg m ω) ∂μ) atTop (𝓝 (∫ ω, test ω ∂μ)) ∧
    Tendsto (fun m => ∫ ω, closedTest (cfg m ω) ∂μ) atTop (𝓝 (∫ ω, closedTest ω ∂μ)) ∧
    entryJ L ^ R.card * (∫ ω, closedTest ω ∂μ) =
      switchingFactor L β ^ R.card * (∫ ω, test ω ∂μ) := by
  exact clock_cut_tests_pass_to_lattice_of_inputs
    (fun L => box_truncation L)
    (fun _L hL _β₂ hβ₂ => subcritical_uniform_integrability hL hβ₂)
    hL hβ0 hβ x y R hR ψ a C hψ

end Z6
