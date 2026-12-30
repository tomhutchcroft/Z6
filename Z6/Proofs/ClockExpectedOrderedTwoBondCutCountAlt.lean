module

public import Mathlib
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.Defs.Sec9
import Z6.Proofs.ClockExpectedOrderedTwoBondCutCount
import Z6.Proofs.ClockOrderedContactSwitchingAlt
import Z6.Assembly.SwitchingLemma
import Z6.Assembly.ClockDisplacementPairLossAndMass

open MeasureTheory Filter
open Z6.TreeWitnesses (Site)
open scoped NNReal ENNReal Topology

/-! # Expected ordered two-bond cut count -/

public section

namespace Z6

/-- The count is the expectation of the ordered two-edge cut count. The finite graph is specified by
its allowed bonds. -/
theorem clock_expected_ordered_two_bond_cut_count {L : ℕ} (hL : 1 ≤ L)
    {β : ℝ≥0} (hβ0 : 0 < β) (E : Set Bond)
    (hE : E.Finite ∨ (β : ℝ≥0∞) < criticalIntensity L) (x : Site) :
    open Classical in
    let cfg (ω : Bond → Bool) : Bond → Bool := fun e => if e ∈ E then ω e else false
    let τ (r : ℝ) : ℝ := (percolationMeasure L r.toNNReal {ω | x ∈ cluster (cfg ω) 0}).toReal
    let count (ω : Bond → Bool) : ℝ≥0∞ :=
      ({p : Bond × Bond | p.1 ≠ p.2 ∧ ω p.1 = true ∧ ω p.2 = true ∧
        x ∈ cluster ω 0 ∧ x ∈ cluster (Function.update ω p.1 false) 0 ∧
        x ∈ cluster (Function.update ω p.2 false) 0 ∧
        x ∉ cluster (Function.update (Function.update ω p.1 false) p.2 false) 0}.encard : ℝ≥0∞)
    let W (A B : Set Site) :=
      ∑' e : {e : Bond // e ∈ E ∧ ∃ u ∈ A, ∃ v ∈ B, e.val = s(u, v)},
        ENNReal.ofReal (bondRate L e)
    let loss := ∫⁻ ω, (if cluster (cfg ω) 0 ≠ cluster (cfg ω) x then
        W (cluster (cfg ω) 0) (cluster (cfg ω) x) ^ 2 else 0) ∂percolationMeasure L β
    let cuts := ∫⁻ ω, count (cfg ω) ∂percolationMeasure L β
    DifferentiableWithinAt ℝ τ (Set.Ici 0) (β : ℝ) ∧ cuts < ⊤ ∧ loss < ⊤ ∧
    (E = Set.univ → loss = lossPDisp L β x) ∧
    switchingFactor L β ^ 2 * cuts.toReal = loss.toReal - entryJ L * derivWithin τ (Set.Ici 0) (β : ℝ) := by
  exact clock_expected_ordered_two_bond_cut_count_of_inputs
    (fun L hL β hβ0 => clock_ordered_contact_switching hL hβ0)
    (fun L hL β hβ0 hβ => switching_lemma hL hβ0 hβ)
    clock_displacement_pair_loss_and_mass hL hβ0 E hE x

end Z6
