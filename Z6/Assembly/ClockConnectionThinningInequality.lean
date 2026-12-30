module

public import Mathlib
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.Defs.Sec9
public import Z6.Proofs.ClockConnectionThinningInequality
import Z6.Assembly.ClockFiniteOpenBondExpectationDerivative
import Z6.Proofs.ClockExpectedOrderedTwoBondCutCountAlt
import Z6.Proofs.ClockThinningInequalityFreeBoxLimit
import Z6.Assembly.BoxTruncation
import Z6.Foundations.UniformIntegrability

/-! # Clock connection thinning inequality -/

public section

open MeasureTheory Filter
open Z6.TreeWitnesses (Site)
open scoped NNReal ENNReal Topology

namespace Z6

private theorem clock_thinning_inequality_free_box_limit_aux
    {L : ℕ} (hL : 1 ≤ L) {γ β : ℝ≥0}
    (hγ : 0 < γ) (hγβ : γ ≤ β) (hβ : (β : ℝ≥0∞) < criticalIntensity L) (x : Site) :
    open Classical in
    let p (r : ℝ≥0) := 1 - Real.exp (-((r : ℝ) * entryJ L))
    let q := p γ / p β
    let τ (r : ℝ) : ℝ := (twoPoint L r.toNNReal x).toReal
    let f (ω : Bond → Bool) : ℝ := if x ∈ cluster ω 0 then q ^ pivotalDist ω 0 x else 0
    let w (r : ℝ) := (rangeCount L : ℝ) * (Real.exp ((r - (γ : ℝ)) * entryJ L) - 1)
    let rhs (r : ℝ) :=
      w r * ((lossPDisp L r.toNNReal x).toReal - entryJ L * derivWithin τ (Set.Ici 0) r)
    let inside (m : ℕ) (u : Site) := ∀ i, |u i| ≤ (m : ℤ)
    let cfg (m : ℕ) (ω : Bond → Bool) : Bond → Bool := fun e =>
      if ∀ u ∈ e.val, inside m u then ω e else false
    let τbox (m : ℕ) (r : ℝ) : ℝ :=
      (percolationMeasure L r.toNNReal {ω | x ∈ cluster (cfg m ω) 0}).toReal
    let lossBox (m : ℕ) (r : ℝ) : ℝ :=
      (∫⁻ ω, (if inside m x ∧ cluster (cfg m ω) 0 ≠ cluster (cfg m ω) x then
        mergeRate L (cluster (cfg m ω) 0) (cluster (cfg m ω) x) ^ 2 else 0)
        ∂percolationMeasure L r.toNNReal).toReal
    let rhsBox (m : ℕ) (r : ℝ) :=
      w r * (lossBox m r - entryJ L * derivWithin (τbox m) (Set.Ici 0) r)
    Integrable f (percolationMeasure L β) ∧ IntervalIntegrable rhs volume (γ : ℝ) (β : ℝ) ∧
    (∀ m, Integrable (f ∘ cfg m) (percolationMeasure L β) ∧
      IntervalIntegrable (rhsBox m) volume (γ : ℝ) (β : ℝ) ∧
      ∀ r ∈ Set.Icc (γ : ℝ) (β : ℝ), DifferentiableWithinAt ℝ (τbox m) (Set.Ici 0) r) ∧
    Tendsto (fun m => (∫ ω, f (cfg m ω) ∂percolationMeasure L β) - τbox m γ) atTop
      (𝓝 ((∫ ω, f ω ∂percolationMeasure L β) - τ γ)) ∧
    Tendsto (fun m => ∫ r in (γ : ℝ)..(β : ℝ), rhsBox m r) atTop
      (𝓝 (∫ r in (γ : ℝ)..(β : ℝ), rhs r)) := by
  exact clock_thinning_inequality_free_box_limit_of_inputs
    box_truncation
    (fun _L hL _β₂ hβ₂ => subcritical_uniform_integrability hL hβ₂)
    hL hγ hγβ hβ x

/-- The rate in the diagonal correction is j = D_L⁻¹. The real intensity derivative is on the
nonnegative intensity carrier. -/
theorem clock_connection_thinning_inequality {L : ℕ} (hL : 1 ≤ L) {γ β : ℝ≥0}
    (hγ : 0 < γ) (hγβ : γ ≤ β) (hβ : (β : ℝ≥0∞) < criticalIntensity L) (x : Site) :
    open Classical in
    let p (r : ℝ≥0) := 1 - Real.exp (-((r : ℝ) * entryJ L))
    let q := p γ / p β
    let τ (r : ℝ) : ℝ := (twoPoint L r.toNNReal x).toReal
    let f (ω : Bond → Bool) : ℝ := if x ∈ cluster ω 0 then q ^ pivotalDist ω 0 x else 0
    let w (r : ℝ) := (rangeCount L : ℝ) * (Real.exp ((r - (γ : ℝ)) * entryJ L) - 1)
    let rhs (r : ℝ) :=
      w r * ((lossPDisp L r.toNNReal x).toReal - entryJ L * derivWithin τ (Set.Ici 0) r)
    0 < p β ∧ Integrable f (percolationMeasure L β) ∧
    (∀ r ∈ Set.Icc (γ : ℝ) (β : ℝ),
      DifferentiableWithinAt ℝ τ (Set.Ici 0) r ∧ lossPDisp L r.toNNReal x < ⊤) ∧
    IntervalIntegrable rhs volume (γ : ℝ) (β : ℝ) ∧
    let d := (∫ ω, f ω ∂percolationMeasure L β) - τ γ
    0 ≤ d ∧ d ≤ ∫ r in (γ : ℝ)..(β : ℝ), rhs r := by
  exact clock_connection_thinning_inequality_of_inputs
    (fun _L hL E hE f _β hβ => clock_finite_open_bond_expectation_derivative hL E hE f hβ)
    (fun _L hL _β hβ0 E hE x => clock_expected_ordered_two_bond_cut_count hL hβ0 E hE x)
    (fun _L hL _γ _β hγ hγβ hβ x =>
      clock_thinning_inequality_free_box_limit_aux hL hγ hγβ hβ x)
    hL hγ hγβ hβ x

end Z6
