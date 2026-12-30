module

public import Mathlib
public import Z6.Defs.Sec10
public import Z6.Defs.Sec9
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.Proofs.CriticalDistanceIntegralInLogTime
import Z6.Assembly.SubcriticalSusceptibilityTimeBijectionAfterEntry

/-!
# Distance to criticality as a log-time integral

The subcritical susceptibility-time bijection supplies the input for the integral formula.
-/

public section

open Filter MeasureTheory UnitAddTorus Asymptotics
open scoped NNReal ENNReal Topology ContDiff RealInnerProductSpace
open Z6.TreeWitnesses (Site)

namespace Z6

private theorem subcriticalTimeBijectionInput :
    ∀ (L : ℕ) (_hL : 1 ≤ L),
      ∃ β₀ : ℝ≥0, (β₀ : ℝ≥0∞) < criticalIntensity L ∧ flowTime L β₀ = entryS0 L ∧
        let I : Set ℝ≥0 := {β | β₀ ≤ β ∧ (β : ℝ≥0∞) < criticalIntensity L}
        let t : ℝ≥0 → ℝ := fun β => flowTime L β
        StrictMonoOn t I ∧ Set.BijOn t I (Set.Ici (entryS0 L)) ∧
        Tendsto (fun β : ℝ≥0 => (β : ℝ≥0∞)) (comap t atTop ⊓ 𝓟 I)
          (𝓝[<] (criticalIntensity L)) := by
  intro L hL
  exact subcritical_susceptibility_time_bijection_after_entry (L := L) hL

/-- Give a witness for the inverse intensity on nonnegative log time, specified by the
log-susceptibility equation and its subcritical range. The spatial-section tail starts at s₀,
where the derivative is an ordinary real derivative. Assert absolute integrability of the
displayed improper integral and positivity of its denominator. -/
theorem critical_distance_integral_in_log_time :
    ∃ L₀ : ℕ, 1 ≤ L₀ ∧ ∀ L ≥ L₀,
      ∃ βc : ℝ≥0, criticalIntensity L = βc ∧ 0 < βc ∧
      ∃ b : ℝ≥0 → ℝ≥0,
        (∀ s : ℝ≥0, b s < βc ∧ flowTime L (b s) = s) ∧
        let β (s : ℝ) : ℝ := (b s.toNNReal : ℝ)
        let integrand (s : ℝ) := Real.exp (-s) / flowG L (β s)
        (∀ s ≥ entryS0 L, 0 < flowG L (β s)) ∧
        ∀ t ≥ entryS0 L,
          HasDerivAt β (integrand t) t ∧ IntegrableOn integrand (Set.Ioi t) ∧
          (βc : ℝ) - β t = ∫ s in Set.Ioi t, integrand s := by
  exact critical_distance_integral_in_log_time_of_inputs subcriticalTimeBijectionInput

end Z6
