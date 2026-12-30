module

public import Mathlib
public import Z6.Defs.Sec6
public import Z6.Defs.Frontier
public import Z6.Combinatorics.PivotalMonotone
public import Z6.Foundations.EntryParameters
public import Z6.Proofs.DoubleMarkCycleSwitchingAlt
public import Z6.Assembly.SwitchingLemma
public import Z6.Assembly.ResolvedTwoContactMassAndMarginal

open MeasureTheory UnitAddTorus Filter Classical
open scoped NNReal ENNReal Topology ComplexConjugate Pointwise

/-! # Double-mark cycle switching -/

public section

namespace Z6

/-- The test sees the retained cluster and the union of all other pieces.
Positive subcritical intensity makes the switching rate and cycle unit defined. Positive tests
identify the two measures. -/
theorem double_mark_cycle_switching (L : ℕ) (hL : 1 ≤ L) (β : ℝ≥0)
    (hβ₀ : 0 < β) (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (r : ℕ) [NeZero r] (hr : 2 ≤ r) (g : Set (Fin 6 → ℤ) → Set (Fin 6 → ℤ) → ℝ≥0∞) :
    let cycle := fun (a : Fin r → ℕ) (test : (Fin r → Set (Fin 6 → ℤ)) → ℝ≥0∞) =>
          rootBracket L β (fun ω K =>
            ∑' q : cycleTuples r ω K, cycleWeight L q.val *
              (∏ j, ((q.val j).encard : ℝ≥0∞) ^ a j) * test q.val) /
            ENNReal.ofReal (cycleUnitU L β r * zetaReal L β ^ (((∑ j, a j : ℕ) : ℤ) - 2))
    let contacts := fun
            (f : (Bond → Bool) → Set (Fin 6 → ℤ) → Set (Fin 6 → ℤ) →
              (Fin 6 → ℤ) → (Fin 6 → ℤ) → (Fin 2 → Fin 6 → ℤ) → (Fin 2 → Fin 6 → ℤ) → ℝ≥0∞) =>
          rootBracket L β (fun ω A =>
            ∑' C : {C : Set (Fin 6 → ℤ) // C ∈ clusters ω ∧ C ≠ A},
              ∑' (v : A) (w : C.val) (x : Fin 2 → A) (y : Fin 2 → C.val),
                (∏ j, ENNReal.ofReal (interaction L ((y j).val - (x j).val))) *
                  f ω A C v w (fun j => x j) (fun j => y j)) /
            ENNReal.ofReal (flowG L β ^ 2 * chiReal L β ^ 3)
    let nχ := flowG L β * chiReal L β /
          (entryJ L / (Real.exp ((β : ℝ) * entryJ L) - 1))
    cycle (markVector [0, 0])
        (fun q => g (q 0) (⋃ j : {j : Fin r // j ≠ 0}, q j)) =
      (ENNReal.ofReal (flowLambda L β))⁻¹ * contacts (fun ω A H _ _ _ y =>
        ENNReal.ofReal (nχ ^ (r - 2))⁻¹ * ((pivotalDist ω (y 0) (y 1)).choose (r - 2) : ℝ≥0∞) *
          ENNReal.ofReal (normalizedVolume L β A / normalizedVolume L β H) * g A H) := by
  exact double_mark_cycle_switching_of_inputs
    (fun L hL β hβ₀ hβ => @switching_lemma L hL β hβ₀ hβ)
    resolved_two_contact_mass_and_marginal L hL β hβ₀ hβ r hr g

end Z6
