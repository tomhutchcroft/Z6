module

public import Mathlib
public import Z6.Defs.Sec3
public import Z6.Defs.Sec5
public import Z6.Defs.Sec6
public import Z6.Proofs.CycleShortPivotalCutCountOfInputs
public import Z6.Assembly.TwoSeededCycleSwitching
public import Z6.Assembly.JoiningPairMomentsAndPowerTails

/-! # Assembly of the short pieces in a pivotal cut -/

public section

open MeasureTheory UnitAddTorus
open scoped NNReal ENNReal ComplexConjugate

namespace Z6

set_option linter.unusedVariables false in
/-- After closing a cut set, the length of a piece counts the remaining contact-to-contact pivotals
whose endpoints both belong to the piece. A possible extra normalized mark is bounded by the sum
of the two collapsed volumes.
δ ≤ 10⁻⁸, the Sec. 5 standing hypothesis, as its inputs carry it. -/
theorem cycle_short_pivotal_cut_count (r : ℕ) (hr : 3 ≤ r) (γ : ℝ) (hγ : 0 < γ) (hγ₁ : γ ≤ 1) (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (hδ : δ ≤ 1e-8)
    (hc₀ : 0 < c₀) (hc₁ : c₀ ≤ 1) :
    ∃ C > (0 : ℝ), ∃ L₀ : ℕ, ∀ L ≥ L₀, ∀ T, EntryHistory L δ M c₀ K K' T →
      ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L → entryS0 L ≤ flowTime L β →
        flowTime L β ≤ T →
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
        let lam := flowLambda L β
        let m := ⌊nχ * lam ^ (γ / 8)⌋₊
        let choices := fun (ω : Bond → Bool) (u v : Fin 6 → ℤ) (k : ℕ) =>
          {b : Finset Bond | b.card = k ∧ (b : Set Bond) ⊆ pivotalBonds ω u v}
        let piece := fun (ω : Bond → Bool) (b : Finset Bond) (x : Fin 6 → ℤ) =>
          cluster (fun e => if e ∈ b then false else ω e) x
        let length := fun (ω : Bond → Bool) (u v : Fin 6 → ℤ) (S : Set (Fin 6 → ℤ)) =>
          {e ∈ pivotalBonds ω u v | ∀ x ∈ e.1, x ∈ S}.ncard
        let count := fun (ω : Bond → Bool) (u v : Fin 6 → ℤ) =>
          {b ∈ choices ω u v (r - 2) | ∃ x ∈ cluster ω u,
            normalizedVolume L β (piece ω b x) < lam ^ γ ∧
              length ω u v (piece ω b x) < 4 * m + 8}.ncard
        let mass := fun (k : ℕ) => contacts (fun ω A H _ _ _ y =>
          (count ω (y 0) (y 1) : ℝ≥0∞) *
            ENNReal.ofReal ((normalizedVolume L β A + normalizedVolume L β H) ^ k)) /
          ENNReal.ofReal (lam * nχ ^ (r - 2))
        (∀ ω u v, v ∈ cluster ω u →
          (count ω u v : ℝ) ≤ C * (m + 1) * (1 + (pivotalDist ω u v : ℝ)) ^ (r - 3)) ∧
        mass 0 ≤ ENNReal.ofReal (C * lam ^ (3 * γ / 32)) ∧
        mass 1 ≤ ENNReal.ofReal (C * lam ^ (γ / 16)) := by
  exact cycle_short_pivotal_cut_count_of_inputs
    (fun L hL β hβ₀ hβ r _ hr i hi g hg k a _hyp1 _hyp2 =>
      Z6.two_seeded_cycle_switching L hL β hβ₀ hβ r hr i hi g hg k a _hyp1 _hyp2)
    Z6.joining_pair_moments_and_power_tails r hr γ hγ hγ₁ δ M c₀ K K' hδ hc₀ hc₁

end Z6
