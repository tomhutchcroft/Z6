module

public import Mathlib
public import Z6.Defs.Sec6
public import Z6.Defs.Frontier
public import Z6.Combinatorics.PivotalMonotone
public import Z6.Proofs.CycleLongStretchSmallPieceMass
public import Z6.Proofs.PivotalShortStretchBoundAlt
public import Z6.Assembly.JoiningPairMomentsAndPowerTails
public import Z6.Assembly.StoppedNormalizedVolumeMoments
public import Z6.Assembly.StoppedScaleWindow

/-! # Assembly of the long-stretch small piece mass bound -/

public section

open MeasureTheory UnitAddTorus
open scoped NNReal ENNReal ComplexConjugate

namespace Z6

/-- After closing a cut set, the length of a piece counts the remaining contact-to-contact pivotals
whose endpoints both belong to the piece. A possible extra normalized mark is bounded by the sum
of the two collapsed volumes.
The bound `δ ≤ 10⁻⁸` is the standing hypothesis of Sec. 5. The constants `c`, `c'`, `d` are chosen
before `M` and do not depend on it. The history hypothesis is `EntryHistory`, so there is no `τe₀`.
-/
theorem cycle_long_stretch_small_piece_mass (r : ℕ) (hr : 3 ≤ r) (γ : ℝ) (hγ : 0 < γ) (hγ₁ : γ ≤ 1) (P : ℝ) (hP : 0 < P) (δ c₀ : ℝ)
    (K K' : ℕ → ℝ) (hδ : δ ≤ 1e-8) (hc₀ : 0 < c₀) (hc₁ : c₀ ≤ 1) :
    ∃ c > (0 : ℝ), ∃ c' > (0 : ℝ), ∃ d ≥ (0 : ℝ), ∀ M : ℝ, ∃ C > (0 : ℝ), ∃ L₀ : ℕ, ∀ L ≥ L₀, ∀ T, EntryHistory L δ M c₀ K K' T →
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
              4 * m + 8 ≤ length ω u v (piece ω b x)}.ncard
        let mass := fun (k : ℕ) => contacts (fun ω A H _ _ _ y =>
          (count ω (y 0) (y 1) : ℝ≥0∞) *
            ENNReal.ofReal ((normalizedVolume L β A + normalizedVolume L β H) ^ k)) /
          ENNReal.ofReal (lam * nχ ^ (r - 2))
        let aβ := entryJ L / (Real.exp ((β : ℝ) * entryJ L) - 1)
        let taper := Real.exp (-c * aβ * m / Real.sqrt (lam ^ γ * zetaReal L β))
        taper ≤ Real.exp (-c' * M⁻¹ * lam ^ (-3 * γ / 8)) ∧
        ∀ k : ℕ, k ≤ 1 →
          mass k ≤ ENNReal.ofReal (C * lam ^ (-d) * taper) ∧
          mass k ≤ ENNReal.ofReal (C * lam ^ P) := by
  exact cycle_long_stretch_small_piece_mass_of_inputs pivotal_short_stretch_bound
    joining_pair_moments_and_power_tails stopped_normalized_volume_moments stopped_scale_window
    r hr γ hγ hγ₁ P hP δ c₀ K K' hδ hc₀ hc₁

end Z6
