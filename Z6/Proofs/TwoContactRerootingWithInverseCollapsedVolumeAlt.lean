module

public import Mathlib
public import Z6.Defs.Sec7
public import Z6.Defs.Sec9
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
import Z6.Proofs.TwoContactRerootingWithInverseCollapsedVolume
import Z6.Assembly.ResolvedTwoContactMassAndMarginal
import Z6.Foundations.ClusterConditioning

open MeasureTheory UnitAddTorus Filter Set Classical
open scoped NNReal ENNReal Topology

/-! # Two-contact rerooting with inverse collapsed volume -/

public section

namespace Z6

/-- This is an identity of positive measures, tested on a jointly translation-invariant function of
the collapsed cluster, its internal configuration, and its two contact labels. In the two-contact
measure A is the exterior cluster carrying the extra volume factor. -/
theorem two_contact_rerooting_with_inverse_collapsed_volume
    (L : ℕ) (hL : 1 ≤ L) (β : ℝ≥0) (hβ : (β : ℝ≥0∞) < criticalIntensity L) :
    let Site := Fin 6 → ℤ
    let G := flowG L β
    let χ := chiReal L β
    let shift (x : Site) (e : Bond) : Bond :=
      ⟨e.val.map (x + ·), fun h => e.property ((Sym2.isDiag_map (Equiv.addLeft x).injective).mp h)⟩
    let internal (F : Set Site) (ω : Bond → Bool) :=
      fun e : Bond => if ∀ x ∈ e.val, x ∈ F then ω e else false
    let h (F : Finset Site) (b c : Site) :=
      ∫⁻ ω, ∑' A : clustersOff F ω, (A.val.encard : ℝ≥0∞) ^ 2 *
        (∑' x : A.val, ENNReal.ofReal (interaction L (b - x.val))) *
        (∑' y : A.val, ENNReal.ofReal (interaction L (c - y.val))) ∂percolationMeasure L β
    let two (f : (Bond → Bool) → Set Site → Set Site → Site → Site →
        (Fin 2 → Site) → (Fin 2 → Site) → ℝ≥0∞) :=
      rootBracket L β (fun ω A =>
        ∑' F : {F : Set Site // F ∈ clusters ω ∧ F ≠ A},
          ∑' (v : A) (w : F.val) (x : Fin 2 → A) (y : Fin 2 → F.val),
            (∏ j, ENNReal.ofReal (interaction L ((y j).val - (x j).val))) *
              f ω A F v w (fun j => x j) (fun j => y j)) /
        ENNReal.ofReal (G ^ 2 * χ ^ 3)
    ∀ Φ : (Bond → Bool) → Finset Site → Site → Site → ℝ≥0∞,
      (∀ F b c, Measurable fun ω => Φ ω F b c) →
      (∀ (ω : Bond → Bool) (F : Finset Site) (b c x : Site),
        Φ (ω ∘ shift (-x)) (F.map (Equiv.addLeft x).toEmbedding) (x + b) (x + c) = Φ ω F b c) →
      rootBracket L β (fun ω => finLift fun F =>
        ∑ b ∈ F, ∑ c ∈ F, h F b c * Φ (internal F ω) F b c) =
      ENNReal.ofReal (G ^ 2 * χ ^ 3) *
        two (fun ω A F _ _ _ y => ENNReal.ofReal (normalizedVolume L β A / normalizedVolume L β F) *
          finLift (fun S => Φ (internal F ω) S (y 0) (y 1)) F) := by
  exact two_contact_rerooting_with_inverse_collapsed_volume_of_inputs
    resolved_two_contact_mass_and_marginal
    (fun L β A x E hE => cluster_conditioning_indep L β A x hE)
    L hL β hβ

end Z6

end
