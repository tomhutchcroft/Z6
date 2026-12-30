module

public import Mathlib
public import Z6.Defs.Sec3
public import Z6.Foundations.EntryParameters
public import Z6.Foundations.RootedLaw
public import Z6.Evolution.NormalizedVolumeMomentEvolution
import Z6.Assembly.MomentGenerator

/-! Assemble the normalized volume moment evolution from the moment generator. -/

public section

open MeasureTheory UnitAddTorus
open scoped NNReal ENNReal ComplexConjugate

namespace Z6

/-- Intensity differentiation is right-sided at zero and converted to time by timeDeriv. -/
theorem normalized_volume_moment_evolution
    {L : ℕ} (hL : 1 ≤ L) {β : ℝ≥0} (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (k : ℕ) (hk : 1 ≤ k) :
  let Site := Fin 6 → ℤ
  let z := fun (b : ℝ≥0) k =>
    (volumeMoment L b k).toReal / (chiReal L b * zetaReal L b ^ (k - 1))
  let E := fun (b : ℝ≥0) (f : Set Site → Set Site → ℝ≥0∞) =>
    rootBracket L b (fun ω A =>
      ∑' B : {B : Set Site // B ∈ clusters ω ∧ B ≠ A},
        (A.encard : ℝ≥0∞) * ((B : Set Site).encard : ℝ≥0∞) * mergeRate L A B * f A B) /
      ENNReal.ofReal (flowG L b * chiReal L b ^ 2)
  let moment := fun b i j =>
    E b (fun A B => (ENNReal.ofReal (normalizedVolume L b A)) ^ i *
      (ENNReal.ofReal (normalizedVolume L b B)) ^ j)
  (∀ i : ℕ, i ∈ Finset.Icc 1 k → moment β (i - 1) (k - i) < ⊤) ∧
  DifferentiableWithinAt ℝ (fun b : ℝ => z b.toNNReal k) (Set.Ici 0) (β : ℝ) ∧
  timeDeriv L (fun b : ℝ => z b.toNNReal k) β +
      (2 * (k : ℝ) - 1 + ((k : ℝ) - 1) * vRate L β) * z β k =
    (∑ i ∈ Finset.Icc 1 k, ((k + 1).choose i : ℝ) * (moment β (i - 1) (k - i)).toReal) / 2 := by
  exact normalized_volume_moment_evolution_of_inputs
    (fun L hL β hβ => moment_generator (L := L) hL (β := β) hβ) hL hβ k hk

end Z6
