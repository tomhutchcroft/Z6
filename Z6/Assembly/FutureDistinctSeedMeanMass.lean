module

public import Mathlib
public import Z6.Defs.Sec3
public import Z6.Foundations.EntryParameters
public import Z6.Foundations.RootedLaw
public import Z6.Evolution.FutureDistinctSeedMeanMass
import Z6.Assembly.MomentGenerator

/-! # Assembly of the future distinct seed mean mass identity -/

public section

open MeasureTheory UnitAddTorus
open scoped NNReal ENNReal ComplexConjugate

namespace Z6

/-- The conditional law wires both seeds, puts later percolation off their union, and uses common
residual clocks on every exterior bond incident to either seed. -/
theorem future_distinct_seed_mean_mass
    {L : ℕ} (hL : 1 ≤ L) {βs βt : ℝ≥0} (hst : βs ≤ βt)
    (hβt : (βt : ℝ≥0∞) < criticalIntensity L) :
  let Site := Fin 6 → ℤ
  let seedLaw := (percolationMeasure L βt).prod (percolationMeasure L (βt - βs))
  let merged := fun (A B : Finset Site) (q : (Bond → Bool) × (Bond → Bool)) =>
    ⋃ a ∈ A, cluster (seedConfig A (seedConfig B q.1 q.2) q.2) a
  let scale := fun (A B : Finset Site) =>
    susceptibility L βs ^ 2 / (susceptibility L βt ^ 2 * (A.card : ℝ≥0∞) * (B.card : ℝ≥0∞))
  let E := fun (f : Set Site → Set Site → ℝ≥0∞) =>
    rootBracket L βs (fun ω A =>
      ∑' B : {B : Set Site // B ∈ clusters ω ∧ B ≠ A},
        (A.encard : ℝ≥0∞) * ((B : Set Site).encard : ℝ≥0∞) * mergeRate L A B * f A B) /
      ENNReal.ofReal (flowG L βs * chiReal L βs ^ 2)
  let pairFin := fun (f : Finset Site → Finset Site → ℝ≥0∞) =>
    E (fun A B => finLift (fun A' => finLift (f A') B) A)
  let lower := fun A B => scale A B *
    ∫⁻ q in {q | merged A B q ≠ merged B A q},
      ((merged A B q).encard : ℝ≥0∞) * ((merged B A q).encard : ℝ≥0∞) ∂seedLaw
  pairFin lower = ENNReal.ofReal (flowG L βt / flowG L βs) := by
  exact future_distinct_seed_mean_mass_of_inputs
    (fun L hL β hβ => moment_generator (L := L) (β := β) hL hβ) hL hst hβt

end Z6
