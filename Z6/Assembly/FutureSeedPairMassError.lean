module

public import Mathlib
public import Z6.Defs.Sec3
public import Z6.Foundations.EntryParameters
public import Z6.Foundations.RootedLaw
public import Z6.Evolution.FutureSeedPairMassError
public import Z6.Assembly.FutureWiredSeedTupleDomination
public import Z6.Assembly.FutureDistinctSeedMeanMass
public import Z6.Assembly.FutureVolumeTransport
public import Z6.Assembly.MomentGenerator
public import Z6.Assembly.StoppedScaleWindow

/-! # Assembly of the future seed pair mass error -/

public section

open MeasureTheory UnitAddTorus
open scoped NNReal ENNReal ComplexConjugate

namespace Z6

/-- The earlier times include the available entry history. Tuple domination makes the total variation
of the difference the upper mass minus the lower mass. -/
theorem future_seed_pair_mass_error
    (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (hc₀ : 0 < c₀) (hc₀1 : c₀ ≤ 1) :
  ∃ C > (0 : ℝ), ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → ∀ T : ℝ,
    EntryHistory L δ M c₀ K K' T →
    ∀ βs βt : ℝ≥0, βs ≤ βt → (βt : ℝ≥0∞) < criticalIntensity L →
      entryS0 L / 2 ≤ flowTime L βs → flowTime L βt ≤ T →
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
    let upper := fun A B => seedSpatialMoment L βs βt 0 A * seedSpatialMoment L βs βt 0 B
    let h := flowTime L βt - flowTime L βs
    pairFin upper < ⊤ ∧ pairFin lower < ⊤ ∧
    pairFin (fun A B => upper A B - lower A B) ≤
      ENNReal.ofReal (C * (h + h ^ 2) * flowLambda L βs / (flowG L βs ^ (3 / 2 : ℝ))) := by
  exact future_seed_pair_mass_error_of_inputs
    (fun L hL βs βt hst hβt => future_wired_seed_tuple_domination hL hst hβt)
    (fun L hL βs βt hst hβt => future_distinct_seed_mean_mass hL hst hβt)
    (fun κ hκ => future_volume_transport κ hκ)
    (fun L hL β hβ => moment_generator hL hβ)
    (fun W a hW ha δ M c₀ K K' hc₀ hc₀1 => stopped_scale_window W a hW ha δ M c₀ K K' hc₀ hc₀1)
    δ M c₀ K K' hc₀ hc₀1

end Z6
