module

public import Mathlib
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.Defs.Sec9
public import Z6.Proofs.ClockGeneratorRawVolumeEquation
public import Z6.Proofs.ClockGeneratorSeedMergerTermsAlt
public import Z6.Proofs.ClockGeneratorFixedSeedExteriorDerivative
public import Z6.Proofs.ClockGeneratorInternalBondBoundAlt
public import Z6.Foundations.ClusterConditioning

/-! # Assembly of the raw volume equation of the clock generator -/

public section

open MeasureTheory UnitAddTorus Filter Set
open Z6.TreeWitnesses (Site)
open scoped NNReal ENNReal Topology ComplexConjugate

namespace Z6

set_option linter.unusedVariables false in
/-- The raw volume measure is the sum μ_ZH + μ_K. The contribution from the squared exterior root uses
the second cluster in the ordered pair. The test is fixed when taking the intensity derivative. -/
theorem clock_generator_raw_volume_equation {L : ℕ} (hL : 1 ≤ L) {β : ℝ≥0}
    (hβ0 : 0 < β) (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (φ : ℕ → ℝ) (hφ : BddAbove (Set.range fun N => |φ N|)) :
    let H (b : ℝ) := ∫ N, φ N ∂clockMuH L b.toNNReal
    let M (b : ℝ) := ∫ N, φ N ∂(clockMuZH L b.toNNReal + clockMuK L b.toNNReal)
    let Mstep (b : ℝ≥0) := ∫ N, clockGeneratorTest φ N ∂(clockMuZH L b + clockMuK L b)
    let Mrhs (b : ℝ≥0) :=
      3 * flowG L b * chiReal L b * M b + switchingFactor L b * Mstep b +
        flowG L b * (volumeMoment L b 2).toReal * (1 + vRate L b / 3) * H b +
        cycleUnitU L b 3 * zetaReal L b * clockVolumeSource L b φ
    let G := flowG L β
    let χ := chiReal L β
    let ζ := zetaReal L β
    let pair (f : Set Site → Set Site → ℝ≥0∞) :=
      rootBracket L β (fun ω A =>
        ∑' B : {B : Set Site // B ∈ clusters ω ∧ B ≠ A},
          (A.encard : ℝ≥0∞) * (B.val.encard : ℝ≥0∞) * mergeRate L A B * f A B) /
        ENNReal.ofReal (G * χ ^ 2)
    let Y (A B : Set Site) := mergeRate L A B / ENNReal.ofReal (G * χ)
    let Md (j : ℕ+) (A B : Set Site) :=
      ENNReal.ofReal (finLift (fun F => finLift (clockPairDeficit L β j F) B) A)
    let Z (A : Set Site) := ENNReal.ofReal (normalizedVolume L β A)
    let pairM := pair (fun A B => Y A B * ((Z A + Z B) * Md 1 A B + Md 2 A B))
    Integrable φ (clockMuH L β) ∧
    Integrable φ (clockMuZH L β + clockMuK L β) ∧
    Integrable (clockGeneratorTest φ) (clockMuZH L β + clockMuK L β) ∧
    Integrable (fun p : ℕ × ℕ × Site => (p.2.1 : ℝ) / zetaReal L β * φ p.1)
      (F18.sourceLaw L β) ∧
    DifferentiableAt ℝ (fun b => Real.log (flowV L b)) (β : ℝ) ∧
    clockDiscreteLip φ < ⊤ ∧ pairM < ⊤ ∧
    ∃ RM : ℝ,
      HasDerivWithinAt M (Mrhs β + RM) (Set.Ici 0) (β : ℝ) ∧
      |RM| ≤ (⨆ N, |φ N|) * clockRhoM L β +
        clockScale L β * (clockDiscreteLip φ).toReal * G ^ 3 * χ ^ 4 * ζ * pairM.toReal := by
  exact clock_generator_raw_volume_equation_of_inputs
    (fun L hL β hβ0 hβ φ hφ => Z6.clock_generator_seed_merger_terms hL hβ0 hβ φ hφ)
    (fun L hL β hβ0 hβ φ hφ => Z6.clock_generator_fixed_seed_exterior_derivative hL hβ0 hβ φ hφ)
    (fun L hL β hβ0 hβ φ hφ => Z6.clock_generator_internal_bond_bound hL hβ0 hβ φ hφ)
    (fun L β A x E hE => Z6.cluster_conditioning_indep L β A x hE)
    hL hβ0 hβ φ hφ

end Z6
