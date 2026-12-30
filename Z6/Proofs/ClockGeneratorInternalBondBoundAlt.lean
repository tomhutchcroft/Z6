module

public import Mathlib
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.Defs.Sec9
import Z6.Proofs.ClockGeneratorInternalBondBound
import Z6.Proofs.ClockOrderedContactSwitchingAlt
import Z6.Assembly.MomentGenerator

open MeasureTheory
open Z6.TreeWitnesses (Site)
open scoped NNReal ENNReal

/-! # Clock generator internal-bond bound -/

public section

namespace Z6

/-- The loss of separating bonds is a finite cardinality of pivotal bonds whose sides the opening
joins. The pair expression after dropping distinctness uses the per-site bracket normalized by
Gχ². -/
theorem clock_generator_internal_bond_bound {L : ℕ} (hL : 1 ≤ L) {β : ℝ≥0}
    (hβ0 : 0 < β) (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (φ : ℕ → ℝ) (hφ : BddAbove (Set.range fun N => |φ N|)) :
    open Classical in
    let joined (ω : Bond → Bool) (b c : Site) (e : Bond) : Set Bond :=
      {d ∈ pivotalBonds ω b c |
        ∃ u ∈ e.val, ∃ v ∈ e.val,
          u ∈ cluster (Function.update ω d false) b ∧
          v ∉ cluster (Function.update ω d false) b}
    let internal (ω : Bond → Bool) (A : Set Site) := finLift (fun F =>
      ∑ e ∈ (TreeWitnesses.toBonds F.sym2).filter (fun e => ω e = false),
        bondRate L e * ∑ b ∈ F, ∑ c ∈ F, clockDeficit L β F 1 1 b c *
          (φ (pivotalDist (Function.update ω e true) b c) - φ (pivotalDist ω b c))) A
    let G := flowG L β
    let χ := chiReal L β
    let pair (f : Set Site → Set Site → ℝ≥0∞) :=
      rootBracket L β (fun ω A =>
        ∑' B : {B : Set Site // B ∈ clusters ω ∧ B ≠ A},
          (A.encard : ℝ≥0∞) * (B.val.encard : ℝ≥0∞) * mergeRate L A B * f A B) /
        ENNReal.ofReal (G * χ ^ 2)
    let Y (A B : Set Site) := mergeRate L A B / ENNReal.ofReal (G * χ)
    let Md (A B : Set Site) :=
      ENNReal.ofReal (finLift (fun F => finLift (clockPairDeficit L β 1 F) B) A)
    let p := pair (fun A B => Y A B * Md A B)
    let raw := rootBracket L β (fun ω A =>
      ∑' B : {B : Set Site // B ∈ clusters ω ∧ B ≠ A},
        mergeRate L A B ^ 2 * ENNReal.ofReal ((G * χ) ^ 2) *
          (A.encard : ℝ≥0∞) * (B.val.encard : ℝ≥0∞) * Md A B)
    (∀ (ω : Bond → Bool) (b c : Site) (e : Bond), c ∈ cluster ω b →
      ω e = false → (∀ u ∈ e.val, u ∈ cluster ω b) →
      pivotalDist ω b c =
        pivotalDist (Function.update ω e true) b c + (joined ω b c e).ncard ∧
      |φ (pivotalDist (Function.update ω e true) b c) - φ (pivotalDist ω b c)| ≤
        (clockDiscreteLip φ).toReal * (joined ω b c e).ncard) ∧
    Integrable (fun ω => internal ω (cluster ω 0) / ((cluster ω 0).encard : ℝ≥0∞).toReal)
      (percolationMeasure L β) ∧
    clockDiscreteLip φ < ⊤ ∧ raw < ⊤ ∧ p < ⊤ ∧
    (switchingFactor L β)⁻¹ * raw.toReal = clockScale L β * G ^ 3 * χ ^ 4 * p.toReal ∧
    |rootBracketReal L β internal| ≤
      clockScale L β * (clockDiscreteLip φ).toReal * G ^ 3 * χ ^ 4 * p.toReal := by
  exact clock_generator_internal_bond_bound_of_inputs
    (fun L hL β hβ0 allowed hvol j r hr x y =>
      clock_ordered_contact_switching (L := L) (β := β) hL hβ0 allowed hvol j r hr x y)
    (fun L hL β hβ => moment_generator (L := L) (β := β) hL hβ)
    hL hβ0 hβ φ hφ

end Z6
