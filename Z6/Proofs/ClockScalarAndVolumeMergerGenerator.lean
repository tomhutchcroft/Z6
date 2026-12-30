module

public import Mathlib
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.Defs.EntryStanding
public import Z6.Defs.Sec9
import all Z6.Proofs.ClockGeneratorNormalizedErrorBound
import all Z6.Proofs.ClockGeneratorInternalBondBoundAux3
import all Z6.Proofs.ClockGeneratorSeedMergerTermsAux
import Z6.Proofs.EntryEarlyPivotalAndSmallSeedEstimates

/-!
# Scalar and volume merger generator

The seed and exterior estimates give integrability of the two parts of the scalar generator test.
The lattice identity supplies differentiability at the chosen intensity. Uniqueness of the two
derivatives identifies the resulting errors with the residuals in the normalized estimate.
-/

public section

open MeasureTheory Filter
open Z6.TreeWitnesses (Site)
open scoped NNReal ENNReal Topology

namespace Z6

set_option linter.unusedVariables false in
theorem clock_scalar_and_volume_merger_generator_of_inputs
    (h_clock_generator_seed_merger_terms : ∀ (L : ℕ) (hL : 1 ≤ L) (β : ℝ≥0)
    (hβ0 : 0 < β) (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (φ : ℕ → ℝ) (hφ : BddAbove (Set.range fun N => |φ N|)),
    open Classical in
    let opposite (ω : Bond → Bool) (A : Set Site) :=
      finLift (fun F =>
        ∑' B : {B : Set Site // B ∈ clusters ω ∧ B ≠ A}, finLift (fun C =>
          ∑ b ∈ F, ∑ c ∈ C, ∑ e ∈ (TreeWitnesses.toBonds (F ∪ C).sym2).filter (fun e =>
            ω e = false ∧ ∃ u ∈ F, ∃ v ∈ C, e.val = s(u, v)),
            bondRate L e * clockDeficit L β (F ∪ C) 1 1 b c *
              φ (pivotalDist (Function.update ω e true) b c)) B.val) A
    let same (ω : Bond → Bool) (A : Set Site) :=
      finLift (fun F =>
        ∑ b ∈ F, ∑ c ∈ F, φ (pivotalDist ω b c) *
          (∫ η, ∑' C : clustersOff F η, (mergeRate L F C).toReal *
            finLift (fun C' => clockDeficit L β F 1 1 b c -
              clockDeficit L β (F ∪ C') 1 1 b c) C ∂percolationMeasure L β)) A
    let sameBound := clusterAverageReal L β (finLift fun F =>
      ∑ b ∈ F, ∑ c ∈ F, F18.mergerError L β F
        (fun C => F18.deficitChange L β F C 1 b c))
    let w (f : (Bond → Bool) → Set Site → ℝ) (ω : Bond → Bool) :=
      f ω (cluster ω 0) / ((cluster ω 0).encard : ℝ≥0∞).toReal
    Integrable (w opposite) (percolationMeasure L β) ∧
    Integrable (w same) (percolationMeasure L β) ∧
    Integrable (fun N : ℕ => (N : ℝ) * φ N) (clockMuH L β) ∧
    rootBracketReal L β opposite =
      switchingFactor L β * (∫ N, (N : ℝ) * φ N ∂clockMuH L β) ∧
    |-rootBracketReal L β same| ≤ (⨆ N, |φ N|) * sameBound)
    (h_clock_generator_fixed_seed_exterior_derivative : ∀ (L : ℕ) (hL : 1 ≤ L) (β : ℝ≥0)
    (hβ0 : 0 < β) (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (φ : ℕ → ℝ) (hφ : BddAbove (Set.range fun N => |φ N|)),
    let mixed (b : ℝ≥0) := F18.seedClockSum L β fun F _ x y N =>
      ENNReal.ofReal (clockDeficit L b F 1 1 x y) • Measure.dirac N
    let rootBound := clusterAverageReal L β (finLift fun F =>
      let f := fun A y => clockSigmaOne L β F A * momentDeletionIncrement L β F A 1 y
      ∑ b ∈ F, ∑ c ∈ F, F18.rootErrors L β F b c f f)
    let gaps (N : ℕ) := ∑ j ∈ Finset.range N, φ j
    Integrable φ (clockMuH L β) ∧ Integrable gaps (clockMuH L β) ∧
    Integrable (fun p : ℕ × ℕ × Site => φ p.1) (F18.sourceLaw L β) ∧
    (∀ b : ℝ≥0, (b : ℝ≥0∞) < criticalIntensity L → Integrable φ (mixed b)) ∧
    ∃ R : ℝ,
      HasDerivWithinAt (fun b : ℝ => ∫ N, φ N ∂mixed b.toNNReal)
        (cycleUnitU L β 3 * clockCycleSource L β φ +
          2 * flowG L β * chiReal L β * (∫ N, φ N ∂clockMuH L β) +
          2 * switchingFactor L β * (∫ N, gaps N ∂clockMuH L β) + R)
        (Set.Ici 0) (β : ℝ) ∧
      |R| ≤ (⨆ N, |φ N|) * rootBound)
    (h_clock_generator_internal_bond_bound : ∀ (L : ℕ) (hL : 1 ≤ L) (β : ℝ≥0)
    (hβ0 : 0 < β) (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (φ : ℕ → ℝ) (hφ : BddAbove (Set.range fun N => |φ N|)),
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
      clockScale L β * (clockDiscreteLip φ).toReal * G ^ 3 * χ ^ 4 * p.toReal)
    (h_clock_generator_raw_volume_equation : ∀ (L : ℕ) (hL : 1 ≤ L) (β : ℝ≥0)
    (hβ0 : 0 < β) (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (φ : ℕ → ℝ) (hφ : BddAbove (Set.range fun N => |φ N|)),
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
        clockScale L β * (clockDiscreteLip φ).toReal * G ^ 3 * χ ^ 4 * ζ * pairM.toReal)
    (h_clock_generator_lattice_integral_identities : ∀ (L : ℕ) (hL : 1 ≤ L) (β₁ β₂ : ℝ≥0)
    (hβ₁ : 0 < β₁) (hβ₁₂ : β₁ ≤ β₂) (hβ₂ : (β₂ : ℝ≥0∞) < criticalIntensity L)
    (φ : ℕ → ℝ) (hφ : BddAbove (Set.range fun N => |φ N|)),
    let H (b : ℝ) := ∫ N, φ N ∂clockMuH L b.toNNReal
    let M (b : ℝ) := ∫ N, φ N ∂(clockMuZH L b.toNNReal + clockMuK L b.toNNReal)
    let Hstep (b : ℝ≥0) := ∫ N, clockGeneratorTest φ N ∂clockMuH L b
    let Mstep (b : ℝ≥0) := ∫ N, clockGeneratorTest φ N ∂(clockMuZH L b + clockMuK L b)
    let Hrhs (b : ℝ≥0) :=
      2 * flowG L b * chiReal L b * H b + switchingFactor L b * Hstep b +
        cycleUnitU L b 3 * clockCycleSource L b φ
    let Mrhs (b : ℝ≥0) :=
      3 * flowG L b * chiReal L b * M b + switchingFactor L b * Mstep b +
        flowG L b * (volumeMoment L b 2).toReal * (1 + vRate L b / 3) * H b +
        cycleUnitU L b 3 * zetaReal L b * clockVolumeSource L b φ
    let RH (b : ℝ) := derivWithin H (Set.Ici 0) b - Hrhs b.toNNReal
    let RM (b : ℝ) := derivWithin M (Set.Ici 0) b - Mrhs b.toNNReal
    ∃ (C : ℝ) (m : ℕ), 0 < C ∧ volumeMoment L β₂ m < ⊤ ∧
      (∀ β ∈ Set.Icc β₁ β₂,
        let G := flowG L β
        let χ := chiReal L β
        let ζ := zetaReal L β
        Integrable φ (clockMuH L β) ∧ Integrable (clockGeneratorTest φ) (clockMuH L β) ∧
        Integrable (fun p : ℕ × ℕ × Site => φ p.1) (F18.sourceLaw L β) ∧
        Integrable φ (clockMuZH L β + clockMuK L β) ∧
        Integrable (clockGeneratorTest φ) (clockMuZH L β + clockMuK L β) ∧
        Integrable (fun p : ℕ × ℕ × Site => (p.2.1 : ℝ) / zetaReal L β * φ p.1)
          (F18.sourceLaw L β) ∧
        DifferentiableAt ℝ (fun b => Real.log (flowV L b)) (β : ℝ) ∧
        DifferentiableAt ℝ H (β : ℝ) ∧ DifferentiableAt ℝ M (β : ℝ) ∧
        |H β| + |M β| + |2 * G * χ * H β| + |3 * G * χ * M β| +
          |switchingFactor L β * Hstep β| + |switchingFactor L β * Mstep β| +
          |cycleUnitU L β 3 * clockCycleSource L β φ| +
          |cycleUnitU L β 3 * ζ * clockVolumeSource L β φ| +
          |G * (volumeMoment L β 2).toReal * (1 + vRate L β / 3) * H β| +
          |RH β| + |RM β| ≤ C * (volumeMoment L β₂ m).toReal) ∧
      IntervalIntegrable H volume (β₁ : ℝ) (β₂ : ℝ) ∧
      IntervalIntegrable M volume (β₁ : ℝ) (β₂ : ℝ) ∧
      IntervalIntegrable (fun b : ℝ => Hrhs b.toNNReal) volume (β₁ : ℝ) (β₂ : ℝ) ∧
      IntervalIntegrable (fun b : ℝ => Mrhs b.toNNReal) volume (β₁ : ℝ) (β₂ : ℝ) ∧
      IntervalIntegrable RH volume (β₁ : ℝ) (β₂ : ℝ) ∧
      IntervalIntegrable RM volume (β₁ : ℝ) (β₂ : ℝ) ∧
      H β₂ - H β₁ = (∫ b in (β₁ : ℝ)..(β₂ : ℝ), Hrhs b.toNNReal + RH b) ∧
      M β₂ - M β₁ = (∫ b in (β₁ : ℝ)..(β₂ : ℝ), Mrhs b.toNNReal + RM b))
    (h_clock_generator_normalized_error_bound : ∀ (Cb CopAbs : ℝ) (δ M_B c₀ : ℝ) (K K' : ℕ → ℝ) (hδ : δ ≤ 1e-8) (hc₀ : 0 < c₀) (hc₀₁ : c₀ ≤ 1)
    (rowLoss rowDecay rowWindow rowPower rowWidth : ℝ),
    ∃ c > (0 : ℝ),
    ∃ τe₀ > (0 : ℝ), ∀ τe : ℝ, 0 < τe → τe ≤ τe₀ →
    ∀ (Klook : ℝ) (profileOrder rowContactOrder rowMomentOrder rowTailOrder : ℕ)
      (Re ae rowRadius rowThreshold rowCut CI Cweak Cop Cprofile Cmark : ℝ) (Cform : ℕ → ℝ)
      (rowCutConst rowPairConst rowTailConst rowPivotalConst rowSourceConst rowTraceConst
        rowSplitConst rowEnvelopeConst : ℝ),
    ∃ C > (0 : ℝ), ∃ L₀ : ℕ, ∀ L ≥ L₀, ∀ T : ℝ,
      EntryStanding L δ (max 2 M_B) c₀ K K' T
          Cb CopAbs Klook profileOrder Cop Cprofile Cmark Cform CI Cweak τe Re ae
          rowLoss rowDecay rowWindow rowPower rowWidth rowContactOrder rowMomentOrder rowTailOrder
          rowRadius rowThreshold rowCut rowCutConst rowPairConst rowTailConst rowPivotalConst
          rowSourceConst rowTraceConst rowSplitConst rowEnvelopeConst →
      ClockStoppedBounds L δ M_B (entryS0 L) T →
      ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
        entryS0 L ≤ flowTime L β → flowTime L β ≤ T →
        ∀ φ : ℕ → ℝ, BddAbove (Set.range fun N => |φ N|) →
          let H (b : ℝ) := ∫ N, φ N ∂clockMuH L b.toNNReal
          let M (b : ℝ) := ∫ N, φ N ∂(clockMuZH L b.toNNReal + clockMuK L b.toNNReal)
          let Hstep (b : ℝ≥0) := ∫ N, clockGeneratorTest φ N ∂clockMuH L b
          let Mstep (b : ℝ≥0) := ∫ N, clockGeneratorTest φ N ∂(clockMuZH L b + clockMuK L b)
          let Hrhs (b : ℝ≥0) :=
            2 * flowG L b * chiReal L b * H b + switchingFactor L b * Hstep b +
              cycleUnitU L b 3 * clockCycleSource L b φ
          let Mrhs (b : ℝ≥0) :=
            3 * flowG L b * chiReal L b * M b + switchingFactor L b * Mstep b +
              flowG L b * (volumeMoment L b 2).toReal * (1 + vRate L b / 3) * H b +
              cycleUnitU L b 3 * zetaReal L b * clockVolumeSource L b φ
          let G := flowG L β
          let χ := chiReal L β
          let ζ := zetaReal L β
          let U₂ := cycleUnitU L β 2
          let RH := derivWithin H (Set.Ici 0) (β : ℝ) - Hrhs β
          let RM := derivWithin M (Set.Ici 0) (β : ℝ) - Mrhs β
          DifferentiableAt ℝ H (β : ℝ) ∧ DifferentiableAt ℝ M (β : ℝ) ∧
          DifferentiableAt ℝ (fun b => Real.log (flowV L b)) (β : ℝ) ∧
          Integrable φ (clockMuH L β) ∧ Integrable (clockGeneratorTest φ) (clockMuH L β) ∧
          Integrable (fun p : ℕ × ℕ × Site => φ p.1) (F18.sourceLaw L β) ∧
          Integrable φ (clockMuZH L β + clockMuK L β) ∧
          Integrable (clockGeneratorTest φ) (clockMuZH L β + clockMuK L β) ∧
          Integrable (fun p : ℕ × ℕ × Site => (p.2.1 : ℝ) / zetaReal L β * φ p.1)
            (F18.sourceLaw L β) ∧
          0 < G * χ ∧ 0 < U₂ ∧ 0 < ζ ∧ clockDiscreteLip φ < ⊤ ∧
          |RH| / (G * χ * U₂) + |RM| / (G * χ * U₂ * ζ) ≤
            C * flowLambda L β ^ c * ((⨆ N, |φ N|) + clockScale L β * (clockDiscreteLip φ).toReal)) :
    let equations (L : ℕ) (β : ℝ≥0) (φ : ℕ → ℝ) (RH RM : ℝ) : Prop :=
      let H (b : ℝ) := ∫ N, φ N ∂clockMuH L b.toNNReal
      let M (b : ℝ) := ∫ N, φ N ∂(clockMuZH L b.toNNReal + clockMuK L b.toNNReal)
      let Hstep (b : ℝ≥0) := ∫ N, clockGeneratorTest φ N ∂clockMuH L b
      let Mstep (b : ℝ≥0) := ∫ N, clockGeneratorTest φ N ∂(clockMuZH L b + clockMuK L b)
      let Hrhs (b : ℝ≥0) :=
        2 * flowG L b * chiReal L b * H b + switchingFactor L b * Hstep b +
          cycleUnitU L b 3 * clockCycleSource L b φ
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
      let pairH := pair (fun A B => Y A B * Md 1 A B)
      let pairM := pair (fun A B => Y A B * ((Z A + Z B) * Md 1 A B + Md 2 A B))
      Integrable φ (clockMuH L β) ∧ Integrable (clockGeneratorTest φ) (clockMuH L β) ∧
      Integrable (fun p : ℕ × ℕ × Site => φ p.1) (F18.sourceLaw L β) ∧
      Integrable φ (clockMuZH L β + clockMuK L β) ∧
      Integrable (clockGeneratorTest φ) (clockMuZH L β + clockMuK L β) ∧
      Integrable (fun p : ℕ × ℕ × Site => (p.2.1 : ℝ) / zetaReal L β * φ p.1)
        (F18.sourceLaw L β) ∧
      DifferentiableAt ℝ (fun b => Real.log (flowV L b)) (β : ℝ) ∧
      clockDiscreteLip φ < ⊤ ∧ pairH < ⊤ ∧ pairM < ⊤ ∧
      HasDerivWithinAt H (Hrhs β + RH) (Set.Ici 0) (β : ℝ) ∧
      HasDerivWithinAt M (Mrhs β + RM) (Set.Ici 0) (β : ℝ) ∧
      |RH| ≤ (⨆ N, |φ N|) * clockRhoH L β +
        clockScale L β * (clockDiscreteLip φ).toReal * G ^ 3 * χ ^ 4 * pairH.toReal ∧
      |RM| ≤ (⨆ N, |φ N|) * clockRhoM L β +
        clockScale L β * (clockDiscreteLip φ).toReal * G ^ 3 * χ ^ 4 * ζ * pairM.toReal
    (∀ L : ℕ, 1 ≤ L → ∀ β : ℝ≥0, 0 < β → (β : ℝ≥0∞) < criticalIntensity L →
      ∀ φ : ℕ → ℝ, BddAbove (Set.range fun N => |φ N|) →
        ∃ RH RM : ℝ, equations L β φ RH RM) ∧
    (∀ (δ M_B c₀ : ℝ) (K K' : ℕ → ℝ), δ ≤ 1e-8 → 0 < c₀ → c₀ ≤ 1 →
    ∀ (Cb CopAbs rowLoss rowDecay rowWindow rowPower rowWidth : ℝ),
    ∃ c > (0 : ℝ),
    ∃ τe₀ > (0 : ℝ), ∀ τe : ℝ, 0 < τe → τe ≤ τe₀ →
    ∀ (Klook : ℝ) (profileOrder rowContactOrder rowMomentOrder rowTailOrder : ℕ)
      (Re ae rowRadius rowThreshold rowCut CI Cweak Cop Cprofile Cmark : ℝ) (Cform : ℕ → ℝ)
      (rowCutConst rowPairConst rowTailConst rowPivotalConst rowSourceConst rowTraceConst
        rowSplitConst rowEnvelopeConst : ℝ),
    ∃ C > (0 : ℝ), ∃ L₀ : ℕ, ∀ L ≥ L₀, ∀ T : ℝ,
        EntryStanding L δ (max 2 M_B) c₀ K K' T
            Cb CopAbs Klook profileOrder Cop Cprofile Cmark Cform CI Cweak τe Re ae
            rowLoss rowDecay rowWindow rowPower rowWidth rowContactOrder rowMomentOrder rowTailOrder
            rowRadius rowThreshold rowCut rowCutConst rowPairConst rowTailConst rowPivotalConst
            rowSourceConst rowTraceConst rowSplitConst rowEnvelopeConst →
        ClockStoppedBounds L δ M_B (entryS0 L) T →
        ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
          entryS0 L ≤ flowTime L β → flowTime L β ≤ T →
          ∀ φ : ℕ → ℝ, BddAbove (Set.range fun N => |φ N|) →
            let G := flowG L β
            let χ := chiReal L β
            let ζ := zetaReal L β
            let U₂ := cycleUnitU L β 2
            0 < G * χ ∧ 0 < U₂ ∧ 0 < ζ ∧
            ∃ RH RM : ℝ, equations L β φ RH RM ∧
              |RH| / (G * χ * U₂) + |RM| / (G * χ * U₂ * ζ) ≤
                C * flowLambda L β ^ c * ((⨆ N, |φ N|) + clockScale L β * (clockDiscreteLip φ).toReal)) := by
  intro equations
  have exact_eq (L : ℕ) (hL : 1 ≤ L) (β : ℝ≥0) (hβ0 : 0 < β)
      (hβ : (β : ℝ≥0∞) < criticalIntensity L) (φ : ℕ → ℝ)
      (hφ : BddAbove (Set.range fun N => |φ N|)) : ∃ RH RM, equations L β φ RH RM := by
    obtain ⟨-, -, hN, -⟩ := h_clock_generator_seed_merger_terms L hL β hβ0 hβ φ hφ
    obtain ⟨hi, hgaps, hsrc, -⟩ :=
      h_clock_generator_fixed_seed_exterior_derivative L hL β hβ0 hβ φ hφ
    have hstep : Integrable (clockGeneratorTest φ) (clockMuH L β) :=
      hN.add (hgaps.const_mul (2 : ℝ))
    obtain ⟨-, hint, hlip, -, hpH, -, hb⟩ :=
      h_clock_generator_internal_bond_bound L hL β hβ0 hβ φ hφ
    obtain ⟨-, hm, hms, hmv, hv, -, hpM, RM, hdM, heM⟩ :=
      h_clock_generator_raw_volume_equation L hL β hβ0 hβ φ hφ
    obtain ⟨_, _, -, -, hpoint, -⟩ :=
      h_clock_generator_lattice_integral_identities L hL β β hβ0 le_rfl hβ φ hφ
    obtain ⟨-, -, -, -, -, -, -, hdH, -⟩ := hpoint β (Set.left_mem_Icc.mpr le_rfl)
    let H (b : ℝ) := ∫ N, φ N ∂clockMuH L b.toNNReal
    let main := 2 * flowG L β * chiReal L β * H β +
      switchingFactor L β * (∫ N, clockGeneratorTest φ N ∂clockMuH L β) +
      cycleUnitU L β 3 * clockCycleSource L β φ
    let RH := derivWithin H (Set.Ici 0) (β : ℝ) - main
    have hscalar := (Auxiliary633.scalar hL hβ0 hβ φ hφ hint).2
    refine ⟨RH, RM, hi, hstep, hsrc, hm, hms, hmv, hv, hlip, hpH, hpM, ?_, hdM,
      hscalar.trans (add_le_add le_rfl hb), heM⟩
    change HasDerivWithinAt H (main + RH) (Set.Ici 0) (β : ℝ)
    rw [show main + RH = derivWithin H (Set.Ici 0) (β : ℝ) by unfold RH; abel]
    exact hdH.differentiableWithinAt.hasDerivWithinAt
  refine ⟨exact_eq, ?_⟩
  intro δ M_B c₀ K K' hδ hc₀ hc₀₁ Cb CopAbs rowLoss rowDecay rowWindow rowPower rowWidth
  obtain ⟨c, hc, τ₀, hτ₀, hr⟩ := h_clock_generator_normalized_error_bound Cb CopAbs δ
    M_B c₀ K K' hδ hc₀ hc₀₁ rowLoss rowDecay rowWindow rowPower rowWidth
  refine ⟨c, hc, τ₀, hτ₀, ?_⟩
  intro τ ht ht' Klook po co mo to' Re ae rr rt rc CI Cweak Cop Cp Cm Cf
    Ccut Cpair Ctail Cpiv Csrc Ctrace Csplit Cenv
  obtain ⟨C, hC, L₀, hlarge⟩ := hr τ ht ht' Klook po co mo to' Re ae rr rt rc CI Cweak
    Cop Cp Cm Cf Ccut Cpair Ctail Cpiv Csrc Ctrace Csplit Cenv
  refine ⟨C, hC, max 1 L₀, ?_⟩
  intro L hL T hentry hstop β hβ ht₀ htT φ hφ G χ ζ U₂
  obtain ⟨hL, hL₀⟩ := max_le_iff.mp hL
  have hβ0 := Auxiliary593.pos_of_entry hL ((div_le_self (sq_nonneg (entryR L))
    (by norm_num : (1 : ℝ) ≤ 32)).trans ht₀)
  obtain ⟨-, -, -, -, -, -, -, -, -, hg, hu, hz, -, hbound⟩ :=
    hlarge L hL₀ T hentry hstop β hβ ht₀ htT φ hφ
  obtain ⟨RH, RM, heq⟩ := exact_eq L hL β hβ0 hβ φ hφ
  refine ⟨hg, hu, hz, RH, RM, heq, ?_⟩
  obtain ⟨-, -, -, -, -, -, -, -, -, -, hdH, hdM, -⟩ := heq
  -- On the nonnegative half-line both derivative values are unique.
  have huq := uniqueDiffOn_Ici (0 : ℝ) (β : ℝ) β.coe_nonneg
  rw [hdH.derivWithin huq, add_sub_cancel_left, hdM.derivWithin huq,
    add_sub_cancel_left] at hbound
  exact hbound

end Z6
