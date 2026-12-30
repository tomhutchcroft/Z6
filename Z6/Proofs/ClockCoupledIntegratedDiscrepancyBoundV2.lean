module

public import Mathlib
public import Z6.Defs.Sec3
public import Z6.Defs.Sec5
public import Z6.Defs.Sec6
public import Z6.Defs.Frontier
public import Z6.Combinatorics.PivotalMonotone
public import Z6.Foundations.EntryParameters
public import Z6.Foundations.SquareDiagram
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.Defs.EntryStanding
public import Z6.Defs.Sec7
public import Z6.Defs.Sec9
public import Z6.Defs.Sec10
public import Z6.External.Russo
public import Z6.Combinatorics.PivotalOrder
import Z6.Proofs.ClockCoupledIntegratedDiscrepancyBoundAux
import Z6.Proofs.ClockCoupledIntegratedDiscrepancyBoundAltAux
import Z6.Proofs.DecoratedCycleGeometricClockTransferAux
import Z6.Proofs.LargeContactLowFrequencyCap
import Z6.Proofs.SpatialClockDiscrepancyImproperIntegralConvergesAux2

/-! # Coupled integrated clock discrepancies -/

public section

open MeasureTheory Filter
open Z6.TreeWitnesses (Site)
open scoped NNReal ENNReal BigOperators ContDiff Pointwise Topology

namespace Z6

open Auxiliary708

set_option linter.unusedVariables false in
theorem clock_coupled_integrated_discrepancy_bound_of_inputs_v2
    (h_clock_filtered_volume_clock_cauchy_schwarz :
      ∀ (Cb CopAbs : ℝ) (δ M_B c₀ : ℝ) (K K' : ℕ → ℝ) (hδ : δ ≤ 1e-8) (hc₀ : 0 < c₀) (hc₀₁ : c₀ ≤ 1) (q : ℕ)
    (hq : IsClockCutOrder q) (Ce : ℝ) (rowLoss rowDecay rowWindow rowPower rowWidth : ℝ),
    ∃ c > (0 : ℝ),
    ∃ powers : List (ℝ≥0 × Set.Ici (1 : ℝ) × Set.Ioi (0 : ℝ)),
    ∃ τe₀ > (0 : ℝ), ∀ τe : ℝ, 0 < τe → τe ≤ τe₀ →
    ∀ (Klook : ℝ) (rowContactOrder rowMomentOrder rowTailOrder : ℕ)
      (Re ae rowRadius rowThreshold rowCut CI Cweak Cop Cprofile Cmark : ℝ) (Cform : ℕ → ℝ)
      (rowCutConst rowPairConst rowTailConst rowPivotalConst rowSourceConst rowTraceConst
        rowSplitConst rowEnvelopeConst : ℝ),
    ∀ profileOrder : ℕ, 1 ≤ profileOrder →
      ∃ C > (0 : ℝ), ∃ E : List ClockErrorTerm,
      E.map (fun e => (e.power, e.base, e.exponent)) = powers ∧
      (∀ e ∈ E, 0 ≤ e.coefficient) ∧
      (∀ a ∈ E, (a.exponent : ℝ) = c) ∧
      ∃ L₀ : ℕ, ∀ L ≥ L₀, ∀ T : ℝ,
      EntryStanding L δ (max 2 M_B) c₀ K K' T
          Cb CopAbs Klook profileOrder Cop Cprofile Cmark Cform CI Cweak τe Re ae
          rowLoss rowDecay rowWindow rowPower rowWidth rowContactOrder rowMomentOrder rowTailOrder
          rowRadius rowThreshold rowCut rowCutConst rowPairConst rowTailConst rowPivotalConst
          rowSourceConst rowTraceConst rowSplitConst rowEnvelopeConst →
      ClockStoppedBounds L δ M_B (entryS0 L) T →
      EntryStrictVariance Ce L →
      EntryPositiveLosses L →
      ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
        entryS0 L ≤ flowTime L β → flowTime L β ≤ T →
        ∀ m ≥ 3 * q + 10,
          let lam := flowLambda L β
          let n := clockScale L β
          let W (N : ℕ) := clockFilter m (fun z : ℝ => clockTest n z N)
          let H := ∫ N, W N ∂clockH L β
          let V (Z : ℝ) (N : ℕ) := (Z - scaledClock n N) ^ 2 * W N
          let f (p : Finset Site × ℕ) := (normalizedVolume L β p.1 - scaledClock n p.2) * W p.2
          let μ := ENNReal.ofReal ((cycleUnitU L β 2)⁻¹) • clockSeedH L β
          Integrable f μ ∧ Integrable W (clockH L β) ∧
          Integrable (fun p : Finset Site × ℕ =>
            V (normalizedVolume L β p.1) p.2) (clockClosureMeasure L β) ∧
          |∫ p, f p ∂μ| ≤ Real.sqrt (H * clockClosure L β V) ∧
          Real.sqrt (H * clockClosure L β V) ≤
            C * clockFilterKernel m 1 / (m : ℝ) ^ (5 / 2 : ℝ) + clockAdmissibleError E m lam)
    (h_clock_filtered_exterior_volume_and_displacement :
      ∀ (Cb CopAbs : ℝ) (δ M_B c₀ : ℝ) (K K' : ℕ → ℝ) (hδ : δ ≤ 1e-8) (hc₀ : 0 < c₀) (hc₀₁ : c₀ ≤ 1) (q : ℕ)
    (hq : IsClockCutOrder q) (Ce : ℝ) (rowLoss rowDecay rowWindow rowPower rowWidth : ℝ),
    ∃ c > (0 : ℝ),
    ∃ powers : List (ℝ≥0 × Set.Ici (1 : ℝ) × Set.Ioi (0 : ℝ)),
    ∃ τe₀ > (0 : ℝ), ∀ τe : ℝ, 0 < τe → τe ≤ τe₀ →
    ∀ (Klook : ℝ) (rowContactOrder rowMomentOrder rowTailOrder : ℕ)
      (Re ae rowRadius rowThreshold rowCut CI Cweak Cop Cprofile Cmark : ℝ) (Cform : ℕ → ℝ)
      (rowCutConst rowPairConst rowTailConst rowPivotalConst rowSourceConst rowTraceConst
        rowSplitConst rowEnvelopeConst : ℝ),
    ∀ profileOrder : ℕ, 1 ≤ profileOrder →
      ∃ C > (0 : ℝ), ∃ E : List ClockErrorTerm,
      E.map (fun e => (e.power, e.base, e.exponent)) = powers ∧
      (∀ e ∈ E, 0 ≤ e.coefficient) ∧
      (∀ a ∈ E, (a.exponent : ℝ) = c) ∧
      ∃ L₀ : ℕ, ∀ L ≥ L₀, ∀ T : ℝ,
      EntryStanding L δ (max 2 M_B) c₀ K K' T
          Cb CopAbs Klook profileOrder Cop Cprofile Cmark Cform CI Cweak τe Re ae
          rowLoss rowDecay rowWindow rowPower rowWidth rowContactOrder rowMomentOrder rowTailOrder
          rowRadius rowThreshold rowCut rowCutConst rowPairConst rowTailConst rowPivotalConst
          rowSourceConst rowTraceConst rowSplitConst rowEnvelopeConst →
      ClockStoppedBounds L δ M_B (entryS0 L) T →
      EntryStrictVariance Ce L →
      EntryPositiveLosses L →
      ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
        entryS0 L ≤ flowTime L β → flowTime L β ≤ T →
        ∀ m ≥ 3 * q + 10,
          let lam := flowLambda L β
          let n := clockScale L β
          let W (N : ℕ) := clockFilter m (fun z : ℝ => clockTest n z N)
          let Y (p : (Finset Site × Finset Bond) × ℕ × Site × Site) :=
            ‖clockDisplacement L β p.2.2.1 p.2.2.2‖ ^ 2 * W p.2.1
          Integrable W (clockK L β) ∧ Integrable Y (clockLabelledMeasure L β) ∧
          (∫ N, W N ∂clockK L β) +
              (∫ p, Y p ∂clockLabelledMeasure L β) / cycleUnitU L β 2 ≤
            C * clockFilterKernel m 1 / (m : ℝ) ^ 3 + clockAdmissibleError E m lam)
    (h_clock_filtered_integrated_transport_identity :
      ∀ (Cb CopAbs : ℝ) (δ M_B c₀ : ℝ) (K K' : ℕ → ℝ) (hδ : δ ≤ 1e-8) (hc₀ : 0 < c₀) (hc₀₁ : c₀ ≤ 1) (q : ℕ)
    (hq : IsClockCutOrder q) (Ce : ℝ) (Cboundary ℓ₀ : ℝ)
    (rowLoss rowDecay rowWindow rowPower rowWidth : ℝ),
    ∃ τe₀ > (0 : ℝ), ∀ τe : ℝ, 0 < τe → τe ≤ τe₀ →
    ∀ (earlyCut : ℝ) (earlyErr : ℝ) (Cfixed : ℝ),
    ∃ c > (0 : ℝ),
    ∃ powers : List (ℝ≥0 × Set.Ici (1 : ℝ) × Set.Ioi (0 : ℝ)),
    ∀ (Klook : ℝ) (rowContactOrder rowMomentOrder rowTailOrder : ℕ)
      (Re ae rowRadius rowThreshold rowCut CI Cweak Cop Cprofile Cmark : ℝ) (Cform : ℕ → ℝ)
      (rowCutConst rowPairConst rowTailConst rowPivotalConst rowSourceConst rowTraceConst
        rowSplitConst rowEnvelopeConst : ℝ),
    ∀ profileOrder : ℕ, 1 ≤ profileOrder →
      ∃ C > (0 : ℝ), ∃ E : List ClockErrorTerm,
      E.map (fun e => (e.power, e.base, e.exponent)) = powers ∧
      (∀ e ∈ E, 0 ≤ e.coefficient) ∧
      (∀ a ∈ E, (a.exponent : ℝ) = c) ∧
      ∃ L₀ : ℕ, ∀ L ≥ L₀, ∀ T : ℝ,
      EntryStanding L δ (max 2 M_B) c₀ K K' T
          Cb CopAbs Klook profileOrder Cop Cprofile Cmark Cform CI Cweak τe Re ae
          rowLoss rowDecay rowWindow rowPower rowWidth rowContactOrder rowMomentOrder rowTailOrder
          rowRadius rowThreshold rowCut rowCutConst rowPairConst rowTailConst rowPivotalConst
          rowSourceConst rowTraceConst rowSplitConst rowEnvelopeConst →
      ClockStoppedBounds L δ M_B (entryS0 L) T →
      EntryStrictVariance Ce L →
      EntryPositiveLosses L →
      EntryFixedRank Cboundary (clockMaxRank q) (1 / 2) earlyCut earlyErr 1 Cfixed L →
      ∀ βs βt : ℝ≥0, βs ≤ βt → (βt : ℝ≥0∞) < criticalIntensity L →
        entryS0 L ≤ flowTime L βs → flowTime L βt ≤ T - 1 →
        let s := flowTime L βs
        let t := flowTime L βt
        let weight (b : ℝ) := flowLambda L b * (flowG L b * chiReal L b)
        let ℓ := F18.weightedTimeIntegral L s t (fun _ => 1)
        ℓ ≤ ℓ₀ →
        ∀ m ≥ 3 * q + 10,
          let K₁ (z : ℝ) := 2 * ∫ r in (0 : ℝ)..1, (1 - r) * clockRadialKernel z r
          let boundary (z : ℝ) := K₁ z + deriv K₁ z
          let JM₀ := F18.weightedTimeIntegral L s t (fun b => clockMCirc L b (0 : ℝ) - clockMCircProfile 0)
          let JH := clockIntegralH L s t
          let stationary (z : ℝ) := clockHProfile z + clockMCircProfile z + deriv clockHProfile z
          let HMd (b : ℝ≥0) (z : ℝ) :=
            clockMTransform L b z + deriv (clockHTransform L b) z
          let test (b : ℝ≥0) := clockFilter m (HMd b)
          let main := clockFilter m boundary * JH + clockFilterKappa m * JM₀ + ℓ * clockFilter m stationary
          (∀ b ∈ Set.Icc βs βt, ContDiffAt ℝ (↑(m + 1) : WithTop ℕ∞)
            (clockHTransform L b : ℝ → ℝ) (1 / 4) ∧ ContDiffAt ℝ (m : ℕ) (HMd b) (1 / 4)) ∧
          ContDiffAt ℝ (↑(m + 1) : WithTop ℕ∞) K₁ (1 / 4) ∧
          ContDiffAt ℝ (m : ℕ) boundary (1 / 4) ∧
          ContDiffAt ℝ (m : ℕ) stationary (1 / 4) ∧
          IntervalIntegrable weight volume (βs : ℝ) (βt : ℝ) ∧
          IntervalIntegrable (fun b => weight b * test b.toNNReal) volume (βs : ℝ) (βt : ℝ) ∧
          IntervalIntegrable (fun b => weight b * clockDiscrepancyH L b.toNNReal) volume (βs : ℝ) (βt : ℝ) ∧
          IntervalIntegrable (fun b => weight b * (clockMCirc L b.toNNReal (0 : ℝ) - clockMCircProfile 0))
            volume (βs : ℝ) (βt : ℝ) ∧
          |F18.weightedTimeIntegral L s t test - main| ≤ clockAdmissibleError E m (flowLambda L βs) ∧
          (∀ z ∈ Set.Icc (0 : ℝ) (1 / 2),
            DifferentiableAt ℝ (clockHProfile : ℝ → ℝ) z ∧
            Integrable (fun r => (1 + 2 * r) * clockRadialKernel z r) clockRadialMeasure ∧
            stationary z = ∫ r, (1 + 2 * r) * clockRadialKernel z r ∂clockRadialMeasure) ∧
          |clockFilter m stationary| ≤ C * clockFilterKernel m 1 / (m : ℝ) ^ 3)
    (h_clock_integrated_scalar_transport :
      ∀ (Cb CopAbs : ℝ) (δ M_B c₀ : ℝ) (K K' : ℕ → ℝ) (hδ : δ ≤ 1e-8) (hc₀ : 0 < c₀) (hc₀₁ : c₀ ≤ 1) (q : ℕ)
    (hq : IsClockCutOrder q) (Ce : ℝ) (Cboundary : ℝ) (rowLoss rowDecay rowWindow rowPower rowWidth : ℝ),
    ∃ τe₀ > (0 : ℝ), ∀ τe : ℝ, 0 < τe → τe ≤ τe₀ →
    ∀ (earlyCut : ℝ) (earlyErr : ℝ) (Cfixed : ℝ),
    ∃ c > (0 : ℝ),
    ∀ (Klook : ℝ) (rowContactOrder rowMomentOrder rowTailOrder : ℕ)
      (Re ae rowRadius rowThreshold rowCut CI Cweak Cop Cprofile Cmark : ℝ) (Cform : ℕ → ℝ)
      (rowCutConst rowPairConst rowTailConst rowPivotalConst rowSourceConst rowTraceConst
        rowSplitConst rowEnvelopeConst : ℝ),
    ∀ profileOrder : ℕ, 1 ≤ profileOrder → ∃ C > (0 : ℝ), ∃ L₀ : ℕ, ∀ L ≥ L₀, ∀ T : ℝ,
      EntryStanding L δ (max 2 M_B) c₀ K K' T
          Cb CopAbs Klook profileOrder Cop Cprofile Cmark Cform CI Cweak τe Re ae
          rowLoss rowDecay rowWindow rowPower rowWidth rowContactOrder rowMomentOrder rowTailOrder
          rowRadius rowThreshold rowCut rowCutConst rowPairConst rowTailConst rowPivotalConst
          rowSourceConst rowTraceConst rowSplitConst rowEnvelopeConst →
      ClockStoppedBounds L δ M_B (entryS0 L) T →
      EntryStrictVariance Ce L →
      EntryPositiveLosses L →
      EntryFixedRank Cboundary (clockMaxRank q) (1 / 2) earlyCut earlyErr 1 Cfixed L →
      ∀ βs βt : ℝ≥0, βs ≤ βt → (βt : ℝ≥0∞) < criticalIntensity L →
        entryS0 L ≤ flowTime L βs → flowTime L βt ≤ T - 1 →
        let s := flowTime L βs
        let t := flowTime L βt
        let h (z : ℝ) (b : ℝ≥0) := clockHTransform L b z - clockHProfile z
        let m (z : ℝ) (b : ℝ≥0) := clockMCirc L b z - clockMCircProfile z
        let JH (z : ℝ) := F18.weightedTimeIntegral L s t (h z)
        let JM (z : ℝ) := F18.weightedTimeIntegral L s t (m z)
        let weight (b : ℝ) := flowLambda L b * (flowG L b * chiReal L b)
        let K₁ (z : ℝ) := 2 * ∫ r in (0 : ℝ)..1, (1 - r) * clockRadialKernel z r
        let K₂ (z : ℝ) := 2 * ∫ r in (0 : ℝ)..1, r * clockRadialKernel z r
        ∀ z ∈ Set.Icc (0 : ℝ) (1 / 2),
          IntervalIntegrable (fun b => weight b * h z b.toNNReal) volume (βs : ℝ) (βt : ℝ) ∧
          IntervalIntegrable (fun b => weight b * m z b.toNNReal) volume (βs : ℝ) (βt : ℝ) ∧
          DifferentiableAt ℝ JH z ∧ DifferentiableAt ℝ K₁ z ∧
          |JH z - K₁ z * JH 0| ≤ C * z * flowLambda L βs ^ c ∧
          |JM z - K₂ z * JM 0| ≤ C * z * flowLambda L βs ^ c ∧
          |deriv JH z - deriv K₁ z * JH 0| ≤ C * flowLambda L βs ^ c)
    (h_clock_joint_volume_and_clock_derivative :
      ∀ (L : ℕ) (hL : 1 ≤ L) (β : ℝ≥0)
    (hβ₀ : 0 < β) (hβ : (β : ℝ≥0∞) < criticalIntensity L),
    ∀ (𝕜 : Type) (_ : RCLike 𝕜) (z : 𝕜),
      let n := clockScale L β
      ((∃ x ∈ Set.Icc (0 : ℝ) n, z = (x : 𝕜)) ∨ ‖z - 1 / 4‖ ≤ 1 / 8) →
      let f (p : Finset Site × ℕ) :=
        ((normalizedVolume L β p.1 - scaledClock n p.2 : ℝ) : 𝕜) * clockTest n z p.2
      let μ := ENNReal.ofReal ((cycleUnitU L β 2)⁻¹) • clockSeedH L β
      let H : 𝕜 → 𝕜 := clockHTransform L β
      let ez := clockTest n z
      0 < n ∧ 0 < cycleUnitU L β 2 ∧
      DifferentiableAt 𝕜 H z ∧
      Integrable f μ ∧ Integrable ez (clockH L β) ∧
      Integrable ez (clockK L β) ∧ Integrable ez (clockM L β) ∧
      (∫ p, f p ∂μ) =
        clockMTransform L β z - (∫ N, ez N ∂clockK L β) +
          (1 - z / (n : 𝕜)) * deriv H z)
    (h_clock_geometric_derivative_and_integrated_correction :
      ∀ (Cb CopAbs : ℝ) (δ M_B c₀ ℓ₀ Ce : ℝ) (K K' : ℕ → ℝ) (hδ : δ ≤ 1e-8) (hc₀ : 0 < c₀) (hc₀₁ : c₀ ≤ 1)
    (q : ℕ) (hq : IsClockCutOrder q) (rowLoss rowDecay rowWindow rowPower rowWidth : ℝ),
    ∃ τe₀ > (0 : ℝ), ∀ τe : ℝ, 0 < τe → τe ≤ τe₀ →
    ∀ (Klook : ℝ) (profileOrder rowContactOrder rowMomentOrder rowTailOrder : ℕ)
      (Re ae rowRadius rowThreshold rowCut CI Cweak Cop Cprofile Cmark : ℝ) (Cform : ℕ → ℝ)
      (rowCutConst rowPairConst rowTailConst rowPivotalConst rowSourceConst rowTraceConst
        rowSplitConst rowEnvelopeConst : ℝ),
    ∃ C > (0 : ℝ), ∃ Eg : List ClockErrorTerm,
      ∀ E : List ClockErrorTerm, ∃ E' : List ClockErrorTerm,
      ∃ L₀ : ℕ, ∀ L ≥ L₀, ∀ T : ℝ,
      EntryStanding L δ (max 2 M_B) c₀ K K' T
          Cb CopAbs Klook profileOrder Cop Cprofile Cmark Cform CI Cweak τe Re ae
          rowLoss rowDecay rowWindow rowPower rowWidth rowContactOrder rowMomentOrder rowTailOrder
          rowRadius rowThreshold rowCut rowCutConst rowPairConst rowTailConst rowPivotalConst
          rowSourceConst rowTraceConst rowSplitConst rowEnvelopeConst →
      ClockStoppedBounds L δ M_B (entryS0 L) T →
      EntryStrictVariance Ce L →
      ∀ βs βt : ℝ≥0, βs ≤ βt → (βt : ℝ≥0∞) < criticalIntensity L →
        entryS0 L ≤ flowTime L βs → flowTime L βt ≤ T - 1 →
        let s := flowTime L βs
        let t := flowTime L βt
        let weight (b : ℝ) := flowLambda L b * (flowG L b * chiReal L b)
        let ℓ := F18.weightedTimeIntegral L s t (fun _ => 1)
        ℓ ≤ ℓ₀ →
        ∀ m ≥ 3 * q + 10,
          let geo (b : ℝ≥0) (z : ℝ) :=
            (z / clockScale L b) * deriv (clockHTransform L b : ℝ → ℝ) z
          let geoF (b : ℝ≥0) := clockFilter m (geo b)
          let err (b : ℝ≥0) := clockAdmissibleError E m (flowLambda L b)
          let S := Set.range (fun b : Set.Icc βs βt => (clockScale L b.val)⁻¹)
          (∀ b ∈ Set.Icc βs βt,
            let n := clockScale L b
            let H : ℂ → ℂ := clockHTransform L b
            1 ≤ n ∧ clockH L b Set.univ < ⊤ ∧
            ContDiffAt ℝ (m : ℕ) (geo b) (1 / 4) ∧
            ∀ z ∈ Metric.closedBall (1 / 4 : ℂ) (1 / 8),
              DifferentiableAt ℂ H z ∧
              (∀ N : ℕ, ((N : ℝ) / n) * ‖1 - z / (n : ℂ)‖ ^ (N - 1) ≤ C) ∧
              ‖z * deriv H z‖ ≤ C * clockHTransform L b (0 : ℝ)) ∧
          BddAbove S ∧
          IntervalIntegrable weight volume (βs : ℝ) (βt : ℝ) ∧
          IntervalIntegrable (fun b => weight b * geoF b.toNNReal) volume (βs : ℝ) (βt : ℝ) ∧
          IntervalIntegrable (fun b => weight b * err b.toNNReal) volume (βs : ℝ) (βt : ℝ) ∧
          |F18.weightedTimeIntegral L s t geoF| ≤ C * 8 ^ m * sSup S ∧
          C * 8 ^ m * sSup S ≤ clockAdmissibleError Eg m (flowLambda L βs) ∧
          F18.weightedTimeIntegral L s t err ≤ clockAdmissibleError E' m (flowLambda L βs))
    (h_clock_boundary_kernels_filtered_coupling_identity :
      ∀ (m : ℕ) (hm : 1 ≤ m),
    let K₁ (z : ℝ) := 2 * ∫ r in (0 : ℝ)..1, (1 - r) * clockRadialKernel z r
    let K₂ (z : ℝ) := 2 * ∫ r in (0 : ℝ)..1, r * clockRadialKernel z r
    let βm := 2 * ∫ r in (0 : ℝ)..1, (1 - r) * (1 + 2 * r) * clockFilterKernel m r
    (∀ z : ℝ, -1 < z →
      DifferentiableAt ℝ K₁ z ∧
      IntervalIntegrable (fun r => (1 - r) * (1 + 2 * r) * clockRadialKernel z r) volume 0 1 ∧
      deriv K₁ z + K₁ z + K₂ z =
        2 * ∫ r in (0 : ℝ)..1, (1 - r) * (1 + 2 * r) * clockRadialKernel z r) ∧
    ContDiffAt ℝ (m : ℕ) (fun z => K₁ z + deriv K₁ z) (1 / 4) ∧
    IntervalIntegrable (fun r => (1 - r) * (1 + 2 * r) * clockFilterKernel m r) volume 0 1 ∧
    clockFilter m (fun z => K₁ z + deriv K₁ z) = -clockFilterKappa m + βm ∧
    0 ≤ βm ∧ βm ≤ 3 * clockFilterAlpha m)
    (h_clock_filtered_boundary_coefficient_bounds :
      ∀ (m : ℕ) (hm : 1 ≤ m),
    let K₁ (z : ℝ) := 2 * ∫ r in (0 : ℝ)..1, (1 - r) * clockRadialKernel z r
    let K₂ (z : ℝ) := 2 * ∫ r in (0 : ℝ)..1, r * clockRadialKernel z r
    let F := clockFilterKernel m 1
    let α := clockFilterAlpha m
    let κ := clockFilterKappa m
    ContDiffAt ℝ (m : ℕ) K₁ (1 / 4) ∧ ContDiffAt ℝ (m : ℕ) K₂ (1 / 4) ∧
    α = clockFilter m K₁ ∧ κ = clockFilter m K₂ ∧
    2 * F / (((m : ℝ) + 1) * ((m : ℝ) + 2)) ≤ α ∧
    α ≤ 25 * F / (8 * ((m : ℝ) + 1) * ((m : ℝ) + 2)) ∧
    8 * F / (5 * ((m : ℝ) + 2)) ≤ κ ∧
    κ ≤ 5 * F / (2 * ((m : ℝ) + 2)) ∧ α / κ ≤ 2 / ((m : ℝ) + 1))
    (h_clock_admissible_error_operations :
      ∀ (e e' : List ClockErrorTerm)
    (p : ℝ≥0) (A : Set.Ici (1 : ℝ)),
    ∃ eAdd ePow eExp eSqrt : List ClockErrorTerm,
      ∀ m : ℕ, 1 ≤ m → ∀ x : ℝ, 0 < x →
        let E := clockAdmissibleError e m x
        let E' := clockAdmissibleError e' m x
        E + E' ≤ clockAdmissibleError eAdd m x ∧
        (m : ℝ) ^ (p : ℝ) * E ≤ clockAdmissibleError ePow m x ∧
        (A : ℝ) ^ m * E ≤ clockAdmissibleError eExp m x ∧
        (0 ≤ E → Real.sqrt E ≤ clockAdmissibleError eSqrt m x))
    (Cb CopAbs : ℝ) (δ M_B c₀ : ℝ) (K K' : ℕ → ℝ) (hδ : δ ≤ 1e-8) (hc₀ : 0 < c₀) (hc₀₁ : c₀ ≤ 1) (q : ℕ)
    (hq : IsClockCutOrder q) (Ce : ℝ) (Cboundary ℓ₀ : ℝ)
    (rowLoss rowDecay rowWindow rowPower rowWidth : ℝ) :
    ∃ τe₀ > (0 : ℝ), ∀ τe : ℝ, 0 < τe → τe ≤ τe₀ →
    ∀ (earlyCut : ℝ) (earlyErr : ℝ) (Cfixed : ℝ),
    ∃ c > (0 : ℝ),
    ∃ powers : List (ℝ≥0 × Set.Ici (1 : ℝ) × Set.Ioi (0 : ℝ)),
    ∀ (Klook : ℝ) (rowContactOrder rowMomentOrder rowTailOrder : ℕ)
      (Re ae rowRadius rowThreshold rowCut CI Cweak Cop Cprofile Cmark : ℝ) (Cform : ℕ → ℝ)
      (rowCutConst rowPairConst rowTailConst rowPivotalConst rowSourceConst rowTraceConst
        rowSplitConst rowEnvelopeConst : ℝ),
    ∀ profileOrder : ℕ, 1 ≤ profileOrder →
      ∃ C > (0 : ℝ), ∃ E : List ClockErrorTerm,
      E.map (fun e => (e.power, e.base, e.exponent)) = powers ∧
      (∀ e ∈ E, 0 ≤ e.coefficient) ∧
      (∀ a ∈ E, (a.exponent : ℝ) = c) ∧
      ∃ L₀ : ℕ, ∀ L ≥ L₀, ∀ T : ℝ,
      EntryStanding L δ (max 2 M_B) c₀ K K' T
          Cb CopAbs Klook profileOrder Cop Cprofile Cmark Cform CI Cweak τe Re ae
          rowLoss rowDecay rowWindow rowPower rowWidth rowContactOrder rowMomentOrder rowTailOrder
          rowRadius rowThreshold rowCut rowCutConst rowPairConst rowTailConst rowPivotalConst
          rowSourceConst rowTraceConst rowSplitConst rowEnvelopeConst →
      ClockStoppedBounds L δ M_B (entryS0 L) T →
      EntryStrictVariance Ce L →
      EntryPositiveLosses L →
      EntryFixedRank Cboundary (clockMaxRank q) (1 / 2) earlyCut earlyErr 1 Cfixed L →
      ∀ βs βt : ℝ≥0, βs ≤ βt → (βt : ℝ≥0∞) < criticalIntensity L →
        entryS0 L ≤ flowTime L βs → flowTime L βt ≤ T - 1 →
        let s := flowTime L βs
        let t := flowTime L βt
        let weight (b : ℝ) := flowLambda L b * (flowG L b * chiReal L b)
        let ℓ := F18.weightedTimeIntegral L s t (fun _ => 1)
        ℓ ≤ ℓ₀ →
        IntervalIntegrable weight volume (βs : ℝ) (βt : ℝ) ∧
        IntervalIntegrable (fun b => weight b * clockDiscrepancyH L b.toNNReal) volume (βs : ℝ) (βt : ℝ) ∧
        IntervalIntegrable (fun b => weight b * clockDiscrepancyD L b.toNNReal) volume (βs : ℝ) (βt : ℝ) ∧
        ∀ m ≥ 3 * q + 10,
          |clockIntegralD L s t| ≤ C / (m : ℝ) * |clockIntegralH L s t| +
            C * ℓ / (m : ℝ) ^ (3 / 2 : ℝ) + clockAdmissibleError E m (flowLambda L βs) := by
  obtain ⟨_, _, powersCS, τCS, hτCS, hCS⟩ :=
    h_clock_filtered_volume_clock_cauchy_schwarz Cb CopAbs δ M_B c₀ K K' hδ hc₀ hc₀₁ q hq Ce
      rowLoss rowDecay rowWindow rowPower rowWidth
  obtain ⟨_, _, powersK, τK, hτK, hK⟩ :=
    h_clock_filtered_exterior_volume_and_displacement Cb CopAbs δ M_B c₀ K K' hδ hc₀ hc₀₁ q hq Ce
      rowLoss rowDecay rowWindow rowPower rowWidth
  obtain ⟨τT, hτT, hTransport⟩ :=
    h_clock_filtered_integrated_transport_identity Cb CopAbs δ M_B c₀ K K' hδ hc₀ hc₀₁ q hq Ce
      Cboundary ℓ₀ rowLoss rowDecay rowWindow rowPower rowWidth
  obtain ⟨τS, hτS, hScalar⟩ :=
    h_clock_integrated_scalar_transport Cb CopAbs δ M_B c₀ K K' hδ hc₀ hc₀₁ q hq Ce
      Cboundary rowLoss rowDecay rowWindow rowPower rowWidth
  -- Integrate a unit-coefficient majorant whose powers are already fixed.
  let U := (powersCS ++ powersK).map unitError
  let G : List ClockErrorTerm := [unitError (0, ⟨8, by norm_num⟩, ⟨1, by norm_num⟩)]
  obtain ⟨τG, hτG, hGeo⟩ :=
    h_clock_geometric_derivative_and_integrated_correction Cb CopAbs δ M_B c₀ ℓ₀ Ce K K'
      hδ hc₀ hc₀₁ q hq rowLoss rowDecay rowWindow rowPower rowWidth
  obtain ⟨A, hA, Lscale, hScale⟩ := Auxiliary663.scales δ (max 2 M_B) c₀ K K' hc₀ hc₀₁
  refine ⟨min τG (min (min τCS τK) (min τT τS)),
    lt_min hτG (lt_min (lt_min hτCS hτK) (lt_min hτT hτS)), ?_⟩
  intro τe hτe hτle earlyCut earlyErr Cfixed
  obtain ⟨hτg, hτle⟩ := le_min_iff.mp hτle
  have hτa := (le_min_iff.mp (le_min_iff.mp hτle).1).1
  have hτb := (le_min_iff.mp (le_min_iff.mp hτle).1).2
  have hτc := (le_min_iff.mp (le_min_iff.mp hτle).2).1
  have hτd := (le_min_iff.mp (le_min_iff.mp hτle).2).2
  obtain ⟨_, _, powersT, hTransport⟩ :=
    hTransport τe hτe hτc earlyCut earlyErr Cfixed
  obtain ⟨_, _, hScalar⟩ := hScalar τe hτe hτd earlyCut earlyErr Cfixed
  let V := powersT.map unitError
  let Q := G ++ (U ++ V)
  obtain ⟨_, Qp, _, _, hQp⟩ :=
    h_clock_admissible_error_operations Q [] 1 ⟨1, le_rfl⟩
  obtain ⟨_, _, Qexp, _, hQexp⟩ :=
    h_clock_admissible_error_operations Qp [] 0 ⟨5, by norm_num⟩
  obtain ⟨η, hη⟩ := common_exponent Qexp
  refine ⟨η, η.property, Qexp.map (fun e => (e.power, e.base, η)), ?_⟩
  intro Klook rowContactOrder rowMomentOrder rowTailOrder Re ae rowRadius rowThreshold rowCut
    CI Cweak Cop Cprofile Cmark Cform rowCutConst rowPairConst rowTailConst rowPivotalConst
    rowSourceConst rowTraceConst rowSplitConst rowEnvelopeConst profileOrder hprofile
  obtain ⟨Ccs, hCcs, Ecs, hEcs, _, _, Lcs, hCS⟩ :=
    hCS τe hτe hτa Klook rowContactOrder rowMomentOrder rowTailOrder Re ae rowRadius rowThreshold
      rowCut CI Cweak Cop Cprofile Cmark Cform rowCutConst rowPairConst rowTailConst rowPivotalConst
      rowSourceConst rowTraceConst rowSplitConst rowEnvelopeConst profileOrder hprofile
  obtain ⟨Ck, hCk, Ek, hEk, _, _, Lk, hK⟩ :=
    hK τe hτe hτb Klook rowContactOrder rowMomentOrder rowTailOrder Re ae rowRadius rowThreshold
      rowCut CI Cweak Cop Cprofile Cmark Cform rowCutConst rowPairConst rowTailConst rowPivotalConst
      rowSourceConst rowTraceConst rowSplitConst rowEnvelopeConst profileOrder hprofile
  obtain ⟨Ct, hCt, Et, hEt, _, _, Lt, hTransport⟩ :=
    hTransport Klook rowContactOrder rowMomentOrder rowTailOrder Re ae rowRadius rowThreshold
      rowCut CI Cweak Cop Cprofile Cmark Cform rowCutConst rowPairConst rowTailConst rowPivotalConst
      rowSourceConst rowTraceConst rowSplitConst rowEnvelopeConst profileOrder hprofile
  obtain ⟨_, _, Ls, hScalar⟩ :=
    hScalar Klook rowContactOrder rowMomentOrder rowTailOrder Re ae rowRadius rowThreshold
      rowCut CI Cweak Cop Cprofile Cmark Cform rowCutConst rowPairConst rowTailConst rowPivotalConst
      rowSourceConst rowTraceConst rowSplitConst rowEnvelopeConst profileOrder hprofile
  -- Only the common coefficient bound uses the late parameters.
  let Eall := Ecs ++ Ek ++ Et
  let R := max 1 ((Eall.map fun e => |e.coefficient|).sum)
  have hR : 1 ≤ R := le_max_left _ _
  obtain ⟨Cg, hCg, _, hGeo⟩ :=
    hGeo τe hτe hτg Klook profileOrder rowContactOrder rowMomentOrder rowTailOrder
      Re ae rowRadius rowThreshold rowCut CI Cweak Cop Cprofile Cmark Cform
      rowCutConst rowPairConst rowTailConst rowPivotalConst rowSourceConst rowTraceConst
      rowSplitConst rowEnvelopeConst
  obtain ⟨_, Lg, hGeo⟩ := hGeo []
  have hR₀ : 0 ≤ R := zero_le_one.trans hR
  let R' := R * max 1 ℓ₀ + Cg * A
  have hR' : R ≤ R' := (le_mul_of_one_le_right hR₀ (le_max_left _ _)).trans
    (le_add_of_nonneg_right (mul_nonneg hCg.le hA.le))
  have hR'₀ : 0 ≤ R' := hR₀.trans hR'
  have h3R : 0 ≤ 3 * R' := mul_nonneg (by norm_num) hR'₀
  have hcoef : ∀ e ∈ Eall, e.coefficient ≤ R :=
    fun e he => (coefficient_bound Eall e he).trans (le_max_right _ _)
  let C := 6 + 2 * (Ccs + Ck + Ct)
  let E := Qexp.map (rescaleError η (3 * R'))
  refine ⟨C, by dsimp [C]; linarith, E, ?_, ?_, ?_, 1 + Lcs + Lk + Lt + Lg + Ls + Lscale, ?_⟩
  · simp only [E, List.map_map]
    rfl
  · intro e he
    obtain ⟨a, _, rfl⟩ := List.mem_map.mp he
    exact mul_nonneg h3R (le_max_left _ _)
  · intro e he
    obtain ⟨a, _, rfl⟩ := List.mem_map.mp he
    rfl
  intro L hL T hStanding hStopped hVar hLoss hRank βs βt hst hβt hs ht s t w ell hell
  have hL₁ : 1 ≤ L := by omega
  have hst' : (βs : ℝ) ≤ βt := by exact_mod_cast hst
  have hβt' : ENNReal.ofReal (βt : ℝ) < criticalIntensity L := by simpa using hβt
  have hwindow (b : ℝ≥0) (hb : b ∈ Set.Icc βs βt) :
      (b : ℝ≥0∞) < criticalIntensity L ∧ entryS0 L ≤ flowTime L b ∧ flowTime L b ≤ T := by
    have hb' : ENNReal.ofReal (b : ℝ) < criticalIntensity L := by
      exact (ENNReal.ofReal_le_ofReal (by exact_mod_cast hb.2)).trans_lt hβt'
    refine ⟨by simpa using hb', hs.trans ?_, ?_⟩
    · exact Auxiliary774.flowTime_le_of_le hL₁ βs.coe_nonneg (by exact_mod_cast hb.1) hb'
    · exact (Auxiliary774.flowTime_le_of_le hL₁ b.coe_nonneg (by exact_mod_cast hb.2) hβt').trans
        (by linarith)
  have hpos (b : ℝ≥0) (hb : b ∈ Set.Icc βs βt) : 0 < b ∧ 0 < flowLambda L b := by
    obtain ⟨hbcrit, hbelow, habove⟩ := hwindow b hb
    have hbhalf := (Auxiliary269.lambda_le_of_stopped hL₁ hStanding.1 hbcrit hbelow habove).1
    have hb₀ : 0 < (b : ℝ) := by linarith
    exact ⟨NNReal.coe_pos.mp hb₀, flowLambda_pos hL₁ hb₀ (by simpa using hbcrit)⟩
  have hreal (b : ℝ) (hb : b ∈ Set.Icc (βs : ℝ) (βt : ℝ)) :
      b.toNNReal ∈ Set.Icc βs βt := by
    have he := Real.coe_toNNReal b (βs.coe_nonneg.trans hb.1)
    constructor
    · exact NNReal.coe_le_coe.mp (show (βs : ℝ) ≤ (b.toNNReal : ℝ) by rw [he]; exact hb.1)
    · exact NNReal.coe_le_coe.mp (show (b.toNNReal : ℝ) ≤ (βt : ℝ) by rw [he]; exact hb.2)
  have hw₀ (b : ℝ) (hb : b ∈ Set.Icc (βs : ℝ) (βt : ℝ)) : 0 ≤ w b := by
    have hb₀ := βs.coe_nonneg.trans hb.1
    have hbcrit := (ENNReal.ofReal_le_ofReal hb.2).trans_lt hβt'
    have hlam := (hpos _ (hreal b hb)).2
    rw [Real.coe_toNNReal _ hb₀] at hlam
    exact mul_nonneg hlam.le (mul_nonneg (flowG_nonneg hbcrit) (chiReal_pos hbcrit).le)
  have hstart : βs ∈ Set.Icc βs βt := ⟨le_rfl, hst⟩
  have hlam := (hpos _ hstart).2
  have hscale (b : ℝ≥0) (hb : b ∈ Set.Icc βs βt) :=
    hScale L (by omega) T hStanding.1 b (hwindow b hb).1 (hwindow b hb).2.1 (hwindow b hb).2.2
  have hlam₁ := (hscale βs hstart).2.1
  have hanti := aux36_lambda_antitone hL₁ hδ hStopped βs.coe_nonneg hst' hβt'
    (fun b hb => by
      have h := (hpos b.toNNReal (hreal b hb)).2
      rwa [Real.coe_toNNReal _ (βs.coe_nonneg.trans hb.1)] at h)
    (fun b hb => by
      have h := (hwindow b.toNNReal (hreal b hb)).2
      rwa [Real.coe_toNNReal _ (βs.coe_nonneg.trans hb.1)] at h)
  have hlam_le (b : ℝ≥0) (hb : b ∈ Set.Icc βs βt) : flowLambda L b ≤ flowLambda L βs :=
    hanti ⟨le_rfl, hst'⟩ ⟨hb.1, hb.2⟩ hb.1
  have hW (f : ℝ≥0 → ℝ) := wti_eq hL₁ hst hβt f
  have hellInt : ell = ∫ b in (βs : ℝ)..(βt : ℝ), w b := by
    simpa only [mul_one] using hW (fun _ => 1)
  have hell₀ : 0 ≤ ell := by rw [hellInt]; exact intervalIntegral.integral_nonneg hst' hw₀
  have hT m hm :=
    hTransport L (by omega) T hStanding hStopped hVar hLoss hRank βs βt hst hβt hs ht hell m hm
  have hG m hm :=
    hGeo L (by omega) T hStanding hStopped hVar βs βt hst hβt hs ht hell m hm
  have hI := hT (3 * q + 10) le_rfl
  obtain ⟨_, hJMi, _, _, _, _, _⟩ := hScalar L (by omega) T hStanding hStopped hVar hLoss hRank
    βs βt hst hβt hs ht 0 ⟨le_rfl, by norm_num⟩
  have hDi : IntervalIntegrable (fun b => w b * clockDiscrepancyD L b.toNNReal)
      volume (βs : ℝ) (βt : ℝ) := by
    simpa only [clockDiscrepancyD, clockMCircProfile_zero, mul_sub] using hJMi.sub hI.2.2.2.2.2.2.1
  refine ⟨hI.2.2.2.2.1, hI.2.2.2.2.2.2.1, hDi, ?_⟩
  intro m hm
  have hm₁ : 1 ≤ m := by omega
  let F := clockFilterKernel m 1
  have hF : 0 < F := by dsimp [F]; rw [clockFilterKernel_one]; positivity
  let decay := F / (m : ℝ) ^ (5 / 2 : ℝ)
  let test (b : ℝ≥0) := clockFilter m (fun z : ℝ =>
    clockMTransform L b z + deriv (clockHTransform L b) z)
  let geo (b : ℝ≥0) := clockFilter m (fun z : ℝ =>
    (z / clockScale L b) * deriv (clockHTransform L b) z)
  let err (b : ℝ≥0) := clockAdmissibleError U m (flowLambda L b)
  let J (f : ℝ≥0 → ℝ) := F18.weightedTimeIntegral L s t f
  let JH := clockIntegralH L s t
  let JD := clockIntegralD L s t
  let JM := J (fun b => clockMCirc L b (0 : ℝ) - clockMCircProfile 0)
  let boundary (z : ℝ) := (2 * ∫ r in (0 : ℝ)..1, (1 - r) * clockRadialKernel z r) +
    deriv (fun y : ℝ => 2 * ∫ r in (0 : ℝ)..1, (1 - r) * clockRadialKernel y r) z
  let stat := clockFilter m (fun z : ℝ =>
    clockHProfile z + clockMCircProfile z + deriv clockHProfile z)
  obtain ⟨hSmooth, _, _, _, hw, hTestInt, hHi, _, hMain, _, hStat⟩ := hT m hm
  obtain ⟨hGeoPt, _, _, hGeoInt, _, hGeoAbs, _, _⟩ := hG m hm
  have hUE (b : ℝ≥0) (hb : b ∈ Set.Icc βs βt) :
      clockAdmissibleError Ecs m (flowLambda L b) + clockAdmissibleError Ek m (flowLambda L b)
        ≤ R * err b := by
    have hx := (hpos b hb).2
    have ha := error_unit_bound (E := Ecs) hEcs hx (fun a ha => hcoef a (by
      simp only [Eall, List.mem_append, or_assoc]
      exact Or.inl ha)) m
    have hb' := error_unit_bound (E := Ek) hEk hx (fun a ha => hcoef a (by
      simp only [Eall, List.mem_append, or_assoc]
      exact Or.inr (Or.inl ha))) m
    simpa only [err, U, List.map_append, error_append, mul_add] using add_le_add ha hb'
  have hPoint (b : ℝ≥0) (hb : b ∈ Set.Icc βs βt) :
      |test b - geo b| ≤ (Ccs + Ck) * decay + R * err b := by
    obtain ⟨hbcrit, hbelow, habove⟩ := hwindow b hb
    have hn := (hGeoPt b hb).1
    have hb₀ := (hpos b hb).1
    let n := clockScale L b
    let W (N : ℕ) := clockFilter m (fun z : ℝ => clockTest n z N)
    let μ := ENNReal.ofReal ((cycleUnitU L b 2)⁻¹) • clockSeedH L b
    let a (p : Finset Site × ℕ) := normalizedVolume L b p.1 - scaledClock n p.2
    let A := ∫ p, a p * W p.2 ∂μ
    let X := ∫ N, W N ∂clockK L b
    have hj0 := h_clock_joint_volume_and_clock_derivative L hL₁ b hb₀ hbcrit ℝ inferInstance 0
      (Or.inl ⟨0, ⟨le_rfl, zero_le_one.trans hn⟩, by simp⟩)
    obtain ⟨_, hUnitPos, _, hJ₀, _, hK₀, _, _⟩ := hj0
    have hJ₀' : Integrable a μ := by simpa [a, μ, n, clockTest] using hJ₀
    have hK₀' : Integrable (fun _ : ℕ => (1 : ℝ)) (clockK L b) := by
      have heK : clockTest (clockScale L b) (0 : ℝ) = fun _ => 1 := by
        funext N
        simp [clockTest]
      change Integrable (clockTest (clockScale L b) (0 : ℝ)) (clockK L b) at hK₀
      rw [heK] at hK₀
      exact hK₀
    have heq : test b - geo b = A + X := by
      apply filtered_joint_identity hn (hSmooth b hb).2 (hGeoPt b hb).2.2.1 hJ₀' hK₀'
      intro z hz
      exact (h_clock_joint_volume_and_clock_derivative L hL₁ b hb₀ hbcrit ℝ inferInstance z
        (Or.inl ⟨z, ⟨by linarith [hz.1], by linarith [hz.2]⟩, by simp⟩)).2.2.2.2.2.2.2
    obtain ⟨_, _, _, hA, hA'⟩ :=
      hCS L (by omega) T hStanding hStopped hVar hLoss b hbcrit hbelow habove m hm
    obtain ⟨_, _, hX⟩ :=
      hK L (by omega) T hStanding hStopped hVar hLoss b hbcrit hbelow habove m hm
    have ha : |A| ≤ Ccs * decay + clockAdmissibleError Ecs m (flowLambda L b) := by
      simpa only [decay, F, mul_div_assoc] using hA.trans hA'
    have hx₀ : 0 ≤ X := integral_nonneg fun j => filter_nonneg hn m j
    have hx : X ≤ Ck * decay + clockAdmissibleError Ek m (flowLambda L b) := by
      have ht₀ : 0 ≤ (∫ p : (Finset Site × Finset Bond) × ℕ × Site × Site,
          ‖clockDisplacement L b p.2.2.1 p.2.2.2‖ ^ 2 * W p.2.1
            ∂clockLabelledMeasure L b) / cycleUnitU L b 2 :=
        div_nonneg (integral_nonneg fun p => mul_nonneg (sq_nonneg _) (filter_nonneg hn m _))
          hUnitPos.le
      have hdecay := mul_le_mul_of_nonneg_left (kernel_decay hm₁ hF.le) hCk.le
      change X + _ ≤ _ at hX
      refine (le_add_of_nonneg_right ht₀).trans (hX.trans (add_le_add ?_ le_rfl))
      simpa only [← Real.rpow_natCast, Nat.cast_ofNat, mul_div_assoc] using hdecay
    rw [heq]
    calc
      |A + X| ≤ |A| + X := by simpa only [abs_of_nonneg hx₀] using abs_add_le A X
      _ ≤ (Ccs + Ck) * decay +
          (clockAdmissibleError Ecs m (flowLambda L b) + clockAdmissibleError Ek m (flowLambda L b)) := by
        linarith only [ha, hx]
      _ ≤ _ := add_le_add le_rfl (hUE b hb)
  -- The coupling decreases on the interval and its weighted length is bounded by ℓ₀.
  have hU₀ : 0 ≤ err βs := aux36_unit_error_nonneg _ m hlam.le
  have hErrCoef : R * ell ≤ R' :=
    (mul_le_mul_of_nonneg_left (hell.trans (le_max_right _ _)) hR₀).trans
      (le_add_of_nonneg_right (mul_nonneg hCg.le hA.le))
  have hTestGeo : |J test - J geo| ≤ (Ccs + Ck) * decay * ell + R' * err βs := by
    calc
      _ ≤ (Ccs + Ck) * decay * ell + R * (err βs * ell) := by
        rw [show J test = _ from hW test, show J geo = _ from hW geo, hellInt]
        have hcmp := abs_weighted_sub_integral (R := R) (A := (Ccs + Ck) * decay)
          hst' hw hTestInt hGeoInt
          (show IntervalIntegrable (fun b => w b * err βs) volume (βs : ℝ) (βt : ℝ) from
            hw.mul_const _) hw₀ (fun b hb => by
              have hxb := hreal b hb
              have hmono : err b.toNNReal ≤ err βs :=
                aux36_unit_error_mono (powersCS ++ powersK) m (hpos _ hxb).2.le (hlam_le _ hxb)
              exact (hPoint _ hxb).trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left hmono hR₀)))
        rwa [intervalIntegral.integral_mul_const, mul_comm _ (err βs)] at hcmp
      _ = (Ccs + Ck) * decay * ell + (R * ell) * err βs := by ring
      _ ≤ _ := add_le_add le_rfl (mul_le_mul_of_nonneg_right hErrCoef hU₀)
  -- The inverse scale contributes one fixed error shape.
  have hGeoShape : clockAdmissibleError G m (flowLambda L βs) = 8 ^ m * flowLambda L βs := by
    simp [G, unitError, clockAdmissibleError]
  have hGeoBound : |J geo| ≤ R' * clockAdmissibleError G m (flowLambda L βs) := by
    have hsup : sSup (Set.range (fun b : Set.Icc βs βt => (clockScale L b.val)⁻¹)) ≤
        A * flowLambda L βs := by
      refine csSup_le ?_ ?_
      · exact ⟨(clockScale L βs)⁻¹, ⟨⟨βs, hstart⟩, rfl⟩⟩
      · rintro _ ⟨b, rfl⟩
        exact (hscale b.val b.property).2.2.2.trans
          (mul_le_mul_of_nonneg_left (hlam_le b.val b.property) hA.le)
    rw [hGeoShape]
    calc
      _ ≤ Cg * 8 ^ m * (A * flowLambda L βs) :=
        hGeoAbs.trans (mul_le_mul_of_nonneg_left hsup (by positivity))
      _ = (Cg * A) * (8 ^ m * flowLambda L βs) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (by positivity)) (by positivity)
  have hV₀ := aux36_unit_error_nonneg powersT m hlam.le
  have hX₀ : 0 ≤ clockAdmissibleError Q m (flowLambda L βs) := by
    simp only [Q, error_append, hGeoShape]
    exact add_nonneg (by positivity) (add_nonneg hU₀ hV₀)
  have hTest : |J test| ≤ (Ccs + Ck) * decay * ell +
      R' * clockAdmissibleError G m (flowLambda L βs) + R' * err βs := by
    have h := abs_add_le (J test - J geo) (J geo)
    rw [sub_add_cancel] at h
    linarith only [h, hTestGeo, hGeoBound]
  have hJM : JM - JH = JD := by
    change F18.weightedTimeIntegral L s t _ - clockIntegralH L s t = clockIntegralD L s t
    rw [clockIntegralH, clockIntegralD, hW (fun b => clockMCirc L b (0 : ℝ) - clockMCircProfile 0),
      hW (clockDiscrepancyH L), hW (clockDiscrepancyD L)]
    rw [← intervalIntegral.integral_sub hJMi hHi]
    apply intervalIntegral.integral_congr
    intro b _
    simp only [clockDiscrepancyD, clockMCircProfile_zero, mul_sub]
  let B := 2 * ∫ r in (0 : ℝ)..1, (1 - r) * (1 + 2 * r) * clockFilterKernel m r
  obtain ⟨_, _, _, hbnd, hB₀, hB⟩ := h_clock_boundary_kernels_filtered_coupling_identity m hm₁
  obtain ⟨_, _, _, _, _, _, hκ, _, hrat⟩ := h_clock_filtered_boundary_coefficient_bounds m hm₁
  -- The negative boundary coefficient combines with the centered M integral to give JD.
  have hMainEq : clockFilter m boundary * JH + clockFilterKappa m * JM + ell * stat =
      clockFilterKappa m * JD + B * JH + ell * stat := by
    rw [show clockFilter m boundary = -clockFilterKappa m + B from hbnd, ← hJM]
    ring
  change |J test - (clockFilter m boundary * JH + clockFilterKappa m * JM + ell * stat)| ≤ _ at hMain
  rw [hMainEq] at hMain
  have hStat' : |stat| ≤ Ct * decay := by
    exact hStat.trans (by
      have h := mul_le_mul_of_nonneg_left (kernel_decay hm₁ hF.le) hCt.le
      simpa only [← Real.rpow_natCast, Nat.cast_ofNat, mul_div_assoc] using h)
  have hEt' : clockAdmissibleError Et m (flowLambda L βs) ≤
      R' * clockAdmissibleError V m (flowLambda L βs) :=
    error_unit_bound (E := Et) hEt hlam (fun a ha => (hcoef a (by
      simp only [Eall, List.mem_append, or_assoc]
      exact Or.inr (Or.inr ha))).trans hR') m
  have hMainAbs : clockFilterKappa m * |JD| ≤ B * |JH| +
      (Ccs + Ck + Ct) * ell * decay + R' * clockAdmissibleError Q m (flowLambda L βs) := by
    have hk₀ : 0 ≤ clockFilterKappa m :=
      (show 0 ≤ 8 * F / (5 * ((m : ℝ) + 2)) by positivity).trans hκ
    have h1' : |clockFilterKappa m * JD + B * JH + ell * stat| ≤
        |J test| + clockAdmissibleError Et m (flowLambda L βs) := by
      have ht := abs_sub_le (clockFilterKappa m * JD + B * JH + ell * stat) (J test) 0
      rw [sub_zero, sub_zero, abs_sub_comm _ (J test)] at ht
      linarith only [ht, hMain]
    have h2 := abs_sub_le (clockFilterKappa m * JD + B * JH + ell * stat)
      0 (B * JH + ell * stat)
    have h3 := abs_add_le (B * JH) (ell * stat)
    rw [show clockFilterKappa m * JD + B * JH + ell * stat - (B * JH + ell * stat) =
      clockFilterKappa m * JD by ring, sub_zero, zero_sub, abs_neg, abs_mul, abs_of_nonneg hk₀] at h2
    have hB₀' : 0 ≤ B := hB₀
    rw [abs_mul B JH, abs_mul ell stat, abs_of_nonneg hB₀', abs_of_nonneg hell₀] at h3
    have h4 := mul_le_mul_of_nonneg_left hStat' hell₀
    calc
      _ ≤ |clockFilterKappa m * JD + B * JH + ell * stat| + |B * JH + ell * stat| := h2
      _ ≤ (|J test| + clockAdmissibleError Et m (flowLambda L βs)) +
          (B * |JH| + ell * |stat|) := add_le_add h1' h3
      _ ≤ ((Ccs + Ck) * decay * ell + R' * clockAdmissibleError G m (flowLambda L βs) +
          R' * err βs + R' * clockAdmissibleError V m (flowLambda L βs)) +
          (B * |JH| + ell * (Ct * decay)) :=
        add_le_add (add_le_add hTest hEt') (add_le_add le_rfl h4)
      _ = _ := by simp only [Q, err, error_append]; ring
  have hQp' := (hQp m hm₁ _ hlam).2.1
  have hQexp' := (hQexp m hm₁ _ hlam).2.2.1
  have hY : (m : ℝ) * (5 : ℝ) ^ m * clockAdmissibleError Q m (flowLambda L βs) ≤
      clockAdmissibleError Qexp m (flowLambda L βs) := by
    simp only [NNReal.coe_one, Real.rpow_one] at hQp'
    calc
      _ = (5 : ℝ) ^ m * ((m : ℝ) * clockAdmissibleError Q m (flowLambda L βs)) := by ring
      _ ≤ _ := (mul_le_mul_of_nonneg_left hQp' (by positivity : 0 ≤ (5 : ℝ) ^ m)).trans hQexp'
  have hA₀ : 0 ≤ Ccs + Ck + Ct := add_nonneg (add_nonneg hCcs.le hCk.le) hCt.le
  exact (divide_coupling hm₁ hB hA₀ hell₀ hR'₀ hX₀ hκ hrat hMainAbs hY).trans
    (add_le_add le_rfl (error_rescale_bound Qexp m hlam hlam₁ h3R η hη))

end Z6
