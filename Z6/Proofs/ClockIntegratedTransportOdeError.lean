module

public import Mathlib
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.Defs.Sec9
public import Z6.Defs.Sec3
public import Z6.Defs.Sec5
public import Z6.Defs.Sec6
public import Z6.Defs.Frontier
public import Z6.Combinatorics.PivotalMonotone
public import Z6.Foundations.EntryParameters
public import Z6.Foundations.SquareDiagram
public import Z6.Defs.EntryStanding
public import Z6.Defs.Sec7
public import Z6.Defs.Sec10
public import Z6.External.Russo
public import Z6.Combinatorics.PivotalOrder
import Z6.Proofs.ClockIntegratedTransportOdeErrorAux
import Z6.Proofs.LargeContactLowFrequencyCap
import Z6.Proofs.SpatialClockDiscrepancyImproperIntegralConvergesAux2

/-! # Integrated scalar clock transport -/

public section

open MeasureTheory Filter Set UnitAddTorus Classical
open Z6.TreeWitnesses (Site)
open scoped NNReal ENNReal Topology ComplexConjugate ContDiff Interval

namespace Z6

open Auxiliary669

set_option linter.unusedVariables false in
/-- clk:integrated -/
theorem clock_integrated_transport_ode_error_of_inputs
    (h_clock_stopped_scalar_transport :
      ∀ (Cb CopAbs : ℝ) (δ M_B c₀ : ℝ) (K K' : ℕ → ℝ) (hδ : δ ≤ 1e-8) (hc₀ : 0 < c₀) (hc₀₁ : c₀ ≤ 1)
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
        ∀ z : ℝ, 0 < z → z ≤ 1 / 2 →
          let H (b : ℝ) (w : ℝ) := clockHTransform L b.toNNReal w
          let M (b : ℝ) (w : ℝ) := clockMTransform L b.toNNReal w
          let ez := clockTest (clockScale L β) z
          let lam := flowLambda L β
          DifferentiableAt ℝ (fun b => H b z) (β : ℝ) ∧
          DifferentiableAt ℝ (fun b => M b z) (β : ℝ) ∧
          DifferentiableAt ℝ (H β) z ∧ DifferentiableAt ℝ (M β) z ∧
          Integrable ez (clockH L β) ∧ Integrable ez (clockM L β) ∧
          Integrable (fun _ : ℕ => (1 : ℝ)) (clockH L β) ∧
          Integrable (fun _ : ℕ => (1 : ℝ)) (clockM L β) ∧
          Integrable (fun p : ℕ × ℕ × Site => ez p.1) (F18.sourceLaw L β) ∧
          Integrable (fun p : ℕ × ℕ × Site => (p.2.1 : ℝ) / zetaReal L β * ez p.1) (F18.sourceLaw L β) ∧
          ∃ ρ₁ ρ₂ : ℝ,
            timeDeriv L (fun b => H b z) β + (1 + z) * deriv (H β) z + H β z =
              2 * (H β 0 - H β z) / z + clockCycleSource L β ez + ρ₁ ∧
            timeDeriv L (fun b => M b z) β + (1 + z) * deriv (M β) z + 2 * M β z =
              2 * (M β 0 - M β z) / z + H β z + clockVolumeSource L β ez + ρ₂ ∧
            |ρ₁| ≤ C * (lam ^ c + lam * H β 0) ∧
            |ρ₂| ≤ C * (lam ^ c + lam * (H β 0 + M β 0)))
    (h_clock_stopped_masses_and_transport_errors :
      ∀ (Cb CopAbs : ℝ) (δ M_B c₀ Ce : ℝ) (K K' : ℕ → ℝ) (hδ : δ ≤ 1e-8) (hc₀ : 0 < c₀) (hc₀₁ : c₀ ≤ 1)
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
      ClockStoppedBounds L δ M_B (entryS0 L) T → EntryStrictVariance Ce L →
      ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
        entryS0 L ≤ flowTime L β → flowTime L β ≤ T →
        clockH L β Set.univ < ⊤ ∧ clockHTransform L β (0 : ℝ) ≤ 3 ∧
        (flowTime L β ≤ T - 1 →
          clockM L β Set.univ < ⊤ ∧ clockMTransform L β (0 : ℝ) ≤ C ∧
          ∀ z : ℝ, 0 < z → z ≤ 1 / 2 →
            let H (b : ℝ) (w : ℝ) := clockHTransform L b.toNNReal w
            let M (b : ℝ) (w : ℝ) := clockMTransform L b.toNNReal w
            let ez := clockTest (clockScale L β) z
            let lam := flowLambda L β
            DifferentiableAt ℝ (fun b => H b z) (β : ℝ) ∧
            DifferentiableAt ℝ (fun b => M b z) (β : ℝ) ∧
            DifferentiableAt ℝ (H β) z ∧ DifferentiableAt ℝ (M β) z ∧
            Integrable ez (clockH L β) ∧ Integrable ez (clockM L β) ∧
            Integrable (fun _ : ℕ => (1 : ℝ)) (clockH L β) ∧
            Integrable (fun _ : ℕ => (1 : ℝ)) (clockM L β) ∧
            Integrable (fun p : ℕ × ℕ × Site => ez p.1) (F18.sourceLaw L β) ∧
            Integrable (fun p : ℕ × ℕ × Site => (p.2.1 : ℝ) / zetaReal L β * ez p.1) (F18.sourceLaw L β) ∧
            ∃ ρ₁ ρ₂ : ℝ,
              timeDeriv L (fun b => H b z) β + (1 + z) * deriv (H β) z + H β z =
                2 * (H β 0 - H β z) / z + clockCycleSource L β ez + ρ₁ ∧
              timeDeriv L (fun b => M b z) β + (1 + z) * deriv (M β) z + 2 * M β z =
                2 * (M β 0 - M β z) / z + H β z + clockVolumeSource L β ez + ρ₂ ∧
              |ρ₁| ≤ C * lam ^ c ∧ |ρ₂| ≤ C * lam ^ c))
    (h_stopped_clock_scalar_sources_profile :
      ∀ (Cb CopAbs : ℝ) (δ M_B c₀ : ℝ) (K K' : ℕ → ℝ) (hδ : δ ≤ 1e-8) (hc₀ : 0 < c₀) (hc₀₁ : c₀ ≤ 1)
    (Ce : ℝ) (Cboundary : ℝ) (q : ℕ) (hq : IsClockCutOrder q)
    (rowLoss rowDecay rowWindow rowPower rowWidth : ℝ),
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
      ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
        entryS0 L ≤ flowTime L β → flowTime L β ≤ T →
      ∀ z ∈ Set.Icc (0 : ℝ) (1 / 2),
        let test := clockTest (clockScale L β) z
        Integrable (fun p => test p.1) (F18.sourceLaw L β) ∧
        Integrable (fun p => (p.2.1 : ℝ) / zetaReal L β * test p.1) (F18.sourceLaw L β) ∧
        |clockCycleSource L β test - clockCycleProfile z| +
          |clockVolumeSource L β test - clockVolumeProfile z| ≤ C * flowLambda L β ^ c)
    (h_clock_stationary_solutions_and_boundary_kernels :
    (∀ (𝕜 : Type) [RCLike 𝕜] (z : 𝕜), ‖z‖ < 1 →
      let H : 𝕜 → 𝕜 := clockHProfile
      let M : 𝕜 → 𝕜 := clockMCircProfile
      let diff (F : 𝕜 → 𝕜) := if z = 0 then -deriv F 0 else (F 0 - F z) / z
      DifferentiableAt 𝕜 H z ∧ DifferentiableAt 𝕜 M z ∧
      (1 + z) * deriv H z + H z = 2 * diff H + clockCycleProfile z ∧
      (1 + z) * deriv M z + 2 * M z =
        2 * diff M + clockVolumeProfile z - clockCycleProfile z) ∧
    (let K₁ (z : ℝ) := 2 * ∫ r in (0 : ℝ)..1, (1 - r) * clockRadialKernel z r
    let K₂ (z : ℝ) := 2 * ∫ r in (0 : ℝ)..1, r * clockRadialKernel z r
    let normalized (a : ℝ) (F : ℝ → ℝ) :=
      F 0 = 1 ∧ ContinuousWithinAt F (Set.Ici 0) 0 ∧
      ∀ z > 0, HasDerivAt F ((2 * (F 0 - F z) / z - a * F z) / (1 + z)) z
    normalized 1 K₁ ∧ normalized 2 K₂ ∧
    (∀ z ≥ 0,
      IntervalIntegrable (fun r => (1 - r) * clockRadialKernel z r) volume 0 1 ∧
      IntervalIntegrable (fun r => r * clockRadialKernel z r) volume 0 1) ∧
    (∀ z > 0,
      K₁ z = 2 * ((1 + z) * Real.log (1 + z) - z) / z ^ 2 ∧
      K₂ z = 2 * (z - Real.log (1 + z)) / z ^ 2) ∧
    (∀ F, normalized 1 F → Set.EqOn F K₁ (Set.Ici 0)) ∧
    (∀ F, normalized 2 F → Set.EqOn F K₂ (Set.Ici 0))))
    (h_clock_stopped_scale_consequences :
      ∀ (δ M_B c₀ : ℝ) (K K' : ℕ → ℝ) (hc₀ : 0 < c₀) (hc₀₁ : c₀ ≤ 1),
    ∃ C cₑ : ℝ, 0 < C ∧ 0 < cₑ ∧
      ∀ A : ℝ, ∃ C_A > (0 : ℝ), ∃ L₀ : ℕ, ∀ L ≥ L₀, ∀ T : ℝ,
        EntryHistory L δ (max 2 M_B) c₀ K K' T →
        ClockStoppedBounds L δ M_B (entryS0 L) T →
        ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
          entryS0 L ≤ flowTime L β → flowTime L β ≤ T →
          let lam := flowLambda L β
          let dlam := timeDeriv L (flowLambda L) β
          DifferentiableAt ℝ (fun b => Real.log (flowG L b)) (β : ℝ) ∧
          DifferentiableAt ℝ (fun b => Real.log (flowV L b)) (β : ℝ) ∧
          DifferentiableAt ℝ (fun b => Real.log (flowS L b)) (β : ℝ) ∧
          DifferentiableAt ℝ (flowLambda L) (β : ℝ) ∧
          0 < lam ∧ 0 < clockScale L β ∧
          0 < (rangeCount L : ℝ) * flowG L β * chiReal L β ∧
          |gRate L β| + |vRate L β| + |uRate L β| ≤ C * lam ∧
          10 * lam ^ 2 ≤ -dlam ∧ -dlam ≤ C * lam ^ 2 ∧
          cₑ * lam ^ (2 / 7 + δ / 8 : ℝ) ≤ flowG L β ∧
          (clockScale L β)⁻¹ + ((rangeCount L : ℝ) * flowG L β * chiReal L β)⁻¹ ≤
            C_A * lam ^ A)
    (h_clock_stopped_coupling_power_integral :
      ∀ (δ M_B c₀ : ℝ) (K K' : ℕ → ℝ) (hc₀ : 0 < c₀) (hc₀₁ : c₀ ≤ 1),
    ∃ L₀ : ℕ, ∀ L ≥ L₀, ∀ T : ℝ,
      EntryHistory L δ (max 2 M_B) c₀ K K' T →
      ClockStoppedBounds L δ M_B (entryS0 L) T →
      ∀ (ε : ℝ), 0 < ε → ∀ βs βt : ℝ≥0, βs ≤ βt →
        (βt : ℝ≥0∞) < criticalIntensity L →
        entryS0 L ≤ flowTime L βs → flowTime L βt ≤ T →
        let f : ℝ → ℝ := fun b => flowLambda L b ^ (1 + ε) * (flowG L b * chiReal L b)
        IntervalIntegrable f volume (βs : ℝ) (βt : ℝ) ∧
        F18.weightedTimeIntegral L (flowTime L βs) (flowTime L βt)
          (fun b => flowLambda L b ^ ε) ≤ flowLambda L βs ^ ε / (10 * ε))
    (Cb CopAbs : ℝ) (δ M_B c₀ : ℝ) (K K' : ℕ → ℝ) (hδ : δ ≤ 1e-8) (hc₀ : 0 < c₀) (hc₀₁ : c₀ ≤ 1) (q : ℕ)
    (hq : IsClockCutOrder q) (Ce : ℝ) (Cboundary : ℝ) (rowLoss rowDecay rowWindow rowPower rowWidth : ℝ) :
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
        ∀ z ∈ Set.Ioc (0 : ℝ) (1 / 2),
          IntervalIntegrable (fun b => weight b * h z b.toNNReal) volume (βs : ℝ) (βt : ℝ) ∧
          IntervalIntegrable (fun b => weight b * m z b.toNNReal) volume (βs : ℝ) (βt : ℝ) ∧
          DifferentiableAt ℝ JH z ∧ DifferentiableAt ℝ JM z ∧
          |(1 + z) * deriv JH z + (1 + 2 / z) * JH z - 2 * JH 0 / z| ≤
            C * flowLambda L βs ^ c ∧
          |(1 + z) * deriv JM z + (2 + 2 / z) * JM z - 2 * JM 0 / z| ≤
            C * flowLambda L βs ^ c := by
  obtain ⟨_, _, τt, hτt, hTransport⟩ :=
    h_clock_stopped_scalar_transport Cb CopAbs δ M_B c₀ K K' hδ hc₀ hc₀₁
      rowLoss rowDecay rowWindow rowPower rowWidth
  obtain ⟨cm, hcm, τm, hτm, hMass⟩ :=
    h_clock_stopped_masses_and_transport_errors Cb CopAbs δ M_B c₀ Ce K K' hδ hc₀ hc₀₁
      rowLoss rowDecay rowWindow rowPower rowWidth
  obtain ⟨τs, hτs, hSource⟩ :=
    h_stopped_clock_scalar_sources_profile Cb CopAbs δ M_B c₀ K K' hδ hc₀ hc₀₁
      Ce Cboundary q hq rowLoss rowDecay rowWindow rowPower rowWidth
  obtain ⟨A, _, hA, _, hScale⟩ := h_clock_stopped_scale_consequences δ M_B c₀ K K' hc₀ hc₀₁
  obtain ⟨A₁, hA₁, Lscale, hScale⟩ := hScale 1
  obtain ⟨Lpow, hPower⟩ := h_clock_stopped_coupling_power_integral δ M_B c₀ K K' hc₀ hc₀₁
  obtain ⟨Lsmall, hSmall⟩ := Auxiliary269.exists_entryJ_small (η := min 1 (A₁⁻¹)) hc₀
    (lt_min zero_lt_one (inv_pos.mpr hA₁))
  have hProf (z : ℝ) (hz : z ∈ Icc (0 : ℝ) (1 / 2)) :=
    h_clock_stationary_solutions_and_boundary_kernels.1 ℝ z
      (by rw [Real.norm_of_nonneg hz.1]; linarith [hz.2])
  obtain ⟨BH, hBH⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (show ContinuousOn (clockHProfile : ℝ → ℝ) (Icc 0 (1 / 2)) from
      fun z hz => (hProf z hz).1.continuousAt.continuousWithinAt)
  obtain ⟨BM, hBM⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (show ContinuousOn (clockMCircProfile : ℝ → ℝ) (Icc 0 (1 / 2)) from
      fun z hz => (hProf z hz).2.1.continuousAt.continuousWithinAt)
  refine ⟨min τs (min τt τm), lt_min hτs (lt_min hτt hτm), ?_⟩
  intro τe hτe hτ earlyCut earlyErr Cfixed
  obtain ⟨hτs', hτt', hτm'⟩ : τe ≤ τs ∧ τe ≤ τt ∧ τe ≤ τm := by
    simpa only [le_min_iff] using hτ
  obtain ⟨cs, hcs, hSource⟩ := hSource τe hτe hτs' earlyCut earlyErr Cfixed
  let c := min 1 (min cm cs)
  have hc : 0 < c := lt_min zero_lt_one (lt_min hcm hcs)
  have hc₁ : c ≤ 1 := min_le_left _ _
  have hcm' : c ≤ cm := (min_le_right _ _).trans (min_le_left _ _)
  have hcs' : c ≤ cs := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨c, hc, ?_⟩
  intro Klook rowContactOrder rowMomentOrder rowTailOrder Re ae rowRadius rowThreshold rowCut CI
    Cweak Cop Cprofile Cmark Cform rowCutConst rowPairConst rowTailConst rowPivotalConst
    rowSourceConst rowTraceConst rowSplitConst rowEnvelopeConst profileOrder hOrder
  obtain ⟨_, _, Ltrans, hTransport⟩ := hTransport τe hτe hτt' Klook profileOrder
    rowContactOrder rowMomentOrder rowTailOrder Re ae rowRadius rowThreshold rowCut CI Cweak
    Cop Cprofile Cmark Cform rowCutConst rowPairConst rowTailConst rowPivotalConst rowSourceConst
    rowTraceConst rowSplitConst rowEnvelopeConst
  obtain ⟨CM, hCM, Lmass, hMass⟩ := hMass τe hτe hτm' Klook profileOrder
    rowContactOrder rowMomentOrder rowTailOrder Re ae rowRadius rowThreshold rowCut CI Cweak
    Cop Cprofile Cmark Cform rowCutConst rowPairConst rowTailConst rowPivotalConst rowSourceConst
    rowTraceConst rowSplitConst rowEnvelopeConst
  obtain ⟨CS, hCS, Lsource, hSource⟩ := hSource Klook rowContactOrder rowMomentOrder rowTailOrder
    Re ae rowRadius rowThreshold rowCut CI Cweak Cop Cprofile Cmark Cform rowCutConst rowPairConst
    rowTailConst rowPivotalConst rowSourceConst rowTraceConst rowSplitConst rowEnvelopeConst profileOrder hOrder
  let B := 4 + CM + |BH| + |BM|
  let E := 2 * CM + CS
  have hB : 0 < B := by dsimp [B]; positivity
  have hE : 0 < E := by dsimp [E]; positivity
  refine ⟨2 * B + (B * A + E) / (10 * c), by positivity,
    max 1 (max Lsmall (max Lscale (max Lpow (max Ltrans (max Lmass Lsource))))), ?_⟩
  intro L hL T hstanding hstopped hvariance hlosses hrank βs βt hst hcrit hstart hstop
    s t h m JH JM weight z hz
  obtain ⟨hL₁, hLsmall, hLscale, hLpow, hLtrans, hLmass, hLsource⟩ :
      1 ≤ L ∧ Lsmall ≤ L ∧ Lscale ≤ L ∧ Lpow ≤ L ∧ Ltrans ≤ L ∧ Lmass ≤ L ∧ Lsource ≤ L := by
    simpa only [max_le_iff] using hL
  have hhistory : EntryHistory L δ (max 2 M_B) c₀ K K' T := hstanding.1
  let a : ℝ := βs
  let b : ℝ := βt
  have hab : a ≤ b := NNReal.coe_le_coe.mpr hst
  have hcrit' : ENNReal.ofReal b < criticalIntensity L := by simpa [b] using hcrit
  have hxc (x : ℝ) (hx : x ∈ Icc a b) : ENNReal.ofReal x < criticalIntensity L :=
    (ENNReal.ofReal_le_ofReal hx.2).trans_lt hcrit'
  have hx₀ (x : ℝ) (hx : x ∈ Icc a b) : 0 ≤ x := βs.coe_nonneg.trans hx.1
  have hco (x : ℝ) (hx : x ∈ Icc a b) : (x.toNNReal : ℝ) = x := Real.coe_toNNReal _ (hx₀ x hx)
  have hwin (x : ℝ) (hx : x ∈ Icc a b) :
      (x.toNNReal : ℝ≥0∞) < criticalIntensity L ∧
        entryS0 L ≤ flowTime L x.toNNReal ∧ flowTime L x.toNNReal ≤ T - 1 := by
    refine ⟨hxc x hx, ?_, ?_⟩
    · rw [hco x hx]
      exact hstart.trans (Auxiliary774.flowTime_le_of_le hL₁ βs.coe_nonneg hx.1 (hxc x hx))
    · rw [hco x hx]
      exact (Auxiliary774.flowTime_le_of_le hL₁ (hx₀ x hx) hx.2 hcrit').trans hstop
  have hsmall (x : ℝ) (hx : x ∈ Icc a b) : (1 / 2 : ℝ) ≤ x ∧
      flowLambda L x ≤ min 1 (A₁⁻¹) := by
    obtain ⟨hxc, hs, ht⟩ := hwin x hx
    have ht' : flowTime L x.toNNReal ≤ T := ht.trans (by linarith)
    obtain ⟨hhalf, hlam⟩ := Auxiliary269.lambda_le_of_stopped hL₁ hhistory hxc hs ht'
    rw [hco x hx] at hhalf hlam
    exact ⟨hhalf, hlam.trans (hSmall L hLsmall hL₁)⟩
  have hScaleAt (x : ℝ) (hx : x ∈ Icc a b) :
      (DifferentiableAt ℝ (flowLambda L) x ∧ 0 < flowLambda L x ∧ flowLambda L x ≤ 1 ∧
        10 * flowLambda L x ^ 2 ≤ -timeDeriv L (flowLambda L) x ∧
        -timeDeriv L (flowLambda L) x ≤ A * flowLambda L x ^ 2) ∧
      1 ≤ clockScale L x.toNNReal := by
    obtain ⟨hxc, hs, ht⟩ := hwin x hx
    have hSc := hScale L hLscale T hhistory hstopped x.toNNReal hxc hs (ht.trans (by linarith))
    dsimp only at hSc
    rw [hco x hx] at hSc
    obtain ⟨-, -, -, hdiff, hlam, hn, hDχ, -, hlow, hupp, -, hinv⟩ := hSc
    refine ⟨⟨hdiff, hlam, (hsmall x hx).2.trans (min_le_left _ _), hlow, hupp⟩, ?_⟩
    rw [Real.rpow_one] at hinv
    have hp := mul_le_mul_of_nonneg_left ((hsmall x hx).2.trans (min_le_right _ _)) hA₁.le
    rw [mul_inv_cancel₀ hA₁.ne'] at hp
    have hi : (clockScale L x.toNNReal)⁻¹ ≤ 1 := by
      linarith [inv_nonneg.mpr hDχ.le]
    exact (inv_le_one₀ hn).mp hi
  have hhalf : (0 : ℝ) < βs := by linarith [(hsmall a (left_mem_Icc.mpr hab)).1]
  have hscale (β : ℝ≥0) (hβ : β ∈ Icc βs βt) : 1 ≤ clockScale L β := by
    have h := (hScaleAt (β : ℝ) ⟨NNReal.coe_le_coe.mpr hβ.1, NNReal.coe_le_coe.mpr hβ.2⟩).2
    simpa using h
  obtain ⟨⟨hH, hH', hdH⟩, ⟨hM, hM', hdM⟩⟩ :=
    transforms_regular hL₁ (NNReal.coe_pos.mp hhalf) hcrit hscale
  have hdCirc (β : ℝ≥0) (hβ : β ∈ Icc βs βt) (y : ℝ) (hy : y ∈ Ioo (0 : ℝ) 1) :
      DifferentiableAt ℝ (clockMCirc L β) y := (hdM β hβ y hy).sub (hdH β hβ y hy)
  have hCirc : ContinuousOn (fun p : ℝ≥0 × ℝ => clockMCirc L p.1 p.2)
      (Icc βs βt ×ˢ Ico 0 1) := hM.sub hH
  have hCirc' : ContinuousOn (fun p : ℝ≥0 × ℝ => deriv (clockMCirc L p.1) p.2)
      (Icc βs βt ×ˢ Ioo 0 1) :=
    (hM'.sub hH').congr (fun p hp => deriv_sub (hdM p.1 hp.1 p.2 hp.2) (hdH p.1 hp.1 p.2 hp.2))
  obtain ⟨hPi, hPb⟩ := hPower L hLpow T hhistory hstopped c hc βs βt hst hcrit hstart
    (hstop.trans (by linarith))
  have hzI : z ∈ Ioo (0 : ℝ) 1 := ⟨hz.1, by linarith [hz.2]⟩
  have hzJ : z ∈ Icc (0 : ℝ) (1 / 2) := ⟨hz.1.le, hz.2⟩
  obtain ⟨hPH, hPM, hEqPH, hEqPM⟩ := hProf z hzJ
  simp only [ite_eq_right hz.1.ne'] at hEqPH hEqPM
  have hmass (x : ℝ) (hx : x ∈ Icc a b) :
      |h z x.toNNReal| ≤ B ∧ |m z x.toNNReal| ≤ B := by
    obtain ⟨hxc, hs, ht⟩ := hwin x hx
    have ht' : flowTime L x.toNNReal ≤ T := ht.trans (by linarith)
    obtain ⟨hHfin, hHm, hshort⟩ := hMass L hLmass T hstanding hstopped hvariance _ hxc hs ht'
    obtain ⟨hMfin, hMm, -⟩ := hshort ht
    have hnx := (hScaleAt x hx).2
    have hh := clock_transform_mass hnx (Ioo_subset_Ico_self hzI) hHfin
    have hm := clock_transform_mass hnx (Ioo_subset_Ico_self hzI) hMfin
    have hh' : 0 ≤ clockHTransform L x.toNNReal z ∧ clockHTransform L x.toNNReal z ≤ 3 := by
      refine ⟨hh.1, hh.2.trans ?_⟩
      simpa only [clockHTransform, clockTest, zero_div, sub_zero, one_pow] using hHm
    have hm' : 0 ≤ clockMTransform L x.toNNReal z ∧ clockMTransform L x.toNNReal z ≤ CM := by
      refine ⟨hm.1, hm.2.trans ?_⟩
      simpa only [clockMTransform, clockTest, zero_div, sub_zero, one_pow] using hMm
    have hHp := (hBH z hzJ).trans (le_abs_self BH)
    have hMp := (hBM z hzJ).trans (le_abs_self BM)
    rw [Real.norm_eq_abs] at hHp hMp
    dsimp only [h, m, clockMCirc, B]
    obtain ⟨hHp₁, hHp₂⟩ := abs_le.mp hHp
    obtain ⟨hMp₁, hMp₂⟩ := abs_le.mp hMp
    constructor
    · apply abs_le.mpr
      constructor
      · linarith only [hHp₂, hh'.1, hCM, abs_nonneg BM]
      · linarith only [hHp₁, hh'.2, hCM, abs_nonneg BM]
    · apply abs_le.mpr
      constructor
      · linarith only [hMp₂, hm'.1, hh'.2, hCM, abs_nonneg BH]
      · linarith only [hMp₁, hm'.2, hh'.1, abs_nonneg BH]
  have hODE (x : ℝ) (hx : x ∈ Icc a b) :
      (DifferentiableAt ℝ (fun y : ℝ => h z y.toNNReal) x ∧
        |timeDeriv L (fun y => h z y.toNNReal) x +
          (1 + z) * (deriv (clockHTransform L x.toNNReal) z - deriv (clockHProfile : ℝ → ℝ) z) +
          (1 + 2 / z) * h z x.toNNReal - 2 * h 0 x.toNNReal / z| ≤ E * flowLambda L x ^ c) ∧
      (DifferentiableAt ℝ (fun y : ℝ => m z y.toNNReal) x ∧
        |timeDeriv L (fun y => m z y.toNNReal) x +
          (1 + z) * (deriv (clockMCirc L x.toNNReal) z - deriv (clockMCircProfile : ℝ → ℝ) z) +
          (2 + 2 / z) * m z x.toNNReal - 2 * m 0 x.toNNReal / z| ≤ E * flowLambda L x ^ c) := by
    obtain ⟨hxc, hs, ht⟩ := hwin x hx
    have ht' : flowTime L x.toNNReal ≤ T := ht.trans (by linarith)
    obtain ⟨hHb, hMb, -⟩ :=
      hTransport L hLtrans T hstanding hstopped x.toNNReal hxc hs ht' z hz.1 hz.2
    obtain ⟨-, -, hshort⟩ :=
      hMass L hLmass T hstanding hstopped hvariance x.toNNReal hxc hs ht'
    obtain ⟨-, -, hm⟩ := hshort ht
    obtain ⟨-, -, hHz, hMz, -, -, -, -, -, -, ρ₁, ρ₂, hEqH, hEqM, hρ₁, hρ₂⟩ :=
      hm z hz.1 hz.2
    obtain ⟨-, -, hSourceError⟩ := hSource L hLsource T hstanding hstopped hvariance hlosses
      hrank x.toNNReal hxc hs ht' z hzJ
    dsimp only at hHb hMb hHz hMz hEqH hEqM hρ₁ hρ₂ hSourceError
    rw [hco x hx] at hHb hMb hEqH hEqM hρ₁ hρ₂ hSourceError
    simp only [Real.toNNReal_coe] at hHz hMz
    let β := x.toNNReal
    let H := fun y : ℝ => clockHTransform L y.toNNReal z
    let M := fun y : ℝ => clockMTransform L y.toNNReal z
    let cycle := clockCycleSource L β (clockTest (clockScale L β) z) - clockCycleProfile z
    let vol := clockVolumeSource L β (clockTest (clockScale L β) z) - clockVolumeProfile z
    have hxpos : 0 < x := by linarith [(hsmall x hx).1]
    have hsub (f g : ℝ → ℝ) (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
        timeDeriv L (fun y => f y - g y) x = timeDeriv L f x - timeDeriv L g x := by
      have hj := (mul_pos (Auxiliary774.flowG_pos' hL₁ hxpos.le hxc) (chiReal_pos hxc)).ne'
      have hd (k : ℝ → ℝ) := deriv_eq_timeDeriv_mul hL₁ k hxpos hxc
      apply (mul_left_inj' hj).mp
      rw [sub_mul, ← hd f, ← hd g, ← hd (fun y => f y - g y)]
      exact deriv_sub hf hg
    have hconst (k : ℝ) : timeDeriv L (fun _ => k) x = 0 := by
      simp [timeDeriv_eq _ hxpos.le (hxc : ENNReal.ofReal x < criticalIntensity L),
        derivWithin_of_mem_nhds (Ici_mem_nhds hxpos)]
    have htimeH : timeDeriv L (fun y => h z y.toNNReal) x = timeDeriv L H x := by
      change timeDeriv L (fun y => H y - clockHProfile z) x = _
      rw [hsub _ _ hHb (differentiableAt_const _), hconst, sub_zero]
    have htimeM : timeDeriv L (fun y => m z y.toNNReal) x =
        timeDeriv L M x - timeDeriv L H x := by
      change timeDeriv L (fun y => (M y - H y) - clockMCircProfile z) x = _
      rw [hsub (fun y => M y - H y) (fun _ => clockMCircProfile z)
        (hMb.sub hHb) (differentiableAt_const _), hconst, sub_zero, hsub M H hMb hHb]
    have hdz : deriv (clockMCirc L β) z =
        deriv (clockMTransform L β) z - deriv (clockHTransform L β) z := deriv_sub hMz hHz
    have hR := (hScaleAt x hx).1
    have hpowM := Real.rpow_le_rpow_of_exponent_ge hR.2.1 hR.2.2.1 hcm'
    have hpowS := Real.rpow_le_rpow_of_exponent_ge hR.2.1 hR.2.2.1 hcs'
    have hErr : |ρ₁| + |ρ₂| + (|cycle| + |vol|) ≤ E * flowLambda L x ^ c := by
      have h1 := hρ₁.trans (mul_le_mul_of_nonneg_left hpowM hCM.le)
      have h2 := hρ₂.trans (mul_le_mul_of_nonneg_left hpowM hCM.le)
      have h3 : |cycle| + |vol| ≤ CS * flowLambda L x ^ c :=
        hSourceError.trans (mul_le_mul_of_nonneg_left hpowS hCS.le)
      dsimp only [E]
      linarith only [h1, h2, h3]
    refine ⟨⟨hHb.sub (differentiableAt_const _), ?_⟩,
      ⟨(hMb.sub hHb).sub (differentiableAt_const _), ?_⟩⟩
    · have he : timeDeriv L (fun y => h z y.toNNReal) x +
          (1 + z) * (deriv (clockHTransform L β) z - deriv (clockHProfile : ℝ → ℝ) z) +
          (1 + 2 / z) * h z β - 2 * h 0 β / z = cycle + ρ₁ := by
        rw [htimeH]
        dsimp only [h, H, cycle, β]
        linear_combination hEqH - hEqPH
      rw [he]
      exact (abs_add_le _ _).trans (by linarith [abs_nonneg ρ₂, abs_nonneg vol])
    · have he : timeDeriv L (fun y => m z y.toNNReal) x +
          (1 + z) * (deriv (clockMCirc L β) z - deriv (clockMCircProfile : ℝ → ℝ) z) +
          (2 + 2 / z) * m z β - 2 * m 0 β / z = (vol - cycle) + (ρ₂ - ρ₁) := by
        rw [htimeM, hdz]
        dsimp only [m, clockMCirc, H, M, cycle, vol, β]
        linear_combination hEqM - hEqH - hEqPM
      rw [he]
      have htri (u v : ℝ) : |u - v| ≤ |u| + |v| := by
        simpa only [sub_eq_add_neg, abs_neg] using abs_add_le u (-v)
      exact (abs_add_le _ _).trans ((add_le_add (htri _ _) (htri _ _)).trans (by linarith))
  obtain ⟨hiH, hJH, hboundH⟩ := estimate_scalar hL₁ (NNReal.coe_pos.mp hhalf) hst hcrit hzI
    hc₁ hB.le hA.le hE.le (F := clockHTransform L) (P := clockHProfile) (damping := 1)
    hH hH' hdH hPH (fun x hx => (hScaleAt x hx).1) hPi hPb
    (fun x hx => (hmass x hx).1) (fun x hx => (hODE x hx).1)
  obtain ⟨hiM, hJM, hboundM⟩ := estimate_scalar hL₁ (NNReal.coe_pos.mp hhalf) hst hcrit hzI
    hc₁ hB.le hA.le hE.le (F := clockMCirc L) (P := clockMCircProfile) (damping := 2)
    hCirc hCirc' hdCirc hPM (fun x hx => (hScaleAt x hx).1) hPi hPb
    (fun x hx => (hmass x hx).2) (fun x hx => (hODE x hx).2)
  exact ⟨hiH, hiM, hJH, hJM, hboundH, hboundM⟩

end Z6
