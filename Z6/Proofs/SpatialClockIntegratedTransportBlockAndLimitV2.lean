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
public import Z6.Foundations.FlowVariables
public import Z6.Proofs.LargeContactLowFrequencyCap

/-! # Spatial clock integrated transport: block and limit (conditional on three inputs) -/

open Filter MeasureTheory UnitAddTorus
open Z6.TreeWitnesses (Site)
open scoped NNReal ENNReal Topology ContDiff RealInnerProductSpace

public section

namespace Z6

namespace Auxiliary741

private theorem lam_nonneg (L : ℕ) (β : ℝ) : 0 ≤ flowLambda L β := by
  unfold flowLambda
  have h4 : 0 ≤ continuumC4 := by unfold continuumC4; positivity
  exact mul_nonneg h4 (div_nonneg (sq_nonneg _) (pow_nonneg (flowS_nonneg L β) 3))

private theorem ell_nonneg (L : ℕ) (βs βt : ℝ≥0) (hst : βs ≤ βt)
    (hcrit : (βt : ℝ≥0∞) < criticalIntensity L) :
    0 ≤ F18.weightedTimeIntegral L (flowTime L βs) (flowTime L βt) (fun _ => 1) := by
  have hmono : flowTime L (βs : ℝ) ≤ flowTime L (βt : ℝ) :=
    Auxiliary269.flowTime_mono_real βs.coe_nonneg (by exact_mod_cast hst) (by simpa using hcrit)
  unfold F18.weightedTimeIntegral
  have hempty : {v : ℝ | 0 ≤ v ∧ ENNReal.ofReal v < criticalIntensity L ∧
      flowTime L v ∈ Set.Ioc (flowTime L (βt : ℝ)) (flowTime L (βs : ℝ))} = ∅ := by
    ext v
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
    intro _ _ h
    exact absurd (lt_of_lt_of_le h.1 h.2) (not_lt.mpr hmono)
  simp only [hempty, MeasureTheory.setIntegral_empty, sub_zero]
  have hmeas : MeasurableSet {v : ℝ | 0 ≤ v ∧ ENNReal.ofReal v < criticalIntensity L} :=
    (measurableSet_le measurable_const measurable_id).inter
      (measurableSet_lt ENNReal.measurable_ofReal measurable_const)
  apply MeasureTheory.setIntegral_nonneg_of_ae_restrict
  refine MeasureTheory.ae_restrict_of_ae_restrict_of_subset
    (t := {v : ℝ | 0 ≤ v ∧ ENNReal.ofReal v < criticalIntensity L}) ?_ ?_
  · exact fun v hv => ⟨hv.1, hv.2.1⟩
  · refine MeasureTheory.ae_restrict_of_forall_mem hmeas (fun v hv => ?_)
    have hχ := (chiReal_pos hv.2).le
    have hG := flowG_nonneg hv.2
    have hl := lam_nonneg L v
    simp only [Pi.zero_apply, mul_one]
    positivity

end Auxiliary741

set_option linter.unusedVariables false in
theorem spatial_clock_integrated_transport_block_and_limit_of_inputs_v2
    (h_stopped_spatial_clock_integrated_transport_formula :
      ∀ (Cb CopAbs : ℝ) (δ c₀ Ce : ℝ) (K K' : ℕ → ℝ) (hδ : δ ≤ 1e-8) (hc₀ : 0 < c₀) (hc₀₁ : c₀ ≤ 1)
    (Cboundary : ℝ) (q : ℕ) (hq : IsClockCutOrder q) (ℓ₀ : ℝ) (hℓ₀ : 0 < ℓ₀)
    (rowLoss rowDecay rowWindow rowPower rowWidth : ℝ),
    ∀ M_B : ℝ,
    ∃ τe₀ > (0 : ℝ), ∀ τe : ℝ, 0 < τe → τe ≤ τe₀ →
    ∀ (earlyCut : ℝ) (earlyErr : ℝ) (Cfixed : ℝ),
    ∃ c > (0 : ℝ),
    ∀ (Klook : ℝ) (rowContactOrder rowMomentOrder rowTailOrder : ℕ)
      (Re ae rowRadius rowThreshold rowCut CI Cweak Cop Cprofile Cmark : ℝ) (Cform : ℕ → ℝ)
      (rowCutConst rowPairConst rowTailConst rowPivotalConst rowSourceConst rowTraceConst
        rowSplitConst rowEnvelopeConst : ℝ),
    ∀ (profileOrder : ℕ), 1 ≤ profileOrder → ∃ C > (0 : ℝ),
      ∃ L₀ : ℕ, 1 ≤ L₀ ∧ ∀ L ≥ L₀, ∀ T : ℝ,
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
        let hzero : F22.IsRadialClockParameter (0 : ℝ) := fun _ _ => by simp
        let Xdiff (z : ℝ) (hz : F22.IsRadialClockParameter z) (b : ℝ≥0) :=
          clockX L b z - stationarySpatialClockProfile z hz
        let J (z : ℝ) (hz : F22.IsRadialClockParameter z) :=
          F18.weightedTimeIntegral L s t (Xdiff z hz)
        let K₂ (z : ℝ) := 2 * ∫ r in (0 : ℝ)..1, r * clockRadialKernel z r
        (∀ z ∈ Set.Icc (0 : ℝ) (1 / 2), ∃ hz : F22.IsRadialClockParameter z,
          IntervalIntegrable (fun r => r * clockRadialKernel z r) volume 0 1 ∧
          IntervalIntegrable (fun r =>
            3 * (1 - r) ^ 2 * (r * (1 + 2 * r)) * clockRadialKernel z r) volume 0 1 ∧
          IntervalIntegrable (fun b => weight b * Xdiff z hz b.toNNReal) volume (βs : ℝ) (βt : ℝ) ∧
          |J z hz - K₂ z * J 0 hzero| ≤ C * z * flowLambda L βs ^ c) ∧
        IntervalIntegrable weight volume (βs : ℝ) (βt : ℝ) ∧
        IntervalIntegrable (fun b => weight b * spatialClockDiscrepancy L b.toNNReal)
          volume (βs : ℝ) (βt : ℝ) ∧
        J 0 hzero = F18.weightedTimeIntegral L s t (spatialClockDiscrepancy L) ∧
        (F18.weightedTimeIntegral L s t (fun _ => 1) ≤ ℓ₀ →
          let D := Metric.closedBall (1 / 4 : ℂ) (1 / 8)
          let profileC (z : ℂ) :=
            (∫ r in (0 : ℝ)..1,
              ((3 * (1 - r) ^ 2 * (r * (1 + 2 * r)) : ℝ) : ℂ) * clockRadialKernel z r) / 3
          let XdiffC (z : ℂ) (b : ℝ≥0) := clockX L b z - profileC z
          let Jc (z : ℂ) := Complex.mk
            (F18.weightedTimeIntegral L s t (fun b => (XdiffC z b).re))
            (F18.weightedTimeIntegral L s t (fun b => (XdiffC z b).im))
          let K₂c (z : ℂ) := 2 * ∫ r in (0 : ℝ)..1, (r : ℂ) * clockRadialKernel z r
          let E (z : ℂ) := Jc z - K₂c z * Jc 0
          (∀ z ∈ insert 0 D, ∃ hz : F22.IsRadialClockParameter z,
            profileC z = stationarySpatialClockProfile z hz ∧
            IntervalIntegrable (fun b => (weight b : ℂ) * XdiffC z b.toNNReal)
              volume (βs : ℝ) (βt : ℝ) ∧
            IntervalIntegrable (fun r => (r : ℂ) * clockRadialKernel z r) volume 0 1 ∧
            IntervalIntegrable (fun r =>
              ((3 * (1 - r) ^ 2 * (r * (1 + 2 * r)) : ℝ) : ℂ) * clockRadialKernel z r) volume 0 1) ∧
          Jc 0 = (J 0 hzero : ℂ) ∧
          (∀ z ∈ Set.Icc (0 : ℝ) (1 / 2), ∀ hz : F22.IsRadialClockParameter z,
            E (z : ℂ) = ((J z hz - K₂ z * J 0 hzero : ℝ) : ℂ)) ∧
          AnalyticOnNhd ℂ E D ∧ (∀ z ∈ D, ‖E z‖ ≤ C * ℓ₀)))
    (h_stopped_spatial_clock_admissible_block_bound :
      ∀ (Cb CopAbs : ℝ) (δ c₀ Ce : ℝ) (K K' : ℕ → ℝ) (hδ : δ ≤ 1e-8) (hc₀ : 0 < c₀) (hc₀₁ : c₀ ≤ 1)
    (Cboundary : ℝ) (q : ℕ) (hq : IsClockCutOrder q) (ℓ₀ : ℝ) (hℓ₀ : 0 < ℓ₀)
    (rowLoss rowDecay rowWindow rowPower rowWidth : ℝ),
    ∀ M_B : ℝ,
    ∃ τe₀ > (0 : ℝ), ∀ τe : ℝ, 0 < τe → τe ≤ τe₀ →
    ∀ (earlyCut : ℝ) (earlyErr : ℝ) (Cfixed : ℝ),
    ∃ powers : List (ℝ≥0 × Set.Ici (1 : ℝ) × Set.Ioi (0 : ℝ)),
    ∀ (Klook : ℝ) (rowContactOrder rowMomentOrder rowTailOrder : ℕ)
      (Re ae rowRadius rowThreshold rowCut CI Cweak Cop Cprofile Cmark : ℝ) (Cform : ℕ → ℝ)
      (rowCutConst rowPairConst rowTailConst rowPivotalConst rowSourceConst rowTraceConst
        rowSplitConst rowEnvelopeConst : ℝ),
    ∀ (profileOrder : ℕ), 1 ≤ profileOrder → ∃ C > (0 : ℝ),
    ∃ terms : List ClockErrorTerm, terms.map (fun e => (e.power, e.base, e.exponent)) = powers ∧
      (∀ e ∈ terms, 0 ≤ e.coefficient) ∧
      ∃ L₀ : ℕ, 1 ≤ L₀ ∧ ∀ L ≥ L₀, ∀ T : ℝ,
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
        let ell := F18.weightedTimeIntegral L s t (fun _ => 1)
        ell ≤ ℓ₀ →
        IntervalIntegrable weight volume (βs : ℝ) (βt : ℝ) ∧
        IntervalIntegrable (fun b => weight b * spatialClockDiscrepancy L b.toNNReal)
          volume (βs : ℝ) (βt : ℝ) ∧
        ∀ m ≥ 3 * q + 10,
          |F18.weightedTimeIntegral L s t (spatialClockDiscrepancy L)| ≤
            C * ell * (m : ℝ) ^ (-(2 : ℤ)) + clockAdmissibleError terms m (flowLambda L βs))
    (h_spatial_clock_discrepancy_improper_integral_converges :
      ∀ (δ Bbar : ℝ) (hδ : 0 < δ) (hδ₁ : δ ≤ 1e-8) (hBbar : 1 < Bbar)
    (rankFloor momentOrder profileOrder : ℕ) (Klook : ℝ) (hKlook : 0 ≤ Klook),
    1 ≤ profileOrder →
    ∃ L₀ : ℕ, 1 ≤ L₀ ∧ ∀ L ≥ L₀,
      (∀ β₀ βt : ℝ≥0, β₀ ≤ βt → (βt : ℝ≥0∞) < criticalIntensity L →
        flowTime L β₀ = entryS0 L →
        IntervalIntegrable (fun b : ℝ => flowLambda L b * spatialClockDiscrepancy L b.toNNReal *
          (flowG L b * chiReal L b)) volume (β₀ : ℝ) (βt : ℝ)) ∧
      ∃ Jx : ℝ, Tendsto (fun t => F18.weightedTimeIntegral L (entryS0 L) t
        (spatialClockDiscrepancy L)) atTop (𝓝 Jx))
    (Cb CopAbs : ℝ) (δ c₀ Ce : ℝ) (K K' : ℕ → ℝ) (hδ : δ ≤ 1e-8) (hc₀ : 0 < c₀) (hc₀₁ : c₀ ≤ 1)
    (Cboundary : ℝ) (q : ℕ) (hq : IsClockCutOrder q) (ℓ₀ : ℝ) (hℓ₀ : 0 < ℓ₀)
    (rowLoss rowDecay rowWindow rowPower rowWidth : ℝ) :
        ∀ M_B : ℝ,
    ∃ τe₀ > (0 : ℝ), ∀ τe : ℝ, 0 < τe → τe ≤ τe₀ →
    ∀ (earlyCut : ℝ) (earlyErr : ℝ) (Cfixed : ℝ),
    ∃ c > (0 : ℝ),
    ∃ powers : List (ℝ≥0 × Set.Ici (1 : ℝ) × Set.Ioi (0 : ℝ)),
    ∀ (Klook : ℝ) (rowContactOrder rowMomentOrder rowTailOrder : ℕ)
      (Re ae rowRadius rowThreshold rowCut CI Cweak Cop Cprofile Cmark : ℝ) (Cform : ℕ → ℝ)
      (rowCutConst rowPairConst rowTailConst rowPivotalConst rowSourceConst rowTraceConst
        rowSplitConst rowEnvelopeConst : ℝ),
    ∀ (profileOrder : ℕ), 1 ≤ profileOrder → ∃ C > (0 : ℝ),
    ∃ terms : List ClockErrorTerm, terms.map (fun e => (e.power, e.base, e.exponent)) = powers ∧
      (∀ e ∈ terms, 0 ≤ e.coefficient) ∧
    ∃ L₀ : ℕ, 1 ≤ L₀ ∧ ∀ L ≥ L₀,
      (∀ T ≥ entryS0 L,
        EntryStanding L δ (max 2 M_B) c₀ K K' T
            Cb CopAbs Klook profileOrder Cop Cprofile Cmark Cform CI Cweak τe Re ae
            rowLoss rowDecay rowWindow rowPower rowWidth rowContactOrder rowMomentOrder rowTailOrder
            rowRadius rowThreshold rowCut rowCutConst rowPairConst rowTailConst rowPivotalConst
            rowSourceConst rowTraceConst rowSplitConst rowEnvelopeConst ∧ ClockStoppedBounds L δ M_B (entryS0 L) T) →
      EntryStrictVariance Ce L →
      EntryPositiveLosses L →
      EntryFixedRank Cboundary (clockMaxRank q) (1 / 2) earlyCut earlyErr 1 Cfixed L →
      (∀ T : ℝ,
        ∀ βs βt : ℝ≥0, βs ≤ βt → (βt : ℝ≥0∞) < criticalIntensity L →
          entryS0 L ≤ flowTime L βs → flowTime L βt ≤ T - 1 →
          let s := flowTime L βs
          let t := flowTime L βt
          let weight (b : ℝ) := flowLambda L b * (flowG L b * chiReal L b)
          let hzero : F22.IsRadialClockParameter (0 : ℝ) := fun _ _ => by simp
          let Xdiff (z : ℝ) (hz : F22.IsRadialClockParameter z) (b : ℝ≥0) :=
            clockX L b z - stationarySpatialClockProfile z hz
          let J (z : ℝ) (hz : F22.IsRadialClockParameter z) :=
            F18.weightedTimeIntegral L s t (Xdiff z hz)
          let K₂ (z : ℝ) := 2 * ∫ r in (0 : ℝ)..1, r * clockRadialKernel z r
          (∀ z ∈ Set.Icc (0 : ℝ) (1 / 2), ∃ hz : F22.IsRadialClockParameter z,
            IntervalIntegrable (fun r => r * clockRadialKernel z r) volume 0 1 ∧
            IntervalIntegrable (fun r =>
              3 * (1 - r) ^ 2 * (r * (1 + 2 * r)) * clockRadialKernel z r) volume 0 1 ∧
            IntervalIntegrable (fun b => weight b * Xdiff z hz b.toNNReal) volume (βs : ℝ) (βt : ℝ) ∧
            |J z hz - K₂ z * J 0 hzero| ≤ C * z * flowLambda L βs ^ c) ∧
          IntervalIntegrable weight volume (βs : ℝ) (βt : ℝ) ∧
          IntervalIntegrable (fun b => weight b * spatialClockDiscrepancy L b.toNNReal)
            volume (βs : ℝ) (βt : ℝ) ∧
          J 0 hzero = F18.weightedTimeIntegral L s t (spatialClockDiscrepancy L) ∧
          let ell := F18.weightedTimeIntegral L s t (fun _ => 1)
          ell ≤ ℓ₀ → ∀ m ≥ 3 * q + 10,
            |J 0 hzero| ≤ C * ell * (m : ℝ) ^ (-(2 : ℤ)) +
              clockAdmissibleError terms m (flowLambda L βs)) ∧
      (∀ β₀ βt : ℝ≥0, β₀ ≤ βt → (βt : ℝ≥0∞) < criticalIntensity L →
        flowTime L β₀ = entryS0 L →
        IntervalIntegrable (fun b : ℝ => flowLambda L b * spatialClockDiscrepancy L b.toNNReal *
          (flowG L b * chiReal L b)) volume (β₀ : ℝ) (βt : ℝ)) ∧
      ∃ Jx : ℝ, Tendsto (fun t => F18.weightedTimeIntegral L (entryS0 L) t
        (spatialClockDiscrepancy L)) atTop (𝓝 Jx)
  := by
  classical
  intro M_B
  obtain ⟨τ₁, hτ₁, h1⟩ := h_stopped_spatial_clock_integrated_transport_formula Cb CopAbs δ c₀ Ce K K'
    hδ hc₀ hc₀₁ Cboundary q hq ℓ₀ hℓ₀ rowLoss rowDecay rowWindow rowPower rowWidth M_B
  obtain ⟨τ₂, hτ₂, h2⟩ := h_stopped_spatial_clock_admissible_block_bound Cb CopAbs δ c₀ Ce K K'
    hδ hc₀ hc₀₁ Cboundary q hq ℓ₀ hℓ₀ rowLoss rowDecay rowWindow rowPower rowWidth M_B
  refine ⟨min τ₁ τ₂, lt_min hτ₁ hτ₂, fun τe hτe hτe' earlyCut earlyErr Cfixed => ?_⟩
  obtain ⟨c, hc, h1⟩ := h1 τe hτe (hτe'.trans (min_le_left _ _)) earlyCut earlyErr Cfixed
  obtain ⟨powers, h2⟩ := h2 τe hτe (hτe'.trans (min_le_right _ _)) earlyCut earlyErr Cfixed
  refine ⟨c, hc, powers, ?_⟩
  intro Klook rco rmo rto Re ae rr rth rcu CI Cweak Cop Cprofile Cmark Cform r1 r2 r3 r4 r5 r6 r7 r8
    profileOrder hpo
  obtain ⟨L₃, hL₃, h3⟩ := h_spatial_clock_discrepancy_improper_integral_converges 1e-8 2
    (by norm_num) le_rfl (by norm_num) 0 0 1 0 le_rfl le_rfl
  obtain ⟨C1, hC1, L1, hL1, h1'⟩ := h1 Klook rco rmo rto Re ae rr rth rcu CI Cweak Cop Cprofile Cmark
    Cform r1 r2 r3 r4 r5 r6 r7 r8 profileOrder hpo
  obtain ⟨C2, hC2, terms, hterms, hnn, L2, hL2, h2'⟩ := h2 Klook rco rmo rto Re ae rr rth rcu CI Cweak
    Cop Cprofile Cmark Cform r1 r2 r3 r4 r5 r6 r7 r8 profileOrder hpo
  refine ⟨max C1 C2, lt_max_of_lt_left hC1, terms, hterms, hnn,
    max (max L1 L2) L₃, le_max_of_le_right hL₃, ?_⟩
  intro L hL hall hSV hPL hFR
  have hLa : L1 ≤ L := (le_max_left _ _).trans ((le_max_left _ _).trans hL)
  have hLb : L2 ≤ L := (le_max_right _ _).trans ((le_max_left _ _).trans hL)
  have hLc : L₃ ≤ L := (le_max_right _ _).trans hL
  refine ⟨?_, (h3 L hLc)⟩
  intro T βs βt hst hcrit hs ht
  have hmono : flowTime L (βs : ℝ) ≤ flowTime L (βt : ℝ) :=
    Auxiliary269.flowTime_mono_real βs.coe_nonneg (by exact_mod_cast hst) (by simpa using hcrit)
  have hT : entryS0 L ≤ T := by
    have : flowTime L (βs : ℝ) ≤ T - 1 := hmono.trans ht
    linarith
  have hist := hall T hT
  have r1' := h1' L hLa T hist.1 hist.2 hSV hPL hFR βs βt hst hcrit hs ht
  have r2' := h2' L hLb T hist.1 hist.2 hSV hPL hFR βs βt hst hcrit hs ht
  have hell := Auxiliary741.ell_nonneg L βs βt hst hcrit
  have hlam := Auxiliary741.lam_nonneg L (βs : ℝ)
  obtain ⟨hA, hw, hdisc, hJ, -⟩ := r1'
  refine ⟨fun z hz => ?_, hw, hdisc, hJ, ?_⟩
  · obtain ⟨hzz, a, b, c', d⟩ := hA z hz
    refine ⟨hzz, a, b, c', d.trans ?_⟩
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_left _ _) hz.1) (Real.rpow_nonneg hlam _)
  · intro ell hle m hm
    obtain ⟨-, -, hb⟩ := r2' hle
    refine (hJ ▸ hb m hm).trans ?_
    have hm0 : (0 : ℝ) ≤ (m : ℝ) ^ (-(2 : ℤ)) := zpow_nonneg (Nat.cast_nonneg m) _
    have := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_right C1 C2) hell) hm0
    linarith

end Z6
