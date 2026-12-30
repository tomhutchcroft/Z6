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
public import Z6.Defs.Sec2
import Z6.Common.FlowRatesContinuous
import Z6.Proofs.SpatialClockDiscrepancyImproperIntegralConvergesAux2

/-! # Triangular derivatives for stopped log amplitudes -/

public section

open Filter MeasureTheory UnitAddTorus Asymptotics
open scoped NNReal ENNReal Topology ContDiff RealInnerProductSpace
open Z6.TreeWitnesses (Site)

namespace Z6

namespace Auxiliary2322

private theorem pos_of_entry {L : ℕ} (hL : 1 ≤ L) {x : ℝ} (hx : 0 ≤ x)
    (ht : entryS0 L ≤ flowTime L x) : 0 < x := by
  have hr : 0 < entryR L := lt_of_lt_of_le zero_lt_one (one_le_entryR hL)
  exact hx.lt_of_ne fun h => by
    rw [← h, Auxiliary774.flowTime_zero] at ht
    exact (sq_pos_of_pos hr).not_ge ht

private theorem weight_continuousOn {L : ℕ} (hL : 1 ≤ L) :
    ContinuousOn (fun b => flowLambda L b * (flowG L b * chiReal L b))
      {b : ℝ | 0 < b ∧ ENNReal.ofReal b < criticalIntensity L} := by
  have hχ := Auxiliary269.analyticOnNhd_chiReal L
  refine (Common.ParametricScore.flowLambda_continuousOn hL).mul
    (ContinuousOn.mul ?_ hχ.continuousOn)
  refine (hχ.deriv.continuousOn.div (hχ.continuousOn.pow 2)
    (fun _ hb => pow_ne_zero _ (chiReal_pos hb.2).ne')).congr ?_
  intro b hb
  exact flowG_eq_deriv L hb.1

private theorem weight_integrable {L : ℕ} (hL : 1 ≤ L) {a b : ℝ} (ha : 0 ≤ a)
    (hab : a ≤ b) (hb : ENNReal.ofReal b < criticalIntensity L)
    (ht : flowTime L a = entryS0 L) :
    IntervalIntegrable (fun x => flowLambda L x * (flowG L x * chiReal L x))
      volume a b := by
  apply ContinuousOn.intervalIntegrable_of_Icc hab
  exact (weight_continuousOn hL).mono fun x hx =>
    ⟨(pos_of_entry hL ha ht.ge).trans_le hx.1, (ENNReal.ofReal_le_ofReal hx.2).trans_lt hb⟩

/-- Both orders of the endpoints are needed for the derivative at entry. -/
private theorem signed_integral {L : ℕ} (hL : 1 ≤ L) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hac : ENNReal.ofReal a < criticalIntensity L) (hbc : ENNReal.ofReal b < criticalIntensity L) :
    F18.weightedTimeIntegral L (flowTime L a) (flowTime L b) (fun _ => 1) =
      ∫ v in a..b, flowLambda L v * (flowG L v * chiReal L v) := by
  rcases le_total a b with hab | hba
  · exact Auxiliary774.wti_one_eq_integral hL ha hab hbc
  · rw [intervalIntegral.integral_symm, ← Auxiliary774.wti_one_eq_integral hL hb hba hac]
    exact (neg_sub _ _).symm

private theorem primitive {L : ℕ} (hL : 1 ≤ L) {x : ℝ} (hx : 0 < x)
    (hxc : ENNReal.ofReal x < criticalIntensity L) (ht : entryS0 L ≤ flowTime L x) :
    let ell (b : ℝ) := F18.weightedTimeIntegral L (entryS0 L) (flowTime L b) (fun _ => 1)
    DifferentiableWithinAt ℝ ell (Set.Ici 0) x ∧ timeDeriv L ell x = flowLambda L x := by
  intro ell
  obtain ⟨a, ha, hat⟩ := Auxiliary774.exists_start hL hx.le hxc ht
  have hac := (ENNReal.ofReal_le_ofReal ha.2).trans_lt hxc
  have hopen : IsOpen {b : ℝ | 0 < b ∧ ENNReal.ofReal b < criticalIntensity L} :=
    isOpen_Ioi.inter (isOpen_lt ENNReal.continuous_ofReal continuous_const)
  have hmem := hopen.mem_nhds (show 0 < x ∧ ENNReal.ofReal x < criticalIntensity L from ⟨hx, hxc⟩)
  have hc := weight_continuousOn hL
  have hd : HasDerivAt ell (flowLambda L x * (flowG L x * chiReal L x)) x := by
    refine (intervalIntegral.integral_hasDerivAt_right
      (weight_integrable hL ha.1 ha.2 hxc hat)
      (hc.stronglyMeasurableAtFilter hopen x ⟨hx, hxc⟩)
      (hc.continuousAt hmem)).congr_of_eventuallyEq ?_
    filter_upwards [hmem] with b hb
    dsimp only [ell]
    rw [← hat]
    exact signed_integral hL ha.1 hb.1.le hac hb.2
  refine ⟨hd.differentiableAt.differentiableWithinAt, ?_⟩
  rw [timeDeriv_eq _ hx.le hxc, derivWithin_of_mem_nhds (Ici_mem_nhds hx), hd.deriv]
  exact mul_div_cancel_right₀ _ (mul_pos (Auxiliary774.flowG_pos' hL hx.le hxc) (chiReal_pos hxc)).ne'

private theorem diff_logV {L : ℕ} {x : ℝ} (hx : 0 < x) (hc : ENNReal.ofReal x < criticalIntensity L)
    (hm : ∀ᶠ b in 𝓝[Set.Ici 0] x, DifferentiableWithinAt ℝ
      (fun z : ℝ => (volumeSecondMoment L z.toNNReal).toReal) (Set.Ici 0) b) :
    DifferentiableWithinAt ℝ (fun b => Real.log (flowV L b)) (Set.Ici 0) x := by
  have hd := (Auxiliary269.analyticOnNhd_chiReal L x ⟨hx, hc⟩).differentiableAt.differentiableWithinAt
    (s := Set.Ici 0)
  have hne := (chiReal_pos hc).ne'
  have hV : DifferentiableWithinAt ℝ (flowV L) (Set.Ici 0) x :=
    ((hm.self_of_nhdsWithin hx.le).div hd hne).div (hd.pow 2) (pow_ne_zero _ hne)
  exact hV.log (flowV_pos hc).ne'

private theorem time_add {L : ℕ} {x : ℝ} {f g : ℝ → ℝ}
    (hf : DifferentiableWithinAt ℝ f (Set.Ici 0) x) (hg : DifferentiableWithinAt ℝ g (Set.Ici 0) x) :
    timeDeriv L (fun b => f b + g b) x = timeDeriv L f x + timeDeriv L g x := by
  unfold timeDeriv
  rw [derivWithin_fun_add hf hg, add_div]

private theorem time_mul {L : ℕ} {x : ℝ} {f : ℝ → ℝ}
    (hf : DifferentiableWithinAt ℝ f (Set.Ici 0) x) (c : ℝ) :
    timeDeriv L (fun b => c * f b) x = c * timeDeriv L f x := by
  unfold timeDeriv
  rw [derivWithin_const_mul c hf, mul_div_assoc]

private theorem time_half {L : ℕ} {x : ℝ} (f : ℝ → ℝ) :
    timeDeriv L (fun b => f b / 2) x = timeDeriv L f x / 2 := by
  unfold timeDeriv
  rw [derivWithin_div_const, div_right_comm]

/-- The residuals are specified exactly, so the two evolution equations suffice
for the cancellation after differentiating the three corrected coordinates. -/
private theorem coordinates {L : ℕ} {b : ℝ} {ell : ℝ → ℝ}
    (hG : DifferentiableWithinAt ℝ (fun z => Real.log (flowG L z)) (Set.Ici 0) b)
    (hV : DifferentiableWithinAt ℝ (fun z => Real.log (flowV L z)) (Set.Ici 0) b)
    (hS : DifferentiableWithinAt ℝ (fun z => Real.log (flowS L z)) (Set.Ici 0) b)
    (hv : DifferentiableWithinAt ℝ (vRate L) (Set.Ici 0) b)
    (hu : DifferentiableWithinAt ℝ (uRate L) (Set.Ici 0) b)
    (he : DifferentiableWithinAt ℝ ell (Set.Ici 0) b)
    (he' : timeDeriv L ell b = flowLambda L b) (F_V F_S h d x : ℝ)
    (hv' : timeDeriv L (vRate L) b + (1 + gRate L b + vRate L b / 3) * vRate L b =
      F_V - 3 * gRate L b)
    (hu' : timeDeriv L (uRate L) b + (1 + gRate L b + uRate L b) * uRate L b =
      F_S - 2 * gRate L b) :
    let calG (z : ℝ) := Real.log (flowG L z) + 3 * ell z
    let calV (z : ℝ) := Real.log (flowV L z) + vRate L z + 6 * ell z
    let calS (z : ℝ) := Real.log (flowS L z) + uRate L z + ell z / 2
    let g := gRate L b
    let v := vRate L b
    let u := uRate L b
    let lam := flowLambda L b
    let rg := g + 3 * lam + 2 * lam * h
    let rv := F_V - 5 * g + 2 * lam * h + 6 * lam * d
    let rs := F_S - (13 / 6) * g - lam * (h / 3 - 2 * x)
    (∀ f ∈ [calG, calV, calS], DifferentiableWithinAt ℝ f (Set.Ici 0) b) ∧
    timeDeriv L calG b = -2 * lam * h + rg ∧
    timeDeriv L calV b = -6 * lam * (h + d) + rv + 2 * rg - g * v - v ^ 2 / 3 ∧
    timeDeriv L calS b = -2 * lam * x + rs + rg / 6 - g * u - u ^ 2 := by
  dsimp only
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl
    · exact hG.fun_add (he.const_mul 3)
    · exact (hV.fun_add hv).fun_add (he.const_mul 6)
    · exact (hS.fun_add hu).fun_add (he.div_const 2)
  · rw [time_add hG (he.const_mul 3), time_mul he, he', gRate]
    ring
  · rw [time_add (hV.fun_add hv) (he.const_mul 6), time_add hV hv, time_mul he, he',
      eq_sub_of_add_eq hv']
    unfold vRate
    ring
  · rw [time_add (hS.fun_add hu) (he.div_const 2), time_add hS hu, time_half, he',
      eq_sub_of_add_eq hu']
    unfold uRate
    ring

end Auxiliary2322

/-- Conditional on the four statements taken as hypotheses. -/
theorem stopped_log_amplitude_triangular_derivative_identities_of_inputs_v2
    (h_scalar_evolution : ∀ (L : ℕ) (hL : 1 ≤ L) (β : ℝ≥0) (hβ0 : 0 < β)
    (hβ : (β : ℝ≥0∞) < criticalIntensity L),
    let m₂ : ℝ → ℝ := fun b => (volumeSecondMoment L b.toNNReal).toReal
    let s₂ : ℝ → ℝ := fun b => (spatialSecondMoment L b.toNNReal).toReal
    ((∀ᶠ b in 𝓝[Set.Ici 0] (β : ℝ), DifferentiableWithinAt ℝ m₂ (Set.Ici 0) b) ∧
      DifferentiableWithinAt ℝ (derivWithin m₂ (Set.Ici 0)) (Set.Ici 0) β ∧
      DifferentiableWithinAt ℝ (vRate L) (Set.Ici 0) β ∧
      timeDeriv L (vRate L) β + (1 + gRate L β + vRate L β / 3) * vRate L β =
        (derivWithin (derivWithin m₂ (Set.Ici 0)) (Set.Ici 0) β /
              (flowG L β ^ 2 * chiReal L β ^ 2 * m₂ β) - 12 - 6 * vRate L β -
            2 / 3 * vRate L β ^ 2) - 3 * gRate L β) ∧
    ((∀ᶠ b in 𝓝[Set.Ici 0] (β : ℝ), DifferentiableWithinAt ℝ s₂ (Set.Ici 0) b) ∧
      DifferentiableWithinAt ℝ (derivWithin s₂ (Set.Ici 0)) (Set.Ici 0) β ∧
      DifferentiableWithinAt ℝ (uRate L) (Set.Ici 0) β ∧
      timeDeriv L (uRate L) β + (1 + gRate L β + uRate L β) * uRate L β =
        (derivWithin (derivWithin s₂ (Set.Ici 0)) (Set.Ici 0) β /
              (flowG L β ^ 2 * chiReal L β ^ 2 * s₂ β) - 6 - 4 * uRate L β) -
          2 * gRate L β) ∧
    (DifferentiableWithinAt ℝ (flowLambda L) (Set.Ici 0) β ∧
      timeDeriv L (flowLambda L) β = (2 * vRate L β - 3 * uRate L β) * flowLambda L β))
    (h_clock_scalar_forcings_and_corrected_B : ∀ (R : ℕ) (hR : 2700 ≤ R) (hReven : Even R) (Cb CopAbs : ℝ) (Cboundary δ c₀ Cvar : ℝ) (K K' : ℕ → ℝ)
    (hδ : δ ≤ 1e-8) (hc₀ : 0 < c₀) (hc₀₁ : c₀ ≤ 1) (rowLoss rowDecay rowWindow rowPower rowWidth : ℝ),
    ∀ M_B : ℝ,
    ∃ τe₀ > (0 : ℝ), ∀ τe : ℝ, 0 < τe → τe ≤ τe₀ →
    ∀ (γ : ℝ) (ce : ℝ) (Ce : ℝ), 0 < γ → 0 < ce → 0 < Ce →
    ∃ c > (0 : ℝ),
    ∀ (Klook : ℝ) (profileOrder rowContactOrder rowMomentOrder rowTailOrder : ℕ)
      (Re ae rowRadius rowThreshold rowCut CI Cweak Cop Cprofile Cmark : ℝ) (Cform : ℕ → ℝ)
      (rowCutConst rowPairConst rowTailConst rowPivotalConst rowSourceConst rowTraceConst
        rowSplitConst rowEnvelopeConst : ℝ),
    1 ≤ profileOrder →
    ∃ C > (0 : ℝ), ∃ L₀ : ℕ, 1 ≤ L₀ ∧
    ∀ L ≥ L₀, ∀ T : ℝ,
      EntryStanding L δ (max 2 M_B) c₀ K K' T
          Cb CopAbs Klook profileOrder Cop Cprofile Cmark Cform CI Cweak τe Re ae
          rowLoss rowDecay rowWindow rowPower rowWidth rowContactOrder rowMomentOrder rowTailOrder
          rowRadius rowThreshold rowCut rowCutConst rowPairConst rowTailConst rowPivotalConst
          rowSourceConst rowTraceConst rowSplitConst rowEnvelopeConst →
      EntryStrictVariance Cvar L → EntryFixedRank Cboundary R (1 / 2) γ ce 1 Ce L →
      ClockStoppedBounds L δ M_B (entryS0 L) T →
      ∃ rg rv rB : ℝ≥0 → ℝ,
      (∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
        entryS0 L ≤ flowTime L β → flowTime L β ≤ T →
          let m₂ : ℝ → ℝ := fun b => (volumeSecondMoment L b.toNNReal).toReal
          let F_V := derivWithin (derivWithin m₂ (Set.Ici 0)) (Set.Ici 0) β /
            (flowG L β ^ 2 * chiReal L β ^ 2 * m₂ β) -
            12 - 6 * vRate L β - (2 / 3) * vRate L β ^ 2
          let lam := flowLambda L β
          let h := clockDiscrepancyH L β
          let d := clockDiscrepancyD L β
          volumeSecondMoment L β < ⊤ ∧ 0 < m₂ β ∧ 0 < flowG L β ∧ 0 < chiReal L β ∧
          0 < lam ∧ DifferentiableWithinAt ℝ (fun b => Real.log (flowG L b)) (Set.Ici 0) β ∧
          (∀ᶠ b in 𝓝[Set.Ici 0] (β : ℝ), DifferentiableWithinAt ℝ m₂ (Set.Ici 0) b) ∧
          DifferentiableWithinAt ℝ (derivWithin m₂ (Set.Ici 0)) (Set.Ici 0) β ∧
          gRate L β + 3 * lam = -2 * lam * h + rg β ∧
          F_V - 5 * gRate L β = -2 * lam * h - 6 * lam * d + rv β ∧
          |rg β| + |rv β| ≤ C * lam ^ (1 + c) ∧
          let Q : ℝ → ℝ := fun b => 2 * Real.log (flowB L b) + vRate L b
          0 < flowB L β ∧ DifferentiableWithinAt ℝ (flowTime L) (Set.Ici 0) β ∧
          0 < derivWithin (flowTime L) (Set.Ici 0) β ∧
          DifferentiableWithinAt ℝ Q (Set.Ici 0) β ∧
          timeDeriv L Q β = F_V - 5 * gRate L β - gRate L β * vRate L β - vRate L β ^ 2 / 3 ∧
          timeDeriv L Q β = -2 * lam * h - 6 * lam * d + rB β ∧
          rB β = rv β - gRate L β * vRate L β - vRate L β ^ 2 / 3) ∧
      (∀ βs βt : ℝ≥0, βs ≤ βt → (βt : ℝ≥0∞) < criticalIntensity L →
        entryS0 L ≤ flowTime L βs → flowTime L βt ≤ T →
        IntervalIntegrable (fun b : ℝ => |rB b.toNNReal| * (flowG L b * chiReal L b))
          volume (βs : ℝ) (βt : ℝ) ∧
        (∫ b in (βs : ℝ)..(βt : ℝ), |rB b.toNNReal| * (flowG L b * chiReal L b)) ≤
          C * (flowLambda L βs ^ c + flowLambda L βs)))
    (h_stopped_spatial_forcing_clock_discrepancy_expansion : ∀ (Cb CopAbs : ℝ) (δ c₀ Ce : ℝ) (K K' : ℕ → ℝ) (hδ : δ ≤ 1e-8) (hc₀ : 0 < c₀) (hc₀₁ : c₀ ≤ 1)
    (Cboundary : ℝ) (q : ℕ) (hq : IsClockCutOrder q) (rowLoss rowDecay rowWindow rowPower rowWidth : ℝ),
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
      ∃ rs : ℝ≥0 → ℝ,
      ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
        entryS0 L ≤ flowTime L β → flowTime L β ≤ T →
        let s₂ : ℝ → ℝ := fun b => (spatialSecondMoment L b.toNNReal).toReal
        let F_S := derivWithin (derivWithin s₂ (Set.Ici 0)) (Set.Ici 0) β /
          (flowG L β ^ 2 * chiReal L β ^ 2 * s₂ β) - 6 - 4 * uRate L β
        spatialSecondMoment L β < ⊤ ∧ 0 < s₂ β ∧ 0 < flowG L β ∧ 0 < chiReal L β ∧
        (∀ᶠ b in 𝓝[Set.Ici 0] (β : ℝ), DifferentiableWithinAt ℝ s₂ (Set.Ici 0) b) ∧
        DifferentiableWithinAt ℝ (derivWithin s₂ (Set.Ici 0)) (Set.Ici 0) β ∧
        DifferentiableWithinAt ℝ (fun b => Real.log (flowS L b)) (Set.Ici 0) β ∧
        let lam := flowLambda L β
        let h := clockDiscrepancyH L β
        let x := spatialClockDiscrepancy L β
        0 < lam ∧ DifferentiableWithinAt ℝ (fun b => Real.log (flowG L b)) (Set.Ici 0) β ∧
        F_S - (13 / 6) * gRate L β = lam * (h / 3 - 2 * x) + rs β ∧
        |rs β| ≤ C * lam ^ (1 + c))
    (h_continuation_supplies_spatial_transport_windows : ∀
    (δ Bbar : ℝ) (hδ : 0 < δ) (hδ₁ : δ ≤ 1e-8) (hBbar : 1 < Bbar)
    (q : ℕ) (hq : IsClockCutOrder q) (spatialRanks decoratedHalfRanks : Finset ℕ)
    (hranks : ∀ r ∈ spatialRanks, 2 ≤ r) (hdecorated : ∀ k ∈ decoratedHalfRanks, 2700 ≤ 2 * k),
    let M := 4 * Bbar
    let rankFloor := max (clockMaxRank q)
      (max (spatialRanks.sup id) (decoratedHalfRanks.sup fun k => 2 * k))
    let cPath : ℝ := min ((1 / (1000 * (1794 + 1))) / 32) (2e-5 / 4)
    let γstar : ℝ := min 2e-6 (min (cPath / 2) (1 / 1000))
    ∃ c₀ Ce Cboundary Cb CopAbs : ℝ, 0 < c₀ ∧ c₀ ≤ 1 ∧ 0 < Ce ∧ 0 < Cboundary ∧
    ∃ K K' : ℕ → ℝ,
    ∀ (ε ς τ W P wide : ℝ),
      0 < ε → 0 < ς → 0 < τ → 0 < W → 0 < P → 0 < wide →
    ∃ rankMax : ℕ, rankFloor ≤ rankMax ∧ 2700 ≤ rankMax ∧ Even rankMax ∧
    ∃ γ ∈ Set.Ioc (0 : ℝ) γstar, ∃ ce > (0 : ℝ),
    ∃ Cfixed > (0 : ℝ),
    ∃ c cScalar : ℝ, 0 < c ∧ 0 < cScalar ∧
    ∀ (momentOrder h r N profileOrder : ℕ), 1 ≤ profileOrder →
    ∀ Klook : ℝ, 0 ≤ Klook →
    ∃ radius₁Min a₁Min radius₂Min a₂Min : ℝ,
      0 < radius₁Min ∧ 0 < a₁Min ∧ 0 < radius₂Min ∧ 0 < a₂Min ∧
    ∀ (radius₁ a₁ radius₂ a₂ : ℝ),
      radius₁Min ≤ radius₁ → a₁Min ≤ a₁ → radius₂Min ≤ radius₂ → a₂Min ≤ a₂ →
    ∃ Cσ Cop Cprofile Cmark : ℝ, ∃ Cform : ℕ → ℝ,
    ∃ CI Cweak cut Ccut Cpair Ctail Cpiv Csrc Crow Csplit Cenv Chs : ℝ,
    ∃ Cvol Csp Ccyc Cscalar : ℝ, 0 < Cvol ∧ 0 < Csp ∧ 0 < Ccyc ∧ 0 < Cscalar ∧
    ∃ L₀ : ℕ, 1 ≤ L₀ ∧ ∀ L ≥ L₀, ∀ T ≥ entryS0 L,
      EntryHistoryFull δ M c₀ Ce Cboundary Cb CopAbs (1 / 2) ε ς τ W P wide
        rankMax h γ ce r N 1 K K' Klook profileOrder Cσ Cop Cprofile Cmark Cform
        CI Cweak radius₁ a₁ radius₂ a₂ cut Ccut Cpair Ctail Cpiv Csrc Crow Csplit Cenv Chs Cfixed L T ∧
      ClockStoppedBounds L δ M (entryS0 L) T ∧
      ∃ rB : ℝ≥0 → ℝ,
      (∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
        flowTime L β ∈ Set.Icc (entryS0 L) T →
        let lam := flowLambda L β
        0 < lam ∧ flowB L β ≤ M / 2 ∧
          (∀ k : ℕ, 1 ≤ k → k ≤ momentOrder →
            volumeMoment L β k < ⊤ ∧
            (volumeMoment L β k).toReal / (chiReal L β * zetaReal L β ^ (k - 1)) ≤ Cvol) ∧
          (∀ k : ℕ, 1 ≤ k → k ≤ momentOrder →
            Summable (fun z => ‖latticeEuclid z‖ ^ (2 * k) * normalizedTwoPoint L β z) ∧
            Summable (fun z => ‖latticeEuclid z‖ ^ (2 * k) * sigmaLaw L β z) ∧
            twoPointMoment L β (2 * k) + sigmaMoment L β (2 * k) ≤ Csp * corrLength L β ^ (2 * k)) ∧
        (∀ k : ℕ, 1 ≤ k → k ≤ momentOrder →
          volumeBiased L β (finLift fun A => ENNReal.ofReal ((shapeSpread L β A) ^ k)) ≤
            ENNReal.ofReal Csp ∧
          ContDiff ℝ ((2 * k : ℕ) : WithTop ℕ∞) (markProfileF L β) ∧
          ∀ j : ℕ, j ≤ 2 * k → ∀ w : ℝ,
            |iteratedDeriv j (markProfileF L β) w| ≤ Csp / flowG L β) ∧
        (∀ (p : ℕ) [NeZero p], p ∈ spatialRanks → ∀ i : Fin p, i ≠ 0 →
          |spatialCycleCoeff L β p i - spatialCycleConst p i.val| ≤ Ccyc * lam ^ c) ∧
        (∀ (k : ℕ) (hk : k ∈ decoratedHalfRanks),
          let g := ContactGraph.cycle k
          let root : Fin g.n := ⟨0, by
            exact Nat.mul_pos two_pos (by have := hdecorated k hk; omega)⟩
          ∀ marks : Fin g.n → ℕ, (∀ i, marks i ≤ 2) →
              2 ≤ ∑ i, marks i → (∑ i, marks i) ≤ 4 →
          let one : LabelledTest g marks := fun _ _ _ _ => 1
          let small : LabelledTest g marks :=
            fun _ A _ _ => if cutoffWeight L β g γ A = 0 then 1 else 0
          exposureG L β g root marks small ≤ Ccyc * lam ^ c ∧
          exposureIe L β g root marks small ≤ Ccyc * lam ^ c ∧
          identificationError L β g root marks γ ≤ Ccyc * lam ^ c ∧
          boundaryError L β g root marks γ ≤ Ccyc * lam ^ c ∧
          deletionError L β g root marks γ ≤ Ccyc * lam ^ c ∧
          exposureIe L β g root marks one - Ccyc * lam ^ c ≤ exposureG L β g root marks one) ∧
        let m₂ : ℝ → ℝ := fun b => (volumeSecondMoment L b.toNNReal).toReal
        let F_V := derivWithin (derivWithin m₂ (Set.Ici 0)) (Set.Ici 0) β /
          (flowG L β ^ 2 * chiReal L β ^ 2 * m₂ β) -
          12 - 6 * vRate L β - (2 / 3) * vRate L β ^ 2
        let h := clockDiscrepancyH L β
        let d := clockDiscrepancyD L β
        let Q : ℝ → ℝ := fun b => 2 * Real.log (flowB L b) + vRate L b
        volumeSecondMoment L β < ⊤ ∧ 0 < m₂ β ∧ 0 < flowG L β ∧ 0 < chiReal L β ∧
        (∀ᶠ b in 𝓝[Set.Ici 0] (β : ℝ), DifferentiableWithinAt ℝ m₂ (Set.Ici 0) b) ∧
        DifferentiableWithinAt ℝ (derivWithin m₂ (Set.Ici 0)) (Set.Ici 0) β ∧
        |gRate L β + 3 * lam + 2 * lam * h| +
          |F_V - 5 * gRate L β + 2 * lam * h + 6 * lam * d| ≤ Cscalar * lam ^ (1 + cScalar) ∧
        0 < flowB L β ∧ DifferentiableWithinAt ℝ Q (Set.Ici 0) β ∧
        0 < derivWithin (flowTime L) (Set.Ici 0) β ∧
        timeDeriv L Q β = -2 * lam * h - 6 * lam * d + rB β) ∧
      ∀ βs βt : ℝ≥0, βs ≤ βt → (βt : ℝ≥0∞) < criticalIntensity L →
        entryS0 L ≤ flowTime L βs → flowTime L βt ≤ T →
        let rho : ℝ → ℝ := fun b => |rB b.toNNReal| * (flowG L b * chiReal L b)
        IntervalIntegrable rho volume (βs : ℝ) (βt : ℝ) ∧
        (∫ b in (βs : ℝ)..(βt : ℝ), rho b) ≤
          Cscalar * (flowLambda L βs ^ cScalar + flowLambda L βs))
    (Cb CopAbs : ℝ) (δ c₀ : ℝ) (K K' : ℕ → ℝ) (hδ : δ ≤ 1e-8) (hc₀ : 0 < c₀) (hc₀₁ : c₀ ≤ 1)
    (R : ℕ) (hR : 2700 ≤ R) (hReven : Even R) (Cboundary Ce : ℝ) (q : ℕ) (hq : IsClockCutOrder q)
    (rowLoss rowDecay rowWindow rowPower rowWidth : ℝ) :
    ∀ M_B : ℝ,
    ∃ τe₀ > (0 : ℝ), ∀ τe : ℝ, 0 < τe → τe ≤ τe₀ →
    ∀ (γ ce Cfr : ℝ), 0 < γ → 0 < ce → 0 < Cfr →
    ∀ (earlyCut earlyErr Cfixed : ℝ),
    ∀ (Klook : ℝ) (profileOrder rowContactOrder rowMomentOrder rowTailOrder : ℕ)
      (Re ae rowRadius rowThreshold rowCut CI Cweak Cop Cprofile Cmark : ℝ) (Cform : ℕ → ℝ)
      (rowCutConst rowPairConst rowTailConst rowPivotalConst rowSourceConst rowTraceConst
        rowSplitConst rowEnvelopeConst : ℝ),
    1 ≤ profileOrder →
      ∃ L₀ : ℕ, 1 ≤ L₀ ∧ ∀ L ≥ L₀, ∀ T : ℝ,
      EntryStanding L δ (max 2 M_B) c₀ K K' T
          Cb CopAbs Klook profileOrder Cop Cprofile Cmark Cform CI Cweak τe Re ae
          rowLoss rowDecay rowWindow rowPower rowWidth rowContactOrder rowMomentOrder rowTailOrder
          rowRadius rowThreshold rowCut rowCutConst rowPairConst rowTailConst rowPivotalConst
          rowSourceConst rowTraceConst rowSplitConst rowEnvelopeConst →
      ClockStoppedBounds L δ M_B (entryS0 L) T →
      EntryStrictVariance Ce L →
      EntryPositiveLosses L →
      EntryFixedRank Cboundary R (1 / 2) γ ce 1 Cfr L →
      EntryFixedRank Cboundary (clockMaxRank q) (1 / 2) earlyCut earlyErr 1 Cfixed L →
      let ell (b : ℝ) := F18.weightedTimeIntegral L (entryS0 L) (flowTime L b) (fun _ => 1)
      let calG (b : ℝ) := Real.log (flowG L b) + 3 * ell b
      let calV (b : ℝ) := Real.log (flowV L b) + vRate L b + 6 * ell b
      let calS (b : ℝ) := Real.log (flowS L b) + uRate L b + ell b / 2
      ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
        entryS0 L ≤ flowTime L β → flowTime L β ≤ T →
        let m₂ : ℝ → ℝ := fun b => (volumeSecondMoment L b.toNNReal).toReal
        let F_V := derivWithin (derivWithin m₂ (Set.Ici 0)) (Set.Ici 0) β /
          (flowG L β ^ 2 * chiReal L β ^ 2 * m₂ β) -
          12 - 6 * vRate L β - (2 / 3) * vRate L β ^ 2
        let s₂ : ℝ → ℝ := fun b => (spatialSecondMoment L b.toNNReal).toReal
        let F_S := derivWithin (derivWithin s₂ (Set.Ici 0)) (Set.Ici 0) β /
          (flowG L β ^ 2 * chiReal L β ^ 2 * s₂ β) - 6 - 4 * uRate L β
        let g := gRate L β
        let v := vRate L β
        let u := uRate L β
        let lam := flowLambda L β
        let h := clockDiscrepancyH L β
        let d := clockDiscrepancyD L β
        let x := spatialClockDiscrepancy L β
        let rg := g + 3 * lam + 2 * lam * h
        let rv := F_V - 5 * g + 2 * lam * h + 6 * lam * d
        let rs := F_S - (13 / 6) * g - lam * (h / 3 - 2 * x)
        spatialSecondMoment L β < ⊤ ∧ 0 < s₂ β ∧ 0 < flowG L β ∧ 0 < chiReal L β ∧
        (∀ᶠ b in 𝓝[Set.Ici 0] (β : ℝ), DifferentiableWithinAt ℝ s₂ (Set.Ici 0) b) ∧
        DifferentiableWithinAt ℝ (derivWithin s₂ (Set.Ici 0)) (Set.Ici 0) β ∧
        DifferentiableWithinAt ℝ (fun b => Real.log (flowS L b)) (Set.Ici 0) β ∧
        volumeSecondMoment L β < ⊤ ∧ 0 < m₂ β ∧ 0 < flowV L β ∧ 0 < flowS L β ∧ 0 < lam ∧
        (∀ᶠ b in 𝓝[Set.Ici 0] (β : ℝ), DifferentiableWithinAt ℝ m₂ (Set.Ici 0) b) ∧
        DifferentiableWithinAt ℝ (derivWithin m₂ (Set.Ici 0)) (Set.Ici 0) β ∧
        DifferentiableWithinAt ℝ (fun b => Real.log (flowG L b)) (Set.Ici 0) β ∧
        DifferentiableWithinAt ℝ (fun b => Real.log (flowV L b)) (Set.Ici 0) β ∧
        DifferentiableWithinAt ℝ (vRate L) (Set.Ici 0) β ∧
        DifferentiableWithinAt ℝ (uRate L) (Set.Ici 0) β ∧
        (∀ β₀ : ℝ≥0, β₀ ≤ β → flowTime L β₀ = entryS0 L →
          IntervalIntegrable (fun b : ℝ => flowLambda L b * (flowG L b * chiReal L b))
            volume (β₀ : ℝ) (β : ℝ)) ∧
        DifferentiableWithinAt ℝ (flowTime L) (Set.Ici 0) β ∧
        0 < derivWithin (flowTime L) (Set.Ici 0) β ∧
        (∀ f ∈ [calG, calV, calS], DifferentiableWithinAt ℝ f (Set.Ici 0) β) ∧
        timeDeriv L calG β = -2 * lam * h + rg ∧
        timeDeriv L calV β = -6 * lam * (h + d) + rv + 2 * rg - g * v - v ^ 2 / 3 ∧
        timeDeriv L calS β = -2 * lam * x + rs + rg / 6 - g * u - u ^ 2 := by
  -- The stopped window is given explicitly below.
  have _ := h_continuation_supplies_spatial_transport_windows
  intro M_B
  obtain ⟨τv, hτv, Hvol⟩ := h_clock_scalar_forcings_and_corrected_B R hR hReven Cb CopAbs
    Cboundary δ c₀ Ce K K' hδ hc₀ hc₀₁ rowLoss rowDecay rowWindow rowPower rowWidth M_B
  obtain ⟨τs, hτs, Hsp⟩ := h_stopped_spatial_forcing_clock_discrepancy_expansion Cb CopAbs
    δ c₀ Ce K K' hδ hc₀ hc₀₁ Cboundary q hq rowLoss rowDecay rowWindow rowPower rowWidth M_B
  refine ⟨min τv τs, lt_min hτv hτs, ?_⟩
  intro τe hτ hτle γ ce Cfr hγ hce hCfr earlyCut earlyErr Cfixed
  obtain ⟨_, _, V⟩ := Hvol τe hτ (le_min_iff.mp hτle).1 γ ce Cfr hγ hce hCfr
  obtain ⟨_, _, S⟩ := Hsp τe hτ (le_min_iff.mp hτle).2 earlyCut earlyErr Cfixed
  intro Klook profileOrder rowContactOrder rowMomentOrder rowTailOrder Re ae rowRadius
    rowThreshold rowCut CI Cweak Cop Cprofile Cmark Cform rowCutConst rowPairConst
    rowTailConst rowPivotalConst rowSourceConst rowTraceConst rowSplitConst rowEnvelopeConst hpo
  obtain ⟨_, _, Lv, hLv, Vwin⟩ :=
    V Klook profileOrder rowContactOrder rowMomentOrder rowTailOrder Re ae rowRadius
      rowThreshold rowCut CI Cweak Cop Cprofile Cmark Cform rowCutConst rowPairConst
      rowTailConst rowPivotalConst rowSourceConst rowTraceConst rowSplitConst rowEnvelopeConst
      hpo
  obtain ⟨_, _, Ls, _, Swin⟩ :=
    S Klook rowContactOrder rowMomentOrder rowTailOrder Re ae rowRadius rowThreshold rowCut
      CI Cweak Cop Cprofile Cmark Cform rowCutConst rowPairConst rowTailConst rowPivotalConst
      rowSourceConst rowTraceConst rowSplitConst rowEnvelopeConst profileOrder hpo
  refine ⟨max Lv Ls, hLv.trans (le_max_left _ _), ?_⟩
  intro L hLL T hstand hstop hvar hloss hfr hfixed
  obtain ⟨hLvL, hLsL⟩ := max_le_iff.mp hLL
  have hL := hLv.trans hLvL
  obtain ⟨_, _, _, hvol, _⟩ := Vwin L hLvL T hstand hvar hfr hstop
  obtain ⟨_, hsp⟩ := Swin L hLsL T hstand hstop hvar hloss hfixed
  intro ell calG calV calS β hc ht hT m₂ F_V s₂ F_S g v u lam h d x rg rv rs
  have hbc : ENNReal.ofReal (β : ℝ) < criticalIntensity L := by
    rwa [ENNReal.ofReal_coe_nnreal]
  have hb := Auxiliary2322.pos_of_entry hL β.coe_nonneg ht
  obtain ⟨hvm, hm, hG, hχ, hlam, hdG, hm', hm'', _, _, _, _, hdT, hTpos, _⟩ :=
    hvol β hc ht hT
  obtain ⟨hsm, hs, _, _, hs', hs'', hdS, _⟩ := hsp β hc ht hT
  obtain ⟨⟨_, _, hdv, hv⟩, ⟨_, _, hdu, hu⟩, _⟩ :=
    h_scalar_evolution L hL β (NNReal.coe_pos.mp hb) hc
  have hdV := Auxiliary2322.diff_logV hb hbc hm'
  obtain ⟨he, he'⟩ := Auxiliary2322.primitive hL hb hbc ht
  refine ⟨hsm, hs, hG, hχ, hs', hs'', hdS, hvm, hm, flowV_pos hbc, flowS_pos hL hb hbc,
    hlam, hm', hm'', hdG, hdV, hdv, hdu, ?_, hdT, hTpos, ?_⟩
  · intro β₀ hle hstart
    exact Auxiliary2322.weight_integrable hL β₀.coe_nonneg (NNReal.coe_le_coe.mpr hle) hbc hstart
  · exact Auxiliary2322.coordinates hdG hdV hdS hdv hdu he he' F_V F_S h d x hv hu

end Z6
