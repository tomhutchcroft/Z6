module

public import Mathlib
public import Z6.Combinatorics.PivotalMonotone
public import Z6.Defs.Frontier
public import Z6.Defs.Sec3
public import Z6.External.Russo
public import Z6.Foundations.EntryParameters
public import Z6.Foundations.RootedLaw
public import Z6.Defs.Entry
import Z6.Foundations.FlowVariables
import Z6.Proofs.LargeContactLowFrequencyCap

/-!
# Interaction range and correlation length along the history

The second-moment flow gives monotonicity across the full history, carrying the entry range bound
forward.
-/

public section

open MeasureTheory UnitAddTorus Filter Set
open scoped NNReal ENNReal Topology ComplexConjugate

namespace Z6

private theorem history_coupling_log_slope {L : ℕ} (hL : 1 ≤ L) {b : ℝ} (hb : 0 < b)
    (hsub : ENNReal.ofReal b < criticalIntensity L) (hv : vRate L b ≠ 0)
    (hLambda : timeDeriv L (flowLambda L) b ≠ 0) :
    timeDeriv L (flowLambda L) b / flowLambda L b = 2 * vRate L b - 3 * uRate L b := by
  have hwithin : Ici (0 : ℝ) ∈ 𝓝 b := Ici_mem_nhds hb
  have hv' : deriv (fun x => Real.log (flowV L x)) b ≠ 0 := by
    intro hz
    apply hv
    simp only [vRate, timeDeriv, derivWithin_of_mem_nhds hwithin, hz, zero_div]
  have hLambda' : deriv (flowLambda L) b ≠ 0 := by
    intro hz
    apply hLambda
    simp only [timeDeriv, derivWithin_of_mem_nhds hwithin, hz, zero_div]
  have hlogV := (differentiableAt_of_deriv_ne_zero hv').hasDerivAt
  have hlogLambda := (differentiableAt_of_deriv_ne_zero hLambda').hasDerivAt.log
    (flowLambda_pos hL hb hsub).ne'
  have hformula : (fun x => Real.log (flowS L x)) =ᶠ[𝓝 b] (fun x =>
      (Real.log continuumC4 + 2 * Real.log (flowV L x) - Real.log (flowLambda L x)) / 3) := by
    filter_upwards [Ioi_mem_nhds hb,
      (ENNReal.continuous_ofReal.tendsto b).eventually (gt_mem_nhds hsub)] with x hx hsubx
    have hC : 0 < continuumC4 := by unfold continuumC4; positivity
    have hV : flowV L x ^ 2 ≠ 0 := pow_ne_zero _ (flowV_pos hsubx).ne'
    have hS : flowS L x ^ 3 ≠ 0 := pow_ne_zero _ (flowS_pos hL hx hsubx).ne'
    rw [flowLambda, Real.log_mul hC.ne' (div_ne_zero hV hS), Real.log_div hV hS,
      Real.log_pow, Real.log_pow]
    push_cast
    ring
  have hlogS := (((hlogV.const_mul 2).const_add (Real.log continuumC4)).sub hlogLambda).div_const 3
  have hs := (hlogS.congr_of_eventuallyEq hformula).deriv
  simp only [vRate, uRate, timeDeriv, derivWithin_of_mem_nhds hwithin]
  rw [hs]
  ring

private theorem entry_history_u_lower {L : ℕ} (hL : 1 ≤ L) {δ M c₀ T b : ℝ}
    {K K' : ℕ → ℝ} (history : EntryHistory L δ M c₀ K K' T) (hb : 0 < b)
    (hsub : ENNReal.ofReal b < criticalIntensity L)
    (hhalf : entryS0 L / 2 ≤ flowTime L b) (hT : flowTime L b ≤ T) :
    -10 * flowLambda L b ≤ uRate L b := by
  obtain ⟨_, hδ, _, hPB⟩ := history.1
  obtain ⟨_, hv, hLambda, _, _⟩ := hPB b hb.le hsub hhalf hT
  have hpos := flowLambda_pos hL hb hsub
  have hvne : vRate L b ≠ 0 := by
    intro h
    rw [h, zero_div, zero_add, abs_of_pos (by norm_num)] at hv
    linarith
  have hLambdane : timeDeriv L (flowLambda L) b ≠ 0 := by
    intro h
    rw [h, zero_div, zero_add, abs_of_pos (by norm_num)] at hLambda
    linarith
  have hidentity := congrArg (fun x : ℝ => x / flowLambda L b)
    (history_coupling_log_slope hL hb hsub hvne hLambdane)
  simp only [div_div, ← sq, sub_div, mul_div_assoc] at hidentity
  apply (le_div_iff₀ hpos).mp
  linarith only [hidentity, (abs_le.mp hv).1, (abs_le.mp hLambda).2, hδ]

private theorem history_entry_point {L : ℕ} (hL : 1 ≤ L) {b : ℝ≥0}
    (hb : (b : ℝ≥0∞) < criticalIntensity L) (hentry : entryS0 L ≤ flowTime L b) :
    ∃ b₀ : ℝ≥0, b₀ ≤ b ∧ flowTime L b₀ = entryS0 L := by
  obtain ⟨x, hx, hxb, htime⟩ := Auxiliary269.exists_entry_time hL hb hentry
  exact ⟨⟨x, by linarith⟩, hxb, htime⟩

set_option linter.unusedVariables false in
/-- **Interaction range below the correlation length.** Under SH (no constant), for times `s ≤ t` of
the history, `max_(J(z)>0) |z| ≤ ξ(s) ≤ ξ(t)`. -/
theorem range_le_corrLength_history_of_inputs
    (h_spatial_moment_flow : ∀ (L : ℕ) (hL : 1 ≤ L) (β : ℝ≥0) (hβ0 : 0 < β)
      (hβ : (β : ℝ≥0∞) < criticalIntensity L) (p : ℕ),
      Summable (fun z => ‖latticeEuclid z‖ ^ p * normalizedTwoPoint L β z) ∧
      Summable (fun z => ‖latticeEuclid z‖ ^ p * sigmaLaw L β z) ∧
      DifferentiableAt ℝ (fun b : ℝ => twoPointMoment L b.toNNReal p) β ∧
      timeDeriv L (fun b : ℝ => twoPointMoment L b.toNNReal p) β + twoPointMoment L β p =
        sigmaMoment L β p ∧
      twoPointMoment L β 2 = xiSqReal L β ∧
      sigmaMoment L β 2 = (2 + uRate L β) * xiSqReal L β ∧
      (spatialSecondMoment L β).toReal = chiReal L β * twoPointMoment L β 2)
    (h_stopped_scale_window : ∀ (W a : ℝ) (hW : 0 ≤ W) (ha : 0 < a)
      (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (hc₀ : 0 < c₀) (hc₀1 : c₀ ≤ 1),
      ∃ c > (0 : ℝ), ∃ Ct > (0 : ℝ), ∃ Cw > (0 : ℝ), ∃ Ca > (0 : ℝ), ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → ∀ T : ℝ,
        EntryHistory L δ M c₀ K K' T →
        (∀ β₀ : ℝ≥0, (β₀ : ℝ≥0∞) < criticalIntensity L →
          flowTime L β₀ = entryS0 L →
          ∀ βt : ℝ≥0, (βt : ℝ≥0∞) < criticalIntensity L →
            entryS0 L ≤ flowTime L βt → flowTime L βt ≤ T →
            (let Δ := flowTime L βt - entryS0 L
            let lambda₀ := flowLambda L β₀
            let lambdaT := flowLambda L βt
            lambda₀⁻¹ + (21 / 2 - δ) * Δ ≤ lambdaT⁻¹ ∧ lambdaT⁻¹ ≤ lambda₀⁻¹ + (21 / 2 + δ) * Δ) ∧
            (let θ₀ := (3 + δ) / (21 / 2 - δ)
            θ₀ < 0.287 ∧
            flowG L β₀ * (flowLambda L βt / flowLambda L β₀) ^ θ₀ ≤ flowG L βt ∧
            c * flowLambda L βt ^ (0.287 : ℝ) ≤ flowG L βt)) ∧
        (∀ βt : ℝ≥0, (βt : ℝ≥0∞) < criticalIntensity L →
          entryS0 L ≤ flowTime L βt → flowTime L βt ≤ T →
          |uRate L βt / flowLambda L βt + 1 / 2| ≤ δ ∧
          |gRate L βt| + |vRate L βt| + |uRate L βt| ≤ 10 * flowLambda L βt ∧
          (∀ βs : ℝ≥0, βs ≤ βt → entryS0 L ≤ flowTime L βs →
            flowG L βt ≤ flowG L βs ∧ flowV L βt ≤ flowV L βs ∧
            flowS L βt ≤ flowS L βs ∧ flowLambda L βt ≤ flowLambda L βs) ∧
          (∀ βs : ℝ≥0, βs ≤ βt →
            flowTime L βt - flowTime L βs ≤ W * Real.log (1 / flowLambda L βt) →
            let d := flowLambda L βt
            let ε := Cw * d * Real.log (1 / d)
            let h := flowTime L βt - flowTime L βs
            flowLambda L βs ≤ 2 * d ∧
            |flowG L βs / flowG L βt - 1| ≤ ε ∧
            |xiSqReal L βs / (xiSqReal L βt * Real.exp (-h)) - 1| ≤ ε ∧
            |zetaReal L βs / (zetaReal L βt * Real.exp (-2 * h)) - 1| ≤ ε) ∧
          (∃ βs : ℝ≥0, βs ≤ βt ∧ entryS0 L / 2 ≤ flowTime L βs ∧
            flowTime L βs = flowTime L βt - W * Real.log (1 / flowLambda L βt))) ∧
        ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
          entryS0 L / 2 ≤ flowTime L β → flowTime L β ≤ T →
          1 / 2 ≤ (β : ℝ) ∧ (β : ℝ) ≤ 2 ∧ flowTime L β ≤ Ct / flowLambda L β ∧
          c * flowLambda L β ^ (0.287 : ℝ) ≤ flowG L β ∧
          (β : ℝ) ^ 2 * flowG L β ^ 2 ≤ flowV L β ∧
          (let Site := Fin 6 → ℤ
          let G := flowG L β
          let χ := chiReal L β
          let p₂ := (lossP L β).toReal / (G ^ 2 * χ ^ 3)
          let E := rootBracket L β (fun ω A =>
            ∑' C : {C : Set Site // C ∈ clusters ω ∧ C ≠ A},
              (A.encard : ℝ≥0∞) * ((C : Set Site).encard : ℝ≥0∞) * mergeRate L A C *
                (mergeRate L A C / ENNReal.ofReal (G * χ))) / ENNReal.ofReal (G * χ ^ 2)
          lossP L β < ⊤ ∧ E < ⊤ ∧ p₂ = E.toReal ∧
          p₂ ≤ 6 * flowLambda L β ∧ lossQ L β / (G ^ 2 * χ ^ 3) ≤ 3 * flowLambda L β) ∧
          (let aβ := entryJ L / (Real.exp ((β : ℝ) * entryJ L) - 1)
          let nχ := flowG L β * chiReal L β / aβ
          nχ⁻¹ + ((rangeCount L : ℝ) * flowG L β * chiReal L β)⁻¹ ≤ Ca * flowLambda L β ^ a))
    (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (hc₀ : 0 < c₀) (hc₀1 : c₀ ≤ 1) :
    ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → ∀ T : ℝ,
      EntryHistory L δ M c₀ K K' T →
      ∀ βs βt : ℝ≥0, βs ≤ βt → (βt : ℝ≥0∞) < criticalIntensity L →
        entryS0 L / 2 ≤ flowTime L βs → flowTime L βt ≤ T →
        (∀ z, 0 < interaction L z → ‖latticeEuclid z‖ ≤ corrLength L βs) ∧
          corrLength L βs ≤ corrLength L βt := by
  obtain ⟨c, hc, _, _, _, _, _, _, Lwindow, hwindow⟩ :=
    h_stopped_scale_window 0 1 le_rfl zero_lt_one δ M c₀ K K' hc₀ hc₀1
  obtain ⟨Lsmall, hsmall⟩ := Auxiliary269.exists_entryJ_small hc₀ (by norm_num : (0 : ℝ) < 1 / 10)
  refine ⟨max 1 (max Lwindow Lsmall), ?_⟩
  intro L hL T history βs βt hst hβt hhalf_s hT_t
  obtain ⟨hL₁, hLwindow, hLsmall⟩ := (by simpa only [max_le_iff] using hL :
    1 ≤ L ∧ Lwindow ≤ L ∧ Lsmall ≤ L)
  have hs₀ : entryS0 L / 2 ≤ entryS0 L := by
    linarith only [show 0 ≤ entryS0 L from sq_nonneg _]
  have hwindowL := hwindow L hLwindow T history
  have hentry_small (b : ℝ≥0) (hb : (b : ℝ≥0∞) < criticalIntensity L)
      (hhalf : entryS0 L / 2 ≤ flowTime L b) (hentry : flowTime L b ≤ entryS0 L) :
      flowLambda L b ≤ 1 / 10 :=
    (history.2 b hb hhalf hentry).2.2.1.trans (hsmall L hLsmall hL₁)
  have hu (b : ℝ≥0) (hb : (b : ℝ≥0∞) < criticalIntensity L) (hb₀ : 0 < (b : ℝ))
      (hhalf : entryS0 L / 2 ≤ flowTime L b) (hT : flowTime L b ≤ T) : 0 ≤ 1 + uRate L b := by
    have hsub : ENNReal.ofReal (b : ℝ) < criticalIntensity L := by
      rwa [ENNReal.ofReal_coe_nnreal]
    rcases le_total (flowTime L b) (entryS0 L) with hentry | hpost
    · have hLambda := hentry_small b hb hhalf hentry
      have hu := entry_history_u_lower hL₁ history hb₀ hsub hhalf hT
      linarith only [hLambda, hu]
    · obtain ⟨b₀, hb₀le, ht₀⟩ := history_entry_point hL₁ hb hpost
      have hb₀sub := (ENNReal.coe_le_coe.mpr hb₀le).trans_lt hb
      have hLambda₀ := hentry_small b₀ hb₀sub (hs₀.trans ht₀.ge) ht₀.le
      obtain ⟨_, hsum, hmono, _, _⟩ := hwindowL.2.1 b hb hpost hT
      have hLambda := ((hmono b₀ hb₀le ht₀.ge).2.2.2).trans hLambda₀
      linarith only [hLambda, hsum, neg_le_abs (uRate L b),
        abs_nonneg (gRate L b), abs_nonneg (vRate L b)]
  let moment (x : ℝ) := twoPointMoment L x.toNNReal 2
  have hβt_sub : ENNReal.ofReal (βt : ℝ) < criticalIntensity L := by
    rwa [ENNReal.ofReal_coe_nnreal]
  have hcompare (a b : ℝ≥0) (hab : a ≤ b) (hb : (b : ℝ≥0∞) < criticalIntensity L)
      (hhalf : entryS0 L / 2 ≤ flowTime L a) (hT : flowTime L b ≤ T) :
      corrLength L a ≤ corrLength L b := by
    have hbsub : ENNReal.ofReal (b : ℝ) < criticalIntensity L := by
      rwa [ENNReal.ofReal_coe_nnreal]
    let I := Icc (a : ℝ) (b : ℝ)
    have hmoment (x : ℝ) (hx : x ∈ I) :
        DifferentiableAt ℝ moment x ∧ 0 ≤ deriv moment x ∧ moment x = xiSqReal L x := by
      have hx₀ := a.coe_nonneg.trans hx.1
      have hxsub := (ENNReal.ofReal_le_ofReal hx.2).trans_lt hbsub
      let β : ℝ≥0 := ⟨x, hx₀⟩
      have hβ : (β : ℝ≥0∞) < criticalIntensity L := by
        rwa [← ENNReal.ofReal_coe_nnreal]
      have hxhalf := hhalf.trans (Auxiliary269.flowTime_mono_real a.coe_nonneg hx.1 hxsub)
      have hxT := (Auxiliary269.flowTime_mono_real hx₀ hx.2 hbsub).trans hT
      obtain ⟨hβlo, _, _, hG, _⟩ := hwindowL.2.2 β hβ hxhalf hxT
      have hxpos : 0 < x := by
        change 1 / 2 ≤ x at hβlo
        linarith
      have hGpos : 0 < flowG L x := (mul_pos hc (Real.rpow_pos_of_pos
        (flowLambda_pos hL₁ hxpos hxsub) _)).trans_le hG
      have hclock : 0 < flowG L x * chiReal L x := mul_pos hGpos (chiReal_pos hxsub)
      obtain ⟨_, _, hd, hflow, hxi, hσ, _⟩ := h_spatial_moment_flow L hL₁ β hxpos hβ 2
      have htime : 0 ≤ timeDeriv L moment x := by
        have hEq : timeDeriv L moment x = (1 + uRate L β) * xiSqReal L β := by
          change timeDeriv L moment (β : ℝ) = _
          change timeDeriv L moment (β : ℝ) + twoPointMoment L β 2 = _ at hflow
          rw [hxi, hσ] at hflow
          linarith only [hflow]
        rw [hEq]
        exact mul_nonneg (hu β hβ hxpos hxhalf hxT) (xiSqReal_nonneg L β)
      rw [timeDeriv_eq _ hx₀ hxsub, derivWithin_of_mem_nhds (Ici_mem_nhds hxpos)] at htime
      refine ⟨hd, ?_, ?_⟩
      · simpa only [zero_mul] using (le_div_iff₀ hclock).mp htime
      · change twoPointMoment L (β : ℝ).toNNReal 2 = xiSqReal L (β : ℝ)
        simpa only [Real.toNNReal_coe] using hxi
    have hmono : MonotoneOn moment I :=
      monotoneOn_of_deriv_nonneg (convex_Icc _ _)
        (fun x hx => (hmoment x hx).1.continuousAt.continuousWithinAt)
        (fun x hx => (hmoment x (interior_subset hx)).1.differentiableWithinAt)
        (fun x hx => (hmoment x (interior_subset hx)).2.1)
    have haI : (a : ℝ) ∈ I := ⟨le_rfl, hab⟩
    have hbI : (b : ℝ) ∈ I := ⟨hab, le_rfl⟩
    have hmoment_le := hmono haI hbI hab
    rw [(hmoment _ haI).2.2, (hmoment _ hbI).2.2, ← corrLength_sq, ← corrLength_sq]
      at hmoment_le
    exact le_of_pow_le_pow_left₀ (by decide : 2 ≠ 0) (corrLength_nonneg L b) hmoment_le
  have hβs := (ENNReal.coe_le_coe.mpr hst).trans_lt hβt
  have hT_s := (Auxiliary269.flowTime_mono_real βs.coe_nonneg hst hβt_sub).trans hT_t
  refine ⟨?_, hcompare βs βt hst hβt hhalf_s hT_t⟩
  rcases le_total (flowTime L βs) (entryS0 L) with hentry | hpost
  · exact (history.2 βs hβs hhalf_s hentry).2.2.2.2.2.1
  · obtain ⟨β₀, hβ₀le, ht₀⟩ := history_entry_point hL₁ hβs hpost
    have hβ₀ := (ENNReal.coe_le_coe.mpr hβ₀le).trans_lt hβs
    have hhalf₀ : entryS0 L / 2 ≤ flowTime L β₀ := hs₀.trans ht₀.ge
    have hrange := (history.2 β₀ hβ₀ hhalf₀ ht₀.le).2.2.2.2.2.1
    exact fun z hz => (hrange z hz).trans (hcompare β₀ βs hβ₀le hβs hhalf₀ hT_s)

end Z6

end
