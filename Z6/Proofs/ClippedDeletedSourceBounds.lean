module

public import Mathlib
public import Z6.Combinatorics.PivotalMonotone
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.Defs.Frontier
public import Z6.Defs.Sec3
public import Z6.Defs.Sec5
public import Z6.External.Russo
public import Z6.Foundations.EntryParameters
public import Z6.Foundations.RootedLaw
public import Z6.Defs.EntryStanding
import Z6.Proofs.SmoothedPivotalGoodPartBound
import Z6.Proofs.SmoothedPivotalGoodPartBoundAux3
import Z6.Proofs.SpatialClockDiscrepancyImproperIntegralConvergesAux2
import Z6.Proofs.EntryCalibratedScalarSlopesAux2
import Z6.Proofs.ClippedDeletedSourceBoundsAux

/-!
# Positive source on the deleted-set history

The window supplies the initial intensity and scale estimates. The pivotal identity and cut split
off a small mass. The Fourier and convolution inputs give a higher norm for the same part,
allowing interpolation.
-/

public section

open MeasureTheory UnitAddTorus Filter
open scoped NNReal ENNReal Topology ComplexConjugate

namespace Z6
namespace Auxiliary430

open Set

open scoped ContDiff in
private lemma inverse {L : ℕ} (hL : 1 ≤ L) {β₀ β : ℝ≥0} (hab : β₀ ≤ β)
    (hb : (β : ℝ≥0∞) < criticalIntensity L) :
    ∃ B : ℝ → ℝ≥0, B (chiReal L β) = β ∧
      ContinuousOn B (Icc (chiReal L β₀) (chiReal L β)) ∧
      ∀ y ∈ Icc (chiReal L β₀) (chiReal L β),
        B y ≤ β ∧ chiReal L (B y) = y ∧ flowTime L β₀ ≤ flowTime L (B y) := by
  have hb' : ENNReal.ofReal (β:ℝ) < criticalIntensity L := by rwa [ENNReal.ofReal_coe_nnreal]
  let I := Icc (β₀ : ℝ) (β : ℝ)
  have h0 : ∀ x ∈ I, 0 ≤ x := fun _ hx => β₀.2.trans hx.1
  have hc : ∀ x ∈ I, ENNReal.ofReal x < criticalIntensity L := fun _ hx =>
    (ENNReal.ofReal_le_ofReal hx.2).trans_lt hb'
  have hcont : ContinuousOn (chiReal L) I := fun x hx =>
    (Auxiliary774.chi_hasDerivWithin hL (h0 x hx) (hc x hx)).continuousWithinAt.mono (fun z => h0 z)
  let F := I.domRestrict (chiReal L)
  have hi : Function.Injective F := by
    intro a b he
    have ht : flowTime L a = flowTime L b := congrArg Real.log he
    exact Subtype.ext (le_antisymm (Auxiliary774.le_of_flowTime_le hL (hc a a.2) (h0 b b.2) ht.le)
      (Auxiliary774.le_of_flowTime_le hL (hc b b.2) (h0 a a.2) ht.ge))
  let b : I := ⟨β, hab, le_rfl⟩
  let : Nonempty I := ⟨b⟩
  let g := Function.invFun F
  have hfg : ∀ y ∈ Icc (chiReal L β₀) (chiReal L β), F (g y) = y := by
    intro y hy
    obtain ⟨x, hx, he⟩ := intermediate_value_Icc (show (β₀:ℝ) ≤ β from hab) hcont hy
    exact Function.invFun_eq ⟨⟨x, hx⟩, he⟩
  have hfc : Continuous F := continuousOn_iff_continuous_domRestrict.mp hcont
  have hgc : ContinuousOn g (Icc (chiReal L β₀) (chiReal L β)) :=
    (hfc.isClosedEmbedding hi).isInducing.continuousOn_iff.mpr
      (continuousOn_id.congr hfg)
  refine ⟨fun y => (g y : ℝ).toNNReal, ?_, ?_, ?_⟩
  · change (g (F b) : ℝ).toNNReal = β
    rw [show g (F b) = b from Function.leftInverse_invFun hi b]
    exact Real.toNNReal_coe
  · exact (continuous_real_toNNReal.comp continuous_subtype_val).comp_continuousOn hgc
  · intro y hy
    have he := Real.coe_toNNReal _ (h0 _ (g y).2)
    refine ⟨NNReal.coe_le_coe.mp ?_, ?_, ?_⟩
    · rw [he]; exact (g y).2.2
    · rw [he]; exact hfg y hy
    · rw [he]; exact Auxiliary774.flowTime_le_of_le hL β₀.2 (g y).2.1 (hc _ (g y).2)

private lemma window {L : ℕ} {β : ℝ≥0} (hL : 1 ≤ L) (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    {W : ℝ} (hd : 0 < flowLambda L β)
    (h : ∃ βs : ℝ≥0, βs ≤ β ∧ entryS0 L / 2 ≤ flowTime L βs ∧
        flowTime L βs = flowTime L β - W * Real.log (1 / flowLambda L β)) :
    let I := Icc (flowLambda L β ^ W * chiReal L β) (chiReal L β)
    ∃ B : ℝ → ℝ≥0, B (chiReal L β) = β ∧ ContinuousOn B I ∧
        ∀ y ∈ I, B y ≤ β ∧ chiReal L (B y) = y ∧ entryS0 L / 2 ≤ flowTime L (B y) := by
  obtain ⟨b, hle, hs, he⟩ := h
  have hβ' : ENNReal.ofReal (β:ℝ) < criticalIntensity L := by rwa [ENNReal.ofReal_coe_nnreal]
  have hb := (ENNReal.ofReal_le_ofReal (show (b:ℝ) ≤ β from hle)).trans_lt hβ'
  have hχ : flowLambda L β ^ W * chiReal L β = chiReal L b := by
    apply Real.log_injOn_pos (mul_pos (Real.rpow_pos_of_pos hd _) (chiReal_pos hβ')) (chiReal_pos hb)
    rw [Real.log_mul (Real.rpow_pos_of_pos hd W).ne' (chiReal_pos hβ').ne', Real.log_rpow hd,
      ← show flowTime L b = Real.log (chiReal L b) from rfl, he, one_div, Real.log_inv, flowTime]
    ring
  rw [hχ]
  obtain ⟨B, hB, hc, hp⟩ := inverse hL hle hβ
  exact ⟨B, hB, hc, fun y hy => ⟨(hp y hy).1, (hp y hy).2.1, hs.trans (hp y hy).2.2⟩⟩

private lemma quadratic {M cut H τ χ q C : ℝ} (hχ : 0 < χ) (hτ : 0 ≤ τ) (hq : 0 ≤ q)
    (hC : (M * cut) ^ 2 ≤ C) :
    2 * M * (cut * H) * Real.sqrt (τ / χ * q) ≤ τ / (χ * H ^ 2) + C * H ^ 4 * q := by
  have hc := (sq_nonneg _).trans hC
  by_cases hh : H = 0
  · simp [hh]
  have h0 : 0 ≤ τ / (χ * H ^ 2) := by positivity
  have h1 : 0 ≤ (M * cut) ^ 2 * H ^ 4 * q := by positivity
  refine le_trans ?_ (add_le_add le_rfl (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hC (by positivity)) hq))
  apply le_of_sq_le_sq _ (add_nonneg h0 h1)
  rw [mul_pow, Real.sq_sqrt (by positivity)]
  have he : (2 * M * (cut * H)) ^ 2 * (τ / χ * q) =
      4 * (τ / (χ * H ^ 2)) * ((M * cut) ^ 2 * H ^ 4 * q) := by field_simp; ring
  rw [he]
  nlinarith only [sq_nonneg (τ / (χ * H ^ 2) - (M * cut) ^ 2 * H ^ 4 * q)]

private lemma clip {τ σ H y r : ℝ} (hy : 0 < y) (ht : 0 ≤ τ) (hs : 0 ≤ σ) (hr : 0 ≤ r)
    (h : σ ≤ τ / (y * H ^ 2) + r) :
    let a := if τ = 0 then 0 else min ((H ^ 2)⁻¹) (y * σ / τ)
    let b := σ - a * τ / y
    0 ≤ b ∧ b ≤ σ ∧ b ≤ r := by
  by_cases ht0 : τ = 0
  · simpa [ht0, hs] using (show σ ≤ r by simpa [ht0] using h)
  have ht' : 0 < τ := lt_of_le_of_ne ht (Ne.symm ht0)
  simp only [ite_eq_right ht0]
  rcases le_total ((H ^ 2)⁻¹) (y * σ / τ) with hl | hl
  · rw [min_eq_left hl]
    have he : (H ^ 2)⁻¹ * τ / y = τ / (y * H ^ 2) := by simp only [div_eq_mul_inv, mul_inv]; ring
    refine ⟨sub_nonneg.mpr ((div_le_iff₀ hy).mpr ?_), sub_le_self _ (by positivity), ?_⟩
    · rw [mul_comm σ]; exact (le_div_iff₀ ht').mp hl
    · rw [he]; linarith
  · rw [min_eq_right hl, div_mul_cancel₀ _ ht0, mul_div_cancel_left₀ _ hy.ne', sub_self]
    exact ⟨le_rfl, hs, hr⟩

private lemma split {L : ℕ} {β : ℝ≥0} (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    {M cut C H : ℝ} (hhalf : 1/2 ≤ (β:ℝ)) (hB : 0 ≤ flowB L β) (hBM : flowB L β ≤ M)
    (hcut : 0 < cut) (hH : 0 ≤ H) (hC : (M*cut)^2 ≤ C)
    (U : Finset Site) (u v : Site) (pv : (Bond → Bool) → ℝ) (hpv : Measurable pv) :
    let w := flowB L β / ((β:ℝ) * chiReal L β)
    let f := fun ω : Bond → Bool => ENNReal.ofReal
      (Real.sqrt (((clusterOff U ω u).encard : ℝ≥0∞).toReal / zetaReal L β) * pv ω)
    let μ := percolationMeasure L β
    let I := ∫⁻ ω in {ω | v ∈ clusterOff U ω u}, f ω ∂μ
    let err := (ENNReal.ofReal w *
      ∫⁻ ω in {ω | v ∈ clusterOff U ω u ∧ cut * H < pv ω}, f ω ∂μ).toReal
    I < ⊤ ∧ sigmaOff L β U u v = w * I.toReal →
    err ≤ sigmaOff L β U u v ∧
    sigmaOff L β U u v ≤ (twoPointOff L β U u v).toReal / (chiReal L β * H ^ 2) +
      C * H ^ 4 * markedKernel L β (v-u) + err := by
  rintro w f μ I err ⟨hi, he⟩
  have hβ' : ENNReal.ofReal (β:ℝ) < criticalIntensity L := by rwa [ENNReal.ofReal_coe_nnreal]
  have hχ := chiReal_pos hβ'
  have hζ := zero_lt_one.trans_le (one_le_zetaReal hβ')
  have hb : 0 < (β:ℝ) := by linarith
  have hw : 0 ≤ w := div_nonneg hB (by positivity)
  let A := {ω | v ∈ clusterOff U ω u ∧ pv ω ≤ cut * H}
  let B := {ω | v ∈ clusterOff U ω u ∧ cut * H < pv ω}
  let g := ∫⁻ ω in A, f ω ∂μ
  let b := ∫⁻ ω in B, f ω ∂μ
  have hbI : b ≤ I := lintegral_mono_set (fun _ hx => hx.1)
  have hb' := (hbI.trans_lt hi).ne
  have herr : err = w * b.toReal := by
    unfold err
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hw]
  rw [he, herr]
  refine ⟨mul_le_mul_of_nonneg_left (ENNReal.toReal_mono hi.ne hbI) hw, ?_⟩
  have hi' : I ≤ g + b := by
    have h : {ω | v ∈ clusterOff U ω u} ⊆ A ∪ B := fun ω hω =>
      (le_or_gt (pv ω) (cut * H)).imp (fun h => ⟨hω, h⟩) (fun h => ⟨hω, h⟩)
    exact (lintegral_mono_set h).trans (lintegral_union_le f A B)
  have hcH : 0 ≤ cut * H := by positivity
  have hg := Auxiliary426.good_integral_le hβ U u v hζ hcH pv hpv
  have hg' : g ≠ ⊤ := (hg.trans_lt ENNReal.ofReal_lt_top).ne
  have hi'' := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hg', hb'⟩) hi'
  rw [ENNReal.toReal_add hg' hb'] at hi''
  have hq : 0 ≤ markedKernel L β (v-u) :=
    div_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg
  have heq : (volumeMarkedTwoPoint L β (v-u)).toReal =
      markedKernel L β (v-u) * (chiReal L β * zetaReal L β) := by
    rw [markedKernel, volumeMoment_two, volumeSecondMoment_toReal_eq hβ]
    field_simp
  have hgood := ENNReal.toReal_mono ENNReal.ofReal_ne_top hg
  rw [ENNReal.toReal_ofReal (by positivity)] at hgood
  refine (mul_le_mul_of_nonneg_left hi'' hw).trans ?_
  rw [mul_add]
  exact add_le_add ((mul_le_mul_of_nonneg_left hgood hw).trans
    ((Auxiliary426.good_real hχ hζ hhalf hBM (hB.trans hBM) ENNReal.toReal_nonneg hq heq hcH).trans
      (quadratic hχ ENNReal.toReal_nonneg hq hC))) le_rfl

private lemma weak {d A Cw Cf : ℝ} {n : ℝ≥0∞} (hd : 0 < d) (hd1 : d ≤ 1)
    (hf : 0 < Cf) (hw : |Cw| ^ 3 ≤ A) (hf' : 2 * Cf ≤ A)
    (h : n ≤ ENNReal.ofReal Cw ∨
      n ^ 3 ≤ ENNReal.ofReal (Cf * (1 + Real.log (1/d) ^ 4))) :
    n ^ 3 ≤ ENNReal.ofReal (A * d ^ (-4:ℝ)) := by
  have h1 : 1 ≤ d ^ (-4:ℝ) := by
    simpa using Real.rpow_le_rpow_of_exponent_ge hd hd1 (by norm_num : (-4:ℝ) ≤ 0)
  rcases h with h | h
  · refine (ENNReal.pow_le_pow_left (h.trans (ENNReal.ofReal_le_ofReal (le_abs_self _)))).trans ?_
    rw [← ENNReal.ofReal_pow (abs_nonneg _)]
    exact ENNReal.ofReal_le_ofReal (hw.trans (le_mul_of_one_le_right ((by positivity : 0 ≤ |Cw| ^ 3).trans hw) h1))
  · have hl : Real.log (1/d) ^ 4 ≤ d ^ (-4:ℝ) := by
      have h0 := Real.log_nonneg (one_le_one_div hd hd1)
      refine (pow_le_pow_left₀ h0 (Real.log_le_self (by positivity)) 4).trans_eq ?_
      rw [one_div, inv_pow, Real.rpow_neg hd.le, ← Real.rpow_natCast d 4]
      norm_num
    exact h.trans (ENNReal.ofReal_le_ofReal (by
      calc
        _ ≤ Cf * (d ^ (-4:ℝ) + d ^ (-4:ℝ)) := by gcongr
        _ = 2 * Cf * d ^ (-4:ℝ) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right hf' (by positivity)))

end Auxiliary430

open Auxiliary430

set_option linter.unusedVariables false in
/-- The positive source uses the explicit clipped coefficient, with the quadratic bound from its
construction included.
The contraction tolerance is fixed small before the entry constants: ∃ τe₀ precedes them, as in
the continuation. -/
theorem clipped_deleted_source_bounds_of_inputs
    (h_sigmaOff_eq_pivotal_weight : ∀ (L : ℕ) (hL : 1 ≤ L) (β : ℝ≥0) (hβ0 : 0 < β)
    (hβ : (β : ℝ≥0∞) < criticalIntensity L) (U : Finset (Fin 6 → ℤ)) (u v : (Fin 6 → ℤ)),
        let a := entryJ L / (Real.exp ((β : ℝ) * entryJ L) - 1)
        let pv := fun (U : Finset (Fin 6 → ℤ)) (u v : (Fin 6 → ℤ)) (ω : Bond → Bool) =>
          (β : ℝ) * a * pivotalDist (closeAt U ω) u v /
            Real.sqrt ((clusterOff U ω u).encard : ℝ≥0∞).toReal
        let e := ∫⁻ ω in {ω | v ∈ clusterOff U ω u},
          ENNReal.ofReal (Real.sqrt (((clusterOff U ω u).encard : ℝ≥0∞).toReal /
            zetaReal L β) * pv U u v ω) ∂percolationMeasure L β
        e < ⊤ ∧ sigmaOff L β U u v = flowB L β / ((β : ℝ) * chiReal L β) * e.toReal)
    (h_stopped_late_fourier_bounds : ∀ (Cb CopAbs : ℝ) (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (hδ : δ ≤ 1e-8) (hc₀ : 0 < c₀) (hc₀1 : c₀ ≤ 1)
    (rowLoss rowDecay rowWindow rowPower rowWidth : ℝ),
        ∃ τe₀ > (0 : ℝ), ∀ τe : ℝ, 0 < τe → τe ≤ τe₀ →
        ∀ (Klook : ℝ) (profileOrder rowContactOrder rowMomentOrder rowTailOrder : ℕ)
          (Re ae rowRadius rowThreshold rowCut CI Cweak Cop Cprofile Cmark : ℝ) (Cform : ℕ → ℝ)
          (rowCutConst rowPairConst rowTailConst rowPivotalConst rowSourceConst rowTraceConst
            rowSplitConst rowEnvelopeConst : ℝ),
        ∃ C > (0 : ℝ), ∀ p > (3 : ℝ), ∃ Cₚ > (0 : ℝ), ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → ∀ T : ℝ,
          EntryStanding L δ M c₀ K K' T
              Cb CopAbs Klook profileOrder Cop Cprofile Cmark Cform CI Cweak τe Re ae
              rowLoss rowDecay rowWindow rowPower rowWidth rowContactOrder rowMomentOrder rowTailOrder
              rowRadius rowThreshold rowCut rowCutConst rowPairConst rowTailConst rowPivotalConst
              rowSourceConst rowTraceConst rowSplitConst rowEnvelopeConst →
        ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
          entryS0 L ≤ flowTime L β → flowTime L β ≤ T →
          (latticeWeakNorm L β (3 / 2)
              (fun x => ∑' y, interaction L y * normalizedTwoPoint L β (x - y))) ^ 3 ≤ ENNReal.ofReal (C * (1 + (Real.log (1 / flowLambda L β)) ^ 4)) ∧
          Integrable (fun θ => phi L β θ ^ p) (nuMeasure L β) ∧
          (∫ θ, phi L β θ ^ p ∂nuMeasure L β) ≤ Cₚ * (1 + (Real.log (1 / flowLambda L β)) ^ 4))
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
    (h_sigmaOff_le_interaction_mu_convolution : ∀ (L : ℕ) (hL : 1 ≤ L) (β : ℝ≥0)
    (hβ : (β : ℝ≥0∞) < criticalIntensity L) (U : Finset (Fin 6 → ℤ)) (u v : (Fin 6 → ℤ)),
        Summable (fun x : (Fin 6 → ℤ) => (∑' y : Fin 6 → ℤ, interaction L y * normalizedTwoPoint L β (x - y)) * normalizedTwoPoint L β (v - u - x)) ∧
        sigmaOff L β U u v ≤ (flowG L β)⁻¹ *
          (∑' x : (Fin 6 → ℤ), (∑' y : Fin 6 → ℤ, interaction L y * normalizedTwoPoint L β (x - y)) * normalizedTwoPoint L β (v - u - x)))
    (h_global_pivotal_exponential_and_cut :
        ∃ c > (0 : ℝ), ∃ C₁ > (0 : ℝ),
        ∀ (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (hc₀ : 0 < c₀) (hc₀1 : c₀ ≤ 1),
        ∃ C₂ > (0 : ℝ), ∀ P > (0 : ℝ), ∃ cut > (0 : ℝ), ∃ C₃ > (0 : ℝ),
        ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → ∀ T : ℝ,
          EntryHistory L δ M c₀ K K' T →
        ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
          entryS0 L / 2 ≤ flowTime L β → flowTime L β ≤ T →
        ∀ (U : Finset (Fin 6 → ℤ)) (u : (Fin 6 → ℤ)),
        let a := entryJ L / (Real.exp ((β : ℝ) * entryJ L) - 1)
        let pv := fun (U : Finset (Fin 6 → ℤ)) (u v : (Fin 6 → ℤ)) (ω : Bond → Bool) =>
          (β : ℝ) * a * pivotalDist (closeAt U ω) u v /
            Real.sqrt ((clusterOff U ω u).encard : ℝ≥0∞).toReal
        (susceptibility L β)⁻¹ *
            (∫⁻ ω, ∑' v : clusterOff U ω u, ENNReal.ofReal (Real.exp (c * pv U u v ω))
              ∂percolationMeasure L β) ≤ ENNReal.ofReal (C₁ * (1 + Real.log (zetaReal L β))) ∧
        C₁ * (1 + Real.log (zetaReal L β)) ≤ C₂ / flowLambda L β ∧
        (∑' v : (Fin 6 → ℤ), ENNReal.ofReal (flowB L β / ((β : ℝ) * chiReal L β)) *
            ∫⁻ ω in {ω | v ∈ clusterOff U ω u ∧ cut * Real.log (1 / flowLambda L β) < pv U u v ω},
              ENNReal.ofReal (Real.sqrt (((clusterOff U ω u).encard : ℝ≥0∞).toReal /
                zetaReal L β) * pv U u v ω) ∂percolationMeasure L β) ≤
          ENNReal.ofReal (C₃ * flowLambda L β ^ P))
    (W : ℝ) (hW : 0 < W) (P : ℝ) (hP : 0 < P) (Cb CopAbs : ℝ) (δ M c₀ : ℝ) (K K' : ℕ → ℝ)
    (hδ : δ ≤ 1e-8) (hc₀ : 0 < c₀) (hc₀1 : c₀ ≤ 1) (rowLoss rowDecay rowWindow rowPower rowWidth : ℝ) :
    ∃ τe₀ > (0 : ℝ), ∀ τe : ℝ, 0 < τe → τe ≤ τe₀ →
    ∀ (Klook : ℝ) (profileOrder rowContactOrder rowMomentOrder rowTailOrder : ℕ)
      (Re ae rowRadius rowThreshold rowCut CI Cweak Cop Cprofile Cmark : ℝ) (Cform : ℕ → ℝ)
      (rowCutConst rowPairConst rowTailConst rowPivotalConst rowSourceConst rowTraceConst
        rowSplitConst rowEnvelopeConst : ℝ),
    ∃ C > (0 : ℝ), ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → ∀ T : ℝ,
      EntryStanding L δ M c₀ K K' T
          Cb CopAbs Klook profileOrder Cop Cprofile Cmark Cform CI Cweak τe Re ae
          rowLoss rowDecay rowWindow rowPower rowWidth rowContactOrder rowMomentOrder rowTailOrder
          rowRadius rowThreshold rowCut rowCutConst rowPairConst rowTailConst rowPivotalConst
          rowSourceConst rowTraceConst rowSplitConst rowEnvelopeConst →
    ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
      entryS0 L ≤ flowTime L β → flowTime L β ≤ T →
    let x := chiReal L β
      let v₀ := flowLambda L β ^ W
      let x₀ := v₀ * x
      ∃ B : ℝ → ℝ≥0, B x = β ∧ ContinuousOn B (Set.Icc x₀ x) ∧
        (∀ y ∈ Set.Icc x₀ x, B y ≤ β ∧ chiReal L (B y) = y ∧
          entryS0 L / 2 ≤ flowTime L (B y)) ∧
        let τ := fun (U : Finset (Fin 6 → ℤ)) (u v : (Fin 6 → ℤ)) y =>
          (twoPointOff L (B y) U u v).toReal
        let σ := fun (U : Finset (Fin 6 → ℤ)) (u v : (Fin 6 → ℤ)) y => sigmaOff L (B y) U u v
        let H := fun y => Real.log (1 / flowLambda L (B y))
        let a := fun U u v y => if τ U u v y = 0 then 0
          else min ((H y ^ 2)⁻¹) (y * σ U u v y / τ U u v y)
        let b := fun U u v y => σ U u v y - a U u v y * τ U u v y / y
        let E := fun U u v y => Real.exp (∫ z in y..x, a U u v z / z)
        ∃ err : Finset (Fin 6 → ℤ) → (Fin 6 → ℤ) → ℝ → (Fin 6 → ℤ) → ℝ,
        let major := fun u v y => C * H y ^ 4 * markedKernel L (B y) (v - u)
        (∀ (U : Finset (Fin 6 → ℤ)) u y, y ∈ Set.Icc x₀ x →
          (∀ v, 0 ≤ err U u y v) ∧ scaledNorm L (B y) 2 (err U u y) ≤
            ENNReal.ofReal (C * flowLambda L (B y) ^ P)) ∧
        (∀ (U : Finset (Fin 6 → ℤ)) u v y, y ∈ Set.Icc x₀ x →
          0 ≤ b U u v y ∧ b U u v y ≤ σ U u v y ∧
          b U u v y ≤ major u v y + err U u y v ∧
          σ U u v y ≤ τ U u v y / (y * H y ^ 2) + major u v y + err U u y v) := by
  obtain ⟨τ₀, hτ₀, hFourier⟩ := h_stopped_late_fourier_bounds Cb CopAbs δ M c₀ K K' hδ hc₀ hc₀1
    rowLoss rowDecay rowWindow rowPower rowWidth
  refine ⟨τ₀, hτ₀, ?_⟩
  intro τe hτe hτe' Klook n₁ n₂ n₃ n₄ Re ae r₁ r₂ r₃ CI Cweak Cop Cprofile Cmark Cform
    r₄ r₅ r₆ r₇ r₈ r₉ r₁₀ r₁₁
  obtain ⟨Cf, hf, hfour⟩ := hFourier τe hτe hτe' Klook n₁ n₂ n₃ n₄ Re ae r₁ r₂ r₃
    CI Cweak Cop Cprofile Cmark Cform r₄ r₅ r₆ r₇ r₈ r₉ r₁₀ r₁₁
  obtain ⟨Cp, -, Lf, hF⟩ := hfour 4 (by norm_num)
  obtain ⟨c, hc, Ct, -, Cw, -, Ca, -, Lw, hwin⟩ :=
    h_stopped_scale_window W 1 hW.le one_pos δ M c₀ K K' hc₀ hc₀1
  obtain ⟨c₁, -, C₁, -, hpiv⟩ := h_global_pivotal_exponential_and_cut
  obtain ⟨C₂, -, hpiv'⟩ := hpiv δ M c₀ K K' hc₀ hc₀1
  obtain ⟨cut, hcut, C₃, hC₃, Lp, hp⟩ := hpiv' (6*P+45) (by positivity)
  let D := max (max 1 continuumC4) (max (|Cweak| ^ 3) (2 * Cf))
  have hD : 1 ≤ D := (le_max_left _ _).trans (le_max_left _ _)
  have hDc : continuumC4 ≤ D := (le_max_right _ _).trans (le_max_left _ _)
  have hDw : |Cweak| ^ 3 ≤ D := (le_max_left _ _).trans (le_max_right _ _)
  have hDf : 2 * Cf ≤ D := (le_max_right _ _).trans (le_max_right _ _)
  let Ce := C₃ ^ (1/6 : ℝ) * (c⁻¹ * (30*D * (61*D))) ^ (5/6 : ℝ)
  let C := max ((M*cut)^2) Ce
  have hC : 0 < C := by
    have : 0 < D := zero_lt_one.trans_le hD
    exact lt_of_lt_of_le (by unfold Ce; positivity : 0 < Ce) (le_max_right _ _)
  refine ⟨C, hC, eventually_atTop.1 ?_⟩
  filter_upwards [eventually_ge_atTop 1, eventually_ge_atTop Lf, eventually_ge_atTop Lw,
      eventually_ge_atTop Lp, Auxiliary603.tendsto_entryJ.eventually (ge_mem_nhds hc₀),
      Auxiliary603.tendsto_entryR.eventually (eventually_ge_atTop (2*Cb))]
    with L hL hLf hLw hLp hJ hR
  intro T hstand β hβ hs ht x v₀ x₀
  have hist := hstand.1
  obtain ⟨-, hpost, hall⟩ := hwin L hLw T hist
  have hzero : 0 ≤ entryS0 L := sq_nonneg _
  have hhalf := (hall β hβ (by linarith) ht).1
  have hβ' : ENNReal.ofReal (β:ℝ) < criticalIntensity L := by rwa [ENNReal.ofReal_coe_nnreal]
  have hβ0 : 0 < (β:ℝ) := lt_of_lt_of_le (by norm_num) hhalf
  obtain ⟨B, hBx, hBc, hB⟩ := Auxiliary430.window hL hβ (flowLambda_pos hL hβ0 hβ')
    (hpost β hβ hs ht).2.2.2.2
  refine ⟨B, hBx, hBc, hB, ?_⟩
  intro τ σ H a b
  let pv := fun (U : Finset Site) (u v : Site) (y : ℝ) (ω : Bond → Bool) =>
    (B y : ℝ) * (entryJ L / (Real.exp ((B y : ℝ) * entryJ L) - 1)) *
      pivotalDist (closeAt U ω) u v / Real.sqrt ((clusterOff U ω u).encard : ℝ≥0∞).toReal
  let err := fun (U : Finset Site) (u : Site) (y : ℝ) (v : Site) =>
    (ENNReal.ofReal (flowB L (B y) / ((B y : ℝ) * chiReal L (B y))) *
      ∫⁻ ω in {ω | v ∈ clusterOff U ω u ∧ cut * H y < pv U u v y ω},
        ENNReal.ofReal (Real.sqrt (((clusterOff U ω u).encard : ℝ≥0∞).toReal /
          zetaReal L (B y)) * pv U u v y ω) ∂percolationMeasure L (B y)).toReal
  refine ⟨err, ?_⟩
  intro major
  suffices hrow : ∀ (U : Finset Site) (u : Site) (y : ℝ), y ∈ Set.Icc x₀ x →
      scaledNorm L (B y) 2 (err U u y) ≤ ENNReal.ofReal (C * flowLambda L (B y) ^ P) ∧
      ∀ v, 0 ≤ b U u v y ∧ b U u v y ≤ σ U u v y ∧
        b U u v y ≤ major u v y + err U u y v ∧
        σ U u v y ≤ τ U u v y / (y * H y ^ 2) + major u v y + err U u y v from
    ⟨fun U u y hy => ⟨fun _ => ENNReal.toReal_nonneg, (hrow U u y hy).1⟩,
      fun U u v y hy => (hrow U u y hy).2 v⟩
  intro U u y hy
  obtain ⟨hle, hχy, hs₁⟩ := hB y hy
  have hby : (B y : ℝ≥0∞) < criticalIntensity L := (ENNReal.coe_le_coe.mpr hle).trans_lt hβ
  have hby' : ENNReal.ofReal (B y : ℝ) < criticalIntensity L := by rwa [ENNReal.ofReal_coe_nnreal]
  have hs₂ := (Auxiliary774.flowTime_le_of_le hL (B y).2 (NNReal.coe_le_coe.mpr hle) hβ').trans ht
  obtain ⟨hhalf, htwo, -, hG, -⟩ := hall (B y) hby hs₁ hs₂
  have hb0 : 0 < (B y : ℝ) := lt_of_lt_of_le (by norm_num) hhalf
  have hd := flowLambda_pos hL hb0 hby'
  have hd1 := Auxiliary426.lambda_le_one hL hby hhalf hc₀ hJ
    (fun z hz hs₃ hs₄ => (hist.2 z hz hs₃ hs₄).2.2.1) hs₁
    (fun h z hz hs₃ => ((hpost (B y) hby h hs₂).2.2.1 z hz hs₃).2.2.2)
  have hH : 0 ≤ H y := Real.log_nonneg (one_le_one_div hd hd1)
  have hBM := (hist.1.2.2.2 (B y) (B y).2 hby' hs₁ hs₂).2.2.2.2
  have hB0 : 0 ≤ flowB L (B y) :=
    div_nonneg (Real.sqrt_nonneg _) ((mul_pos hc (Real.rpow_pos_of_pos hd _)).trans_le hG).le
  have hsplit : ∀ v, err U u y v ≤ σ U u v y ∧
      σ U u v y ≤ τ U u v y / (y * H y ^ 2) + major u v y + err U u y v := by
    intro v
    have h := Auxiliary430.split hby hhalf hB0 hBM hcut hH (show (M*cut)^2 ≤ C from le_max_left _ _)
      U u v (pv U u v y) (Auxiliary426.pv_measurable _ U u v)
      (h_sigmaOff_eq_pivotal_weight L hL (B y) (NNReal.coe_pos.mp hb0) hby U u v)
    unfold err
    rw [hχy] at h ⊢
    exact h
  constructor
  · have hw : latticeWeakNorm L (B y) (3 / 2)
        (fun x => ∑' z, interaction L z * normalizedTwoPoint L (B y) (x - z)) ^ 3 ≤
        ENNReal.ofReal (D * flowLambda L (B y) ^ (-4:ℝ)) := by
      apply Auxiliary430.weak hd hd1 hf hDw hDf
      rcases le_total (flowTime L (B y)) (entryS0 L) with h | h
      · have hstart : Cb * entryR L ≤ entryS0 L / 2 := by
          unfold entryS0
          nlinarith [one_le_entryR hL]
        exact Or.inl (hstand.2.2.2.1 (B y) hby (hstart.trans hs₁) h)
      · exact Or.inr (hF L hLf T hstand (B y) hby h hs₂).1
    have hm : ∑' v, ENNReal.ofReal (err U u y v) ≤
        ENNReal.ofReal (C₃ * flowLambda L (B y) ^ (6*P+45)) :=
      le_trans (tsum_le_tsum fun _ => ENNReal.ofReal_toReal_le)
        (hp L hLp T hist (B y) hby hs₁ hs₂ U u).2.2
    refine (error_norm hL hby hb0 htwo hC₃ hc hD hDc hd1 hG hw u (err U u y)
      (fun _ => ENNReal.toReal_nonneg) hm (fun v => (hsplit v).1.trans
        (h_sigmaOff_le_interaction_mu_convolution L hL (B y) hby U u v).2)).trans ?_
    exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))
  · intro v
    have hpos : 0 < y := hχy ▸ chiReal_pos hby'
    have herr : 0 ≤ err U u y v := ENNReal.toReal_nonneg
    have hq : 0 ≤ markedKernel L (B y) (v-u) :=
      div_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg
    have hm : 0 ≤ major u v y := mul_nonneg (mul_nonneg hC.le (by positivity)) hq
    obtain ⟨he, hσ⟩ := hsplit v
    obtain ⟨hb, hbσ, hbr⟩ := Auxiliary430.clip hpos (show 0 ≤ τ U u v y from ENNReal.toReal_nonneg)
      (herr.trans he) (add_nonneg hm herr) (by rw [← add_assoc]; exact hσ)
    exact ⟨hb, hbσ, hbr, hσ⟩

end Z6
