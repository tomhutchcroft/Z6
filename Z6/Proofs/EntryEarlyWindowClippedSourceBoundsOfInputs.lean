module

public import Mathlib
public import Z6.Combinatorics.PivotalMonotone
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.Defs.Frontier
public import Z6.Defs.Sec3
public import Z6.Defs.Sec5
public import Z6.Defs.Sec6
public import Z6.Defs.Sec7
public import Z6.Defs.Sec8
public import Z6.External.Russo
public import Z6.Foundations.CovarianceSign
public import Z6.Foundations.EntryParameters
public import Z6.Foundations.RootedLaw
public import Z6.Foundations.TreeGraph
public import Z6.Foundations.TwoPoint
public import Z6.Statements.IsISELaw
import Z6.Assembly.BetaLeFlowB
import Z6.Proofs.SmoothedPivotalGoodPartBound
import Z6.Proofs.SmoothedPivotalGoodPartBoundAux3
import Z6.Proofs.SpatialClockDiscrepancyImproperIntegralConvergesAux2
import Z6.Proofs.EntryCalibratedScalarSlopesAux
import Z6.Proofs.EntryCalibratedScalarSlopesAux2
import Z6.Proofs.ClippedDeletedSourceBoundsAux
import Z6.Proofs.ChiBijection
import Z6.Proofs.SmoothedEndpointWeakFeedbackAux
import Z6.Proofs.MixedReturnInterpolatedBaselinesSuppliersAux2
import Z6.Proofs.EntryWalkInitialScalarLimits

/-!
# Early-window clipped source bounds

The weak norm and the bounds on `B` and `G` come from entry:coarse on the whole window; the history
chart is the inverse of chi on [j^W chi, chi]; the logarithmic truncation comes from the early
pivotal cut at `Klook + W`; the error is the minimal nonnegative excess of the source over the good
majorant, which is measurable in the chart variable and is dominated pointwise by the Russo
exceptional part.
-/

public section

open Classical
open Filter MeasureTheory UnitAddTorus
open MeasureTheory Filter Set
open scoped DiscreteConvolution NNReal ENNReal Topology ComplexConjugate

namespace Z6

namespace Auxiliary2546

private abbrev Site := Fin 6 → ℤ

private theorem half_le_of_time {L : ℕ} (hL : 1 ≤ L) {β : ℝ≥0}
    (hβ : (β : ℝ≥0∞) < criticalIntensity L) (ht : 1 ≤ flowTime L β) : 1 / 2 ≤ (β : ℝ) := by
  by_contra h
  rw [not_le] at h
  have hχ : 0 < chiReal L β := chiReal_pos (by simpa using hβ)
  have h1 : flowTime L β ≤ Real.log 2 := by
    unfold flowTime
    exact Real.log_le_log hχ (Auxiliary603.chiReal_le_two hL h.le)
  linarith [Real.log_two_lt_d9]

/-- The inverse chart of `χ` on `[x₀, χ(β)]` for `1 < x₀ ≤ χ(β)`. -/
private theorem chart {L : ℕ} (hL : 1 ≤ L) {β : ℝ≥0} (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    {x₀ : ℝ} (h1 : 1 < x₀) (hx : x₀ ≤ chiReal L β) :
    ∃ B : ℝ → ℝ≥0, B (chiReal L β) = β ∧ ContinuousOn B (Icc x₀ (chiReal L β)) ∧
      ∀ y ∈ Icc x₀ (chiReal L β), 0 < B y ∧ B y ≤ β ∧ chiReal L (B y) = y := by
  have hβ' : ENNReal.ofReal (β : ℝ) < criticalIntensity L := by simpa using hβ
  have hs : ∀ z ∈ Icc (0 : ℝ) β, ENNReal.ofReal z < criticalIntensity L := fun _ hz =>
    (ENNReal.ofReal_le_ofReal hz.2).trans_lt hβ'
  have hcont : ContinuousOn (chiReal L) (Icc 0 (β : ℝ)) := fun z hz =>
    (Auxiliary774.chi_hasDerivWithin hL hz.1 (hs z hz)).continuousWithinAt.mono Icc_subset_Ici_self
  have hmem : x₀ ∈ Icc (chiReal L 0) (chiReal L β) := by
    rw [Auxiliary815.chiReal_zero']
    exact ⟨h1.le, hx⟩
  obtain ⟨c, hc, hce⟩ := intermediate_value_Icc β.2 hcont hmem
  have hc0 : 0 < c := by
    rcases hc.1.eq_or_lt with h | h
    · rw [← h, Auxiliary815.chiReal_zero'] at hce
      linarith
    · exact h
  let a : ℝ≥0 := c.toNNReal
  have hac : (a : ℝ) = c := Real.coe_toNNReal _ hc.1
  have ha : 0 < a := by
    rw [← NNReal.coe_pos, hac]
    exact hc0
  have hab : a ≤ β := by
    rw [← NNReal.coe_le_coe, hac]
    exact hc.2
  have hχa : chiReal L a = x₀ := by rw [hac, hce]
  obtain ⟨B, -, hBb, hB⟩ := Auxiliary1212.parametrization hL ha hab hβ
  rw [hχa] at hB
  refine ⟨B, hBb, ?_, fun y hy => ?_⟩
  · intro y hy
    obtain ⟨-, -, hd⟩ := hB y hy
    have h : ContinuousAt (fun z => ((B z : ℝ)).toNNReal) y :=
      continuous_real_toNNReal.continuousAt.comp hd.continuousAt
    simp only [Real.toNNReal_coe] at h
    exact h.continuousWithinAt
  · obtain ⟨⟨hl, hu⟩, he, -⟩ := hB y hy
    exact ⟨ha.trans_le hl, hu, he⟩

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

private lemma time_arith {Klook W Cb ℓ T : ℝ} (hK : 0 ≤ Klook) (hW : 0 < W) (hCb : 0 < Cb)
    (hℓ : 32 * (Klook + W + Cb + 2) ≤ ℓ) (hlo : (1 + ℓ) ^ 2 / 32 - Klook * ℓ ≤ T) :
    Cb * (1 + ℓ) + 1 + W * ℓ ≤ T := by
  have h0 : 0 ≤ ℓ := by nlinarith
  nlinarith [mul_nonneg (by positivity : 0 ≤ (1 + ℓ) / 32)
    (sub_nonneg.2 (show 32 * (Klook + W + Cb + 2) ≤ 1 + ℓ by linarith))]

private lemma flowB_le_two {G V : ℝ} (hG : 9 / 10 ≤ G) (hV : V ≤ 11 / 10) :
    Real.sqrt V / G ≤ 2 := by
  have hG0 : 0 < G := by linarith
  rw [div_le_iff₀ hG0]
  refine Real.sqrt_le_iff.mpr ⟨by linarith, ?_⟩
  nlinarith

private lemma one_le_rpow_neg {d : ℝ} (hd : 0 < d) (hd1 : d ≤ 1) : 1 ≤ d ^ (-4 : ℝ) := by
  simpa using Real.rpow_le_rpow_of_exponent_ge hd hd1 (by norm_num : (-4 : ℝ) ≤ 0)

/-- The row estimate at one intensity of the window: the error, defined as the minimal
nonnegative excess of the source over the good majorant, has small scaled norm. -/
private theorem row {L : ℕ} (hL1 : 1 ≤ L) {β : ℝ≥0} (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    {Cl cl cut Ccut C₃ D Csrc P y H : ℝ}
    (hCl : 0 < Cl) (hcl : 0 < cl) (hcut : 0 < cut) (hCs1 : (2 * cut) ^ 2 ≤ Csrc)
    (hD1 : 1 ≤ D) (hDc : continuumC4 ≤ D) (hDw : Cl ^ 3 ≤ D) (hC₃ : 0 < C₃)
    (hC₃le : ∀ j d : ℝ, 0 ≤ j → cl * j ≤ d → Ccut * j ^ (6 * P + 45) ≤ C₃ * d ^ (6 * P + 45))
    (hCs2 : ∀ j d : ℝ, 0 ≤ j → 0 ≤ d → d ≤ Cl * j →
      C₃ ^ (1 / 6 : ℝ) * ((1 / 2 : ℝ)⁻¹ * (30 * D * (61 * D))) ^ (5 / 6 : ℝ) * d ^ P ≤
        Csrc * j ^ P)
    (hj0 : 0 < entryJ L) (hj1 : entryJ L ≤ 1) (hClj : Cl * entryJ L ≤ 1)
    (hy : chiReal L β = y) (hH : H = Real.log (1 / entryJ L))
    (hhalf : 1 / 2 ≤ (β : ℝ)) (hG : 9 / 10 ≤ flowG L β) (hV : flowV L β ≤ 11 / 10)
    (hlam1 : cl * entryJ L ≤ flowLambda L β) (hlam2 : flowLambda L β ≤ Cl * entryJ L)
    (hweak : latticeWeakNorm L β (3 / 2)
      (fun x => ∑' z, interaction L z * normalizedTwoPoint L β (x - z)) ≤ ENNReal.ofReal Cl)
    (hcut1 : ∀ (U : Finset Site) (u : Site),
      (∑' v : Site, ENNReal.ofReal (flowB L β / ((β : ℝ) * chiReal L β)) *
        ∫⁻ ω in {ω | v ∈ clusterOff U ω u ∧ cut * H <
            (β : ℝ) * (entryJ L / (Real.exp ((β : ℝ) * entryJ L) - 1)) *
              pivotalDist (closeAt U ω) u v / Real.sqrt ((clusterOff U ω u).encard : ℝ≥0∞).toReal},
          ENNReal.ofReal (Real.sqrt (((clusterOff U ω u).encard : ℝ≥0∞).toReal /
            zetaReal L β) * ((β : ℝ) * (entryJ L / (Real.exp ((β : ℝ) * entryJ L) - 1)) *
              pivotalDist (closeAt U ω) u v /
                Real.sqrt ((clusterOff U ω u).encard : ℝ≥0∞).toReal)) ∂percolationMeasure L β) ≤
        ENNReal.ofReal (Ccut * entryJ L ^ (6 * P + 45)))
    (h_eq : ∀ (U : Finset Site) (u v : Site),
      let a := entryJ L / (Real.exp ((β : ℝ) * entryJ L) - 1)
      let pv := fun (U : Finset (Fin 6 → ℤ)) (u v : (Fin 6 → ℤ)) (ω : Bond → Bool) =>
        (β : ℝ) * a * pivotalDist (closeAt U ω) u v /
          Real.sqrt ((clusterOff U ω u).encard : ℝ≥0∞).toReal
      let e := ∫⁻ ω in {ω | v ∈ clusterOff U ω u},
        ENNReal.ofReal (Real.sqrt (((clusterOff U ω u).encard : ℝ≥0∞).toReal /
          zetaReal L β) * pv U u v ω) ∂percolationMeasure L β
      e < ⊤ ∧ sigmaOff L β U u v = flowB L β / ((β : ℝ) * chiReal L β) * e.toReal)
    (h_tree : ∀ (U : Finset Site) (u v : Site),
      Summable (fun x : (Fin 6 → ℤ) => (∑' z : Fin 6 → ℤ, interaction L z *
        normalizedTwoPoint L β (x - z)) * normalizedTwoPoint L β (v - u - x)) ∧
      sigmaOff L β U u v ≤ (flowG L β)⁻¹ *
        (∑' x : (Fin 6 → ℤ), (∑' z : Fin 6 → ℤ, interaction L z * normalizedTwoPoint L β (x - z)) *
          normalizedTwoPoint L β (v - u - x)))
    (U : Finset Site) (u : Site) :
    (∀ v, 0 ≤ sigmaOff L β U u v) ∧
    scaledNorm L β 2 (fun v => max 0 (sigmaOff L β U u v -
      (twoPointOff L β U u v).toReal / (y * H ^ 2) -
        Csrc * H ^ 4 * markedKernel L β (v - u))) ≤ ENNReal.ofReal (Csrc * entryJ L ^ P) := by
  subst hy
  have hβ' : ENNReal.ofReal (β : ℝ) < criticalIntensity L := by rwa [ENNReal.ofReal_coe_nnreal]
  have hG0 : 0 < flowG L β := by linarith
  have hBM : flowB L β ≤ 2 := flowB_le_two hG hV
  have hB0 : 0 ≤ flowB L β := div_nonneg (Real.sqrt_nonneg _) hG0.le
  have hβle : (β : ℝ) ≤ 2 := (beta_le_flowB hL1 hβ).trans hBM
  have hb0 : 0 < (β : ℝ) := lt_of_lt_of_le (by norm_num) hhalf
  have hd : 0 < flowLambda L β := lt_of_lt_of_le (mul_pos hcl hj0) hlam1
  have hd1 : flowLambda L β ≤ 1 := hlam2.trans hClj
  have hHnn : 0 ≤ H := hH ▸ Real.log_nonneg (one_le_one_div hj0 hj1)
  let pv : Site → (Bond → Bool) → ℝ := fun v ω =>
    (β : ℝ) * (entryJ L / (Real.exp ((β : ℝ) * entryJ L) - 1)) *
      pivotalDist (closeAt U ω) u v / Real.sqrt ((clusterOff U ω u).encard : ℝ≥0∞).toReal
  let errR : Site → ℝ := fun v =>
    (ENNReal.ofReal (flowB L β / ((β : ℝ) * chiReal L β)) *
      ∫⁻ ω in {ω | v ∈ clusterOff U ω u ∧ cut * H < pv v ω},
        ENNReal.ofReal (Real.sqrt (((clusterOff U ω u).encard : ℝ≥0∞).toReal /
          zetaReal L β) * pv v ω) ∂percolationMeasure L β).toReal
  have hsplit : ∀ v, errR v ≤ sigmaOff L β U u v ∧ sigmaOff L β U u v ≤
      (twoPointOff L β U u v).toReal / (chiReal L β * H ^ 2) +
        Csrc * H ^ 4 * markedKernel L β (v - u) + errR v := fun v =>
    split hβ hhalf hB0 hBM hcut hHnn hCs1 U u v (pv v) (Auxiliary426.pv_measurable _ U u v)
      (h_eq U u v)
  have hσ0 : ∀ v, 0 ≤ sigmaOff L β U u v := fun v =>
    ENNReal.toReal_nonneg.trans (hsplit v).1
  refine ⟨hσ0, ?_⟩
  let f : Site → ℝ := fun v => max 0 (sigmaOff L β U u v -
    (twoPointOff L β U u v).toReal / (chiReal L β * H ^ 2) -
      Csrc * H ^ 4 * markedKernel L β (v - u))
  have hf0 : ∀ v, 0 ≤ f v := fun v => le_max_left _ _
  have hfR : ∀ v, f v ≤ errR v := fun v =>
    max_le ENNReal.toReal_nonneg (by linarith [(hsplit v).2])
  have hw : latticeWeakNorm L β (3 / 2)
      (fun x => ∑' z, interaction L z * normalizedTwoPoint L β (x - z)) ^ 3 ≤
      ENNReal.ofReal (D * flowLambda L β ^ (-4 : ℝ)) := by
    refine (pow_le_pow_left₀ zero_le hweak 3).trans ?_
    rw [← ENNReal.ofReal_pow hCl.le]
    exact ENNReal.ofReal_le_ofReal
      (hDw.trans (le_mul_of_one_le_right (by linarith) (one_le_rpow_neg hd hd1)))
  have hm : ∑' v, ENNReal.ofReal (f v) ≤
      ENNReal.ofReal (C₃ * flowLambda L β ^ (6 * P + 45)) := by
    have h2 := hcut1 U u
    refine le_trans (tsum_le_tsum fun v => ?_) (h2.trans ?_)
    · exact (ENNReal.ofReal_le_ofReal (hfR v)).trans ENNReal.ofReal_toReal_le
    · exact ENNReal.ofReal_le_ofReal (hC₃le _ _ hj0.le hlam1)
  have hGl : (1 / 2 : ℝ) * flowLambda L β ^ (0.287 : ℝ) ≤ flowG L β := by
    have := Real.rpow_le_one hd.le hd1 (by norm_num : (0 : ℝ) ≤ 0.287)
    linarith
  have hn := Auxiliary430.error_norm hL1 hβ hb0 hβle (C₃ := C₃) (D := D) (c := 1 / 2) (P := P) hC₃
    (by norm_num) hD1 hDc hd1 hGl hw u f hf0 hm
    (fun v => ((hfR v).trans (hsplit v).1).trans (h_tree U u v).2)
  exact hn.trans (ENNReal.ofReal_le_ofReal (hCs2 _ _ hj0.le hd.le hlam2))

end Auxiliary2546

open Auxiliary2546

set_option linter.unusedVariables false in
/-- The clipped source bounds in the early entry window, with earlier results as hypotheses. -/
theorem entry_early_window_clipped_source_bounds_of_inputs
    (h_entry_early_window_pivotal_cut : ∀ (P Klook : ℝ) (hP : 0 < P) (hKlook : 0 ≤ Klook),
      ∃ c C₁ C₂ cut Ccut : ℝ,
      0 < c ∧ 0 < C₁ ∧ 0 < C₂ ∧ 0 < cut ∧ 0 < Ccut ∧
      ∃ L₀ : ℕ, 1 ≤ L₀ ∧ ∀ L : ℕ, L₀ ≤ L →
        ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
        entryS0 L / 32 - Klook * Real.log (1 / entryJ L) ≤ flowTime L β → flowTime L β ≤ entryS0 L →
        let j := entryJ L
        let H := Real.log (1 / j)
        let a := entryJ L / (Real.exp ((β : ℝ) * entryJ L) - 1)
        let pv (U : Finset (Fin 6 → ℤ)) (u v : Fin 6 → ℤ) (ω : Bond → Bool) :=
          (β : ℝ) * a * pivotalDist (closeAt U ω) u v /
            Real.sqrt ((clusterOff U ω u).encard : ℝ≥0∞).toReal
        ∀ (U : Finset (Fin 6 → ℤ)) (u : Fin 6 → ℤ),
          (susceptibility L β)⁻¹ *
            (∫⁻ ω, ∑' v : clusterOff U ω u, ENNReal.ofReal (Real.exp (c * pv U u v ω))
              ∂percolationMeasure L β) ≤ ENNReal.ofReal (C₁ * (1 + Real.log (zetaReal L β))) ∧
          C₁ * (1 + Real.log (zetaReal L β)) ≤ C₂ / j ∧
          (∑' v : Fin 6 → ℤ, ENNReal.ofReal (flowB L β / ((β : ℝ) * chiReal L β)) *
            ∫⁻ ω in {ω | v ∈ clusterOff U ω u ∧ cut * H < pv U u v ω},
              ENNReal.ofReal (Real.sqrt (((clusterOff U ω u).encard : ℝ≥0∞).toReal /
                zetaReal L β) * pv U u v ω) ∂percolationMeasure L β) ≤
            ENNReal.ofReal (Ccut * j ^ P))
    (h_entry_coarse_inputs_for_early_analytic_estimates :
    ∃ Cb c Cabs : ℝ, 0 < Cb ∧ 0 < c ∧ 0 < Cabs ∧
    ∀ (Klook A : ℝ) (order : ℕ), 0 ≤ Klook → 0 < A →
    ∃ Cmom : ℕ → ℝ, ∃ C Cσ : ℝ, 0 < C ∧ 0 < Cσ ∧
    ∃ L₀ : ℕ, 1 ≤ L₀ ∧ ∀ L : ℕ, L₀ ≤ L →
      EntryEarlyG Cb L ∧ EntryBoundedEnergy Cb Cabs L ∧ EntryWeakThreeHalves Cb Cabs L ∧
      EntrySigmaFourthMoment Cσ L ∧
      (∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
        Cb * entryR L ≤ flowTime L β → flowTime L β ≤ entryS0 L →
        let H := Real.log (1 / entryJ L)
        ∀ γ : ℝ≥0, (γ : ℝ≥0∞) < criticalIntensity L →
          Cb * entryR L ≤ flowTime L γ → flowTime L γ ≤ entryS0 L →
          |flowTime L β - flowTime L γ| ≤ Klook * H →
          let r := chiReal L γ / chiReal L β
          0 < flowG L β ∧ 0 < chiReal L β ∧ 0 < chiReal L γ ∧ 0 < xiSqReal L β ∧
          c * entryJ L ≤ flowLambda L γ ∧ flowLambda L γ ≤ C * entryJ L ∧
          |(xiSqReal L γ / xiSqReal L β) / r - 1| ≤ C * entryJ L * H ∧
          |flowG L γ / flowG L β - 1| ≤ C * entryJ L * H) ∧
      ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
      entryS0 L / 32 ≤ flowTime L β → flowTime L β ≤ entryS0 L →
      let j := entryJ L
      let H := Real.log (1 / j)
      let G := flowG L β
      let χ := chiReal L β
      let ξ := corrLength L β
      let ζ := zetaReal L β
      let lam := flowLambda L β
      Cb * entryR L ≤ flowTime L β - Klook * H ∧
      c ≤ G ∧ c ≤ flowV L β ∧ flowB L β ≤ Cabs ∧ 0 < ξ ∧ 0 < ζ ∧ 0 < lam ∧
      1 / 2 ≤ (β : ℝ) ∧ (β : ℝ) ≤ 3 / 2 ∧
      DifferentiableWithinAt ℝ (flowTime L) (Set.Ici 0) β ∧
      DifferentiableWithinAt ℝ (fun b => Real.log (flowG L b)) (Set.Ici 0) β ∧
      DifferentiableWithinAt ℝ (fun b => Real.log (flowV L b)) (Set.Ici 0) β ∧
      DifferentiableWithinAt ℝ (fun b => Real.log (flowS L b)) (Set.Ici 0) β ∧
      DifferentiableWithinAt ℝ (flowLambda L) (Set.Ici 0) β ∧
      |gRate L β| + |vRate L β| + |uRate L β| +
        |timeDeriv L (flowLambda L) β / lam| ≤ Cabs * j ∧
      eta1 L β + eta2 L β + (⨆ θ, markVariance L β θ) ≤ ENNReal.ofReal (Cabs * j) ∧
      lossP L β < ⊤ ∧ ((lossP L β).toReal + lossQ L β) / (G ^ 2 * χ ^ 3) ≤ Cabs * j ∧
      (∀ k : ℕ, 1 ≤ k → k ≤ order →
        volumeMoment L β k < ⊤ ∧ (volumeMoment L β k).toReal / (χ * ζ ^ (k - 1)) ≤ Cmom k ∧
        Summable (fun z => ‖latticeEuclid z‖ ^ (2 * k) * normalizedTwoPoint L β z) ∧
        Summable (fun z => ‖latticeEuclid z‖ ^ (2 * k) * sigmaLaw L β z) ∧
        twoPointMoment L β (2 * k) + sigmaMoment L β (2 * k) ≤ Cmom k * ξ ^ (2 * k) ∧
        volumeBiased L β (finLift fun A => ENNReal.ofReal (shapeSpread L β A ^ k)) ≤
          ENNReal.ofReal (Cmom k)) ∧
      j ^ (-A) ≤ χ ∧ 0 < clockScale L β ∧
      (clockScale L β)⁻¹ + ((entryJ L)⁻¹ * G * χ)⁻¹ ≤ min (j ^ A) (j ^ (20 : ℕ)) ∧
      ∀ γ : ℝ≥0, γ ≤ β → flowTime L β - Klook * H ≤ flowTime L γ →
        let r := chiReal L γ / χ
        let scale := (1 - r) / (G * r * χ)
        0 < r ∧ scale / 2 ≤ (β : ℝ) - γ ∧ (β : ℝ) - γ ≤ 2 * scale ∧
        |((β : ℝ) - γ) - scale| ≤ C * j * H * scale)
    (h_entry_coarse_early_regime_v2 :
    ∃ Cb C c : ℝ, 0 < Cb ∧ 0 < C ∧ 0 < c ∧
    ∃ L₀ : ℕ, 1 ≤ L₀ ∧
    (∀ L : ℕ, L₀ ≤ L →
      EntryEarlyG Cb L ∧ EntryBoundedEnergy Cb C L ∧ EntryWeakThreeHalves Cb C L ∧
      ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
        Cb * entryR L ≤ flowTime L β → flowTime L β ≤ entryS0 L →
        let J := fun z => ENNReal.ofReal (interaction L z)
        let τ := twoPoint L β
        let τ2 := τ ⋆ᵣ₊ τ
        let Jhat := fun θ : UnitAddTorus (Fin 6) => ∑' z, (interaction L z : ℂ) * mFourier z θ
        let d := fun θ => 1 - (Jhat θ).re
        0 < flowG L β ∧ 0 < flowV L β ∧ 0 < flowS L β ∧
        DifferentiableWithinAt ℝ (flowTime L) (Set.Ici 0) β ∧
        DifferentiableWithinAt ℝ (fun b => Real.log (flowG L b)) (Set.Ici 0) β ∧
        DifferentiableWithinAt ℝ (fun b => Real.log (flowV L b)) (Set.Ici 0) β ∧
        DifferentiableWithinAt ℝ (fun b => Real.log (flowS L b)) (Set.Ici 0) β ∧
        c * entryJ L ≤ flowLambda L β ∧ flowLambda L β ≤ C * entryJ L ∧
        |gRate L β| + |vRate L β| + |uRate L β| ≤ C * entryJ L ∧
        eta1 L β + (⨆ θ, markVariance L β θ) ≤ ENNReal.ofReal (C * entryJ L ^ 2) ∧
        eta2 L β ≤ ENNReal.ofReal (C * entryJ L ^ 2 * entryR L ^ 2) ∧
        (∀ θ, phi L β θ ≤ C / (1 + chiReal L β * d θ)) ∧
        (⨆ z, (J ⋆ᵣ₊ (τ2 ⋆ᵣ₊ τ2)) z) ≤ ENNReal.ofReal (C * entryJ L * chiReal L β)) ∧
    (∀ ε : ℝ, 0 < ε → ∃ Lε : ℕ, L₀ ≤ Lε ∧ ∀ L : ℕ, Lε ≤ L →
      ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
        Cb * entryR L ≤ flowTime L β → flowTime L β ≤ entryS0 L →
        |flowG L β - 1| + |flowV L β - 1| + |flowS L β / entryQJ L - 1| ≤ ε) ∧
    (∀ k : ℕ, 1 ≤ k → ∃ Ck : ℝ, 0 < Ck ∧ ∃ Lk : ℕ, L₀ ≤ Lk ∧ ∀ L : ℕ, Lk ≤ L →
      ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
        Cb * entryR L ≤ flowTime L β → flowTime L β ≤ entryS0 L →
        volumeMoment L β k < ⊤ ∧
        (volumeMoment L β k).toReal / (chiReal L β * zetaReal L β ^ (k - 1)) ≤ Ck) ∧
    (∀ m : ℕ, ∃ Cm : ℝ, 0 < Cm ∧ ∃ Lm : ℕ, L₀ ≤ Lm ∧ ∀ L : ℕ, Lm ≤ L →
      ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
        Cb * entryR L ≤ flowTime L β → flowTime L β ≤ entryS0 L →
        Summable (fun z => ‖latticeEuclid z‖ ^ (2 * m) * normalizedTwoPoint L β z) ∧
        twoPointMoment L β (2 * m) ≤ Cm * corrLength L β ^ (2 * m)) ∧
    (∃ Kvol Kmom : ℕ → ℝ, ∃ L₁ : ℕ, L₀ ≤ L₁ ∧ ∀ L : ℕ, L₁ ≤ L →
      ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
        Cb * entryR L ≤ flowTime L β → flowTime L β ≤ entryS0 L →
        (∀ k : ℕ, 1 ≤ k → volumeMoment L β k < ⊤ ∧
          (volumeMoment L β k).toReal / (chiReal L β * zetaReal L β ^ (k - 1)) ≤ Kvol k) ∧
        (∀ q : ℕ, Summable (fun z => ‖latticeEuclid z‖ ^ (2 * q) * normalizedTwoPoint L β z) ∧
          twoPointMoment L β (2 * q) ≤ Kmom q * corrLength L β ^ (2 * q))))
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
    (h_sigmaOff_le_interaction_mu_convolution : ∀ (L : ℕ) (hL : 1 ≤ L) (β : ℝ≥0)
    (hβ : (β : ℝ≥0∞) < criticalIntensity L) (U : Finset (Fin 6 → ℤ)) (u v : (Fin 6 → ℤ)),
    Summable (fun x : (Fin 6 → ℤ) => (∑' y : Fin 6 → ℤ, interaction L y * normalizedTwoPoint L β (x - y)) * normalizedTwoPoint L β (v - u - x)) ∧
    sigmaOff L β U u v ≤ (flowG L β)⁻¹ *
      (∑' x : (Fin 6 → ℤ), (∑' y : Fin 6 → ℤ, interaction L y * normalizedTwoPoint L β (x - y)) * normalizedTwoPoint L β (v - u - x)))
    (h_first_edge_bound : ∀ (L : ℕ) (β : ℝ≥0) (x : Fin 6 → ℤ),
    normalizedTwoPoint L β x ≤
      (if x = 0 then (chiReal L β)⁻¹ else 0) +
        (β : ℝ) * ∑' y : Fin 6 → ℤ, interaction L y * normalizedTwoPoint L β (x - y))
    (W P Klook : ℝ) (hW : 0 < W) (hP : 0 < P)
    (hKlook : 0 ≤ Klook) :
    ∃ Csrc : ℝ, 0 < Csrc ∧
    ∃ L₀ : ℕ, 1 ≤ L₀ ∧ ∀ L : ℕ, L₀ ≤ L →
      ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
      entryS0 L / 32 - Klook * Real.log (1 / entryJ L) ≤ flowTime L β → flowTime L β ≤ entryS0 L →
      let x := chiReal L β
      let v₀ := entryJ L ^ W
      let x₀ := v₀ * x
      ∃ B : ℝ → ℝ≥0, B x = β ∧ ContinuousOn B (Set.Icc x₀ x) ∧
        (∀ y ∈ Set.Icc x₀ x, B y ≤ β ∧ chiReal L (B y) = y) ∧
        let τ := fun (U : Finset (Fin 6 → ℤ)) (u v : (Fin 6 → ℤ)) y =>
          (twoPointOff L (B y) U u v).toReal
        let σ := fun (U : Finset (Fin 6 → ℤ)) (u v : (Fin 6 → ℤ)) y => sigmaOff L (B y) U u v
        let H := Real.log (1 / entryJ L)
        let a := fun U u v y => if τ U u v y = 0 then 0
          else min ((H ^ 2)⁻¹) (y * σ U u v y / τ U u v y)
        let b := fun U u v y => σ U u v y - a U u v y * τ U u v y / y
        let E := fun U u v y => Real.exp (∫ z in y..x, a U u v z / z)
        ∃ err : Finset (Fin 6 → ℤ) → (Fin 6 → ℤ) → ℝ → (Fin 6 → ℤ) → ℝ,
        let major := fun u v y => Csrc * H ^ 4 * markedKernel L (B y) (v - u)
        (∀ (U : Finset (Fin 6 → ℤ)) u y, y ∈ Set.Icc x₀ x →
          (∀ v, 0 ≤ err U u y v) ∧ scaledNorm L (B y) 2 (err U u y) ≤
            ENNReal.ofReal (Csrc * entryJ L ^ P)) ∧
        (∀ (U : Finset (Fin 6 → ℤ)) u v,
          AEMeasurable (fun y => err U u y v) (volume.restrict (Icc x₀ x))) ∧
        (∀ (U : Finset (Fin 6 → ℤ)) u v y, y ∈ Set.Icc x₀ x →
          0 ≤ b U u v y ∧ b U u v y ≤ σ U u v y ∧
          b U u v y ≤ major u v y + err U u y v ∧
          σ U u v y ≤ τ U u v y / (y * H ^ 2) + major u v y + err U u y v) := by
  obtain ⟨Cb, Cl, cl, hCb, hCl, hcl, L₀, hL₀, hmain, hclose, -, -, -⟩ :=
    h_entry_coarse_early_regime_v2
  obtain ⟨Lε, hLε₀, hLε⟩ := hclose (1 / 10) (by norm_num)
  obtain ⟨c₁, C₁, C₂, cut, Ccut, hc₁, hC₁, hC₂, hcut, hCcut, L₁, hL₁, hT1⟩ :=
    h_entry_early_window_pivotal_cut (6 * P + 45) (Klook + W) (by positivity) (by positivity)
  obtain ⟨N, hN⟩ := eventually_atTop.mp
    (tendsto_atTop.mp tendsto_log_rangeCount (32 * (Klook + W + Cb + 2)))
  obtain ⟨Nj, hNj⟩ := eventually_atTop.mp
    (Auxiliary603.tendsto_entryJ.eventually (ge_mem_nhds (show (0 : ℝ) < 1 / (Cl + 1) by positivity)))
  obtain ⟨D, hD1, hDc, hDw⟩ : ∃ D : ℝ, 1 ≤ D ∧ continuumC4 ≤ D ∧ Cl ^ 3 ≤ D :=
    ⟨max (max 1 continuumC4) (Cl ^ 3), (le_max_left _ _).trans (le_max_left _ _),
      (le_max_right _ _).trans (le_max_left _ _), le_max_right _ _⟩
  obtain ⟨C₃, hC₃, hC₃le⟩ : ∃ C₃ : ℝ, 0 < C₃ ∧ ∀ j d : ℝ, 0 ≤ j → cl * j ≤ d →
      Ccut * j ^ (6 * P + 45) ≤ C₃ * d ^ (6 * P + 45) := by
    refine ⟨Ccut * (cl⁻¹) ^ (6 * P + 45), by positivity, fun j d hj hjd => ?_⟩
    have hd : 0 ≤ d := (mul_nonneg hcl.le hj).trans hjd
    have h1 : j ≤ cl⁻¹ * d := by
      rw [← div_eq_inv_mul, le_div_iff₀ hcl]; linarith
    calc Ccut * j ^ (6 * P + 45) ≤ Ccut * (cl⁻¹ * d) ^ (6 * P + 45) :=
          mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hj h1 (by positivity)) hCcut.le
      _ = _ := by rw [Real.mul_rpow (by positivity) hd]; ring
  obtain ⟨Csrc, hCsrc, hCs1, hCs2⟩ : ∃ Csrc : ℝ, 0 < Csrc ∧ (2 * cut) ^ 2 ≤ Csrc ∧
      ∀ j d : ℝ, 0 ≤ j → 0 ≤ d → d ≤ Cl * j →
        C₃ ^ (1 / 6 : ℝ) * ((1 / 2 : ℝ)⁻¹ * (30 * D * (61 * D))) ^ (5 / 6 : ℝ) * d ^ P ≤
          Csrc * j ^ P := by
    have hD0 : 0 < D := zero_lt_one.trans_le hD1
    refine ⟨max ((2 * cut) ^ 2) (C₃ ^ (1 / 6 : ℝ) * ((1 / 2 : ℝ)⁻¹ * (30 * D * (61 * D))) ^
      (5 / 6 : ℝ) * Cl ^ P), lt_of_lt_of_le (by positivity) (le_max_left _ _), le_max_left _ _,
      fun j d hj hd0 hd => ?_⟩
    have h1 : d ^ P ≤ (Cl * j) ^ P := Real.rpow_le_rpow hd0 hd hP.le
    rw [Real.mul_rpow hCl.le hj] at h1
    calc _ ≤ C₃ ^ (1 / 6 : ℝ) * ((1 / 2 : ℝ)⁻¹ * (30 * D * (61 * D))) ^ (5 / 6 : ℝ) *
          (Cl ^ P * j ^ P) := mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = (C₃ ^ (1 / 6 : ℝ) * ((1 / 2 : ℝ)⁻¹ * (30 * D * (61 * D))) ^ (5 / 6 : ℝ) * Cl ^ P) *
          j ^ P := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg hj _)
  refine ⟨Csrc, hCsrc, max (max (max L₀ Lε) (max L₁ N)) (max Nj 1),
    (le_max_right Nj 1).trans (le_max_right _ _), ?_⟩
  intro L hLbig β hβ hlo hhi
  simp only [max_le_iff] at hLbig
  obtain ⟨⟨⟨hLL₀, hLLε⟩, hLL₁, hLN⟩, hLNj, hL1⟩ := hLbig
  intro x v₀ x₀
  have hβ' : ENNReal.ofReal (β : ℝ) < criticalIntensity L := by rwa [ENNReal.ofReal_coe_nnreal]
  have hj0 : 0 < entryJ L := entryJ_pos hL1
  have hjsmall : entryJ L ≤ 1 / (Cl + 1) := hNj L hLNj
  have hj1 : entryJ L ≤ 1 := hjsmall.trans (by rw [div_le_one (by positivity)]; linarith)
  have hClj : Cl * entryJ L ≤ 1 := by
    calc Cl * entryJ L ≤ Cl * (1 / (Cl + 1)) := by gcongr
      _ ≤ 1 := by rw [mul_one_div, div_le_one (by positivity)]; linarith
  have hH : Real.log (1 / entryJ L) = Real.log (rangeCount L) := by
    rw [entryJ, one_div, inv_inv]
  have hlogj : Real.log (entryJ L) = -Real.log (rangeCount L) := by rw [entryJ, Real.log_inv]
  have hℓ := hN L hLN
  rw [hH, entryS0_eq] at hlo
  have hlow : Cb * entryR L + 1 + W * Real.log (rangeCount L) ≤ flowTime L β := by
    rw [entryR_eq]
    exact time_arith hKlook hW hCb hℓ hlo
  have hxpos : 0 < x := chiReal_pos hβ'
  have hlogx : Real.log x = flowTime L β := rfl
  have hv0pos : 0 < entryJ L ^ W := Real.rpow_pos_of_pos hj0 W
  have hx₀pos : 0 < x₀ := mul_pos hv0pos hxpos
  have hlogx₀ : Real.log x₀ = flowTime L β - W * Real.log (rangeCount L) := by
    show Real.log (entryJ L ^ W * x) = _
    rw [Real.log_mul hv0pos.ne' hxpos.ne', Real.log_rpow hj0, hlogj, hlogx]; ring
  have hCbR0 : 0 ≤ Cb * entryR L := mul_nonneg hCb.le (zero_le_one.trans (one_le_entryR hL1))
  have hx₀gt : 1 < x₀ := by
    by_contra h
    rw [not_lt] at h
    have := Real.log_nonpos hx₀pos.le h
    linarith
  have hx₀x : x₀ ≤ chiReal L β := by
    refine mul_le_of_le_one_left hxpos.le ?_
    exact Real.rpow_le_one hj0.le hj1 hW.le
  obtain ⟨B, hBx, hBc, hB⟩ := chart hL1 hβ hx₀gt hx₀x
  refine ⟨B, hBx, hBc, fun y hy => ⟨(hB y hy).2.1, (hB y hy).2.2⟩, ?_⟩
  intro τ σ H a b E
  obtain ⟨err, herr⟩ : ∃ err : Finset Site → Site → ℝ → Site → ℝ, ∀ U u y v, err U u y v =
      max 0 (σ U u v y - τ U u v y / (y * H ^ 2) - Csrc * H ^ 4 * markedKernel L (B y) (v - u)) :=
    ⟨_, fun _ _ _ _ => rfl⟩
  refine ⟨err, ?_⟩
  intro major
  suffices hrow : ∀ (U : Finset Site) (u : Site) (y : ℝ), y ∈ Set.Icc x₀ x →
      scaledNorm L (B y) 2 (err U u y) ≤ ENNReal.ofReal (Csrc * entryJ L ^ P) ∧
      ∀ v, 0 ≤ b U u v y ∧ b U u v y ≤ σ U u v y ∧
        b U u v y ≤ major u v y + err U u y v ∧
        σ U u v y ≤ τ U u v y / (y * H ^ 2) + major u v y + err U u y v by
    refine ⟨fun U u y hy => ⟨fun v => by rw [herr]; exact le_max_left _ _, (hrow U u y hy).1⟩,
      ?_, fun U u v y hy => (hrow U u y hy).2 v⟩
    intro U u v
    have hBa : AEMeasurable B (volume.restrict (Icc x₀ x)) := hBc.aemeasurable measurableSet_Icc
    have hc : AEMeasurable (fun y => ((B y : ℝ≥0) : ℝ)) (volume.restrict (Icc x₀ x)) :=
      NNReal.continuous_coe.measurable.comp_aemeasurable hBa
    have h1 := (Auxiliary2478.meas_sigma L U u v).comp_aemeasurable hc
    have h2 := (Auxiliary2478.meas_twoPoint L U u v).comp_aemeasurable hBa
    have h3 := (Auxiliary2478.meas_marked L (v - u)).comp_aemeasurable hBa
    have hf : (fun y => err U u y v) = fun y => max 0 (σ U u v y - τ U u v y / (y * H ^ 2) -
        Csrc * H ^ 4 * markedKernel L (B y) (v - u)) := funext fun y => herr U u y v
    rw [hf]
    exact aemeasurable_const.max ((h1.sub (h2.div (aemeasurable_id.mul_const _))).sub
      (h3.const_mul _))
  intro U u y hy
  obtain ⟨-, hle, hχy⟩ := hB y hy
  have hby : (B y : ℝ≥0∞) < criticalIntensity L := (ENNReal.coe_le_coe.mpr hle).trans_lt hβ
  have hby' : ENNReal.ofReal (B y : ℝ) < criticalIntensity L := by rwa [ENNReal.ofReal_coe_nnreal]
  have hypos : 0 < y := hχy ▸ chiReal_pos hby'
  have hlogy_lo : Real.log x₀ ≤ Real.log y := Real.log_le_log hx₀pos hy.1
  have hlogy_hi : Real.log y ≤ Real.log x := Real.log_le_log hypos hy.2
  have htime : flowTime L (B y) = Real.log y := by unfold flowTime; rw [hχy]
  have hs1 : Cb * entryR L + 1 ≤ flowTime L (B y) := by
    rw [htime]; linarith
  have hs2 : flowTime L (B y) ≤ entryS0 L := by
    rw [htime]; exact hlogy_hi.trans (hlogx ▸ hhi)
  have hCbR : Cb * entryR L ≤ flowTime L (B y) := by linarith
  have hlo' : entryS0 L / 32 - (Klook + W) * Real.log (1 / entryJ L) ≤ flowTime L (B y) := by
    rw [hH, entryS0_eq, htime]
    nlinarith
  obtain ⟨hG0, hV0, hS0, -, -, -, -, hlam1, hlam2, -⟩ := (hmain L hLL₀).2.2.2 (B y) hby hCbR hs2
  have hcl' := hLε L hLLε (B y) hby hCbR hs2
  have habs : |flowG L (B y) - 1| ≤ 1 / 10 ∧ |flowV L (B y) - 1| ≤ 1 / 10 :=
    ⟨by linarith [abs_nonneg (flowG L (B y) - 1), abs_nonneg (flowV L (B y) - 1),
      abs_nonneg (flowS L (B y) / entryQJ L - 1)],
     by linarith [abs_nonneg (flowG L (B y) - 1), abs_nonneg (flowV L (B y) - 1),
      abs_nonneg (flowS L (B y) / entryQJ L - 1)]⟩
  have hGa := abs_le.mp habs.1
  have hVa := abs_le.mp habs.2
  have hhalf : 1 / 2 ≤ (B y : ℝ) := half_le_of_time hL1 hby (by linarith)
  have hb0 : 0 < (B y : ℝ) := lt_of_lt_of_le (by norm_num) hhalf
  have hnorm := row hL1 hby hCl hcl hcut hCs1 hD1 hDc hDw hC₃ hC₃le hCs2 hj0 hj1 hClj hχy rfl
    hhalf (by linarith) (by linarith) hlam1 hlam2
    ((hmain L hLL₀).2.2.1 (B y) hby hCbR hs2)
    (fun U u => (hT1 L hLL₁ (B y) hby hlo' hs2 U u).2.2)
    (fun U u v => h_sigmaOff_eq_pivotal_weight L hL1 (B y) (NNReal.coe_pos.mp hb0) hby U u v)
    (fun U u v => h_sigmaOff_le_interaction_mu_convolution L hL1 (B y) hby U u v) U u
  obtain ⟨hσ0, hnorm⟩ := hnorm
  have hfe : err U u y = fun v => max 0 (σ U u v y - τ U u v y / (y * H ^ 2) -
      Csrc * H ^ 4 * markedKernel L (B y) (v - u)) := funext fun v => herr U u y v
  refine ⟨by rw [hfe]; exact hnorm, fun v => ?_⟩
  have hypos : 0 < y := hχy ▸ chiReal_pos hby'
  have hq : 0 ≤ markedKernel L (B y) (v - u) :=
    div_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg
  have hHnn : 0 ≤ H := Real.log_nonneg (one_le_one_div hj0 hj1)
  have hm : 0 ≤ major u v y := mul_nonneg (mul_nonneg hCsrc.le (by positivity)) hq
  have herr0 : 0 ≤ err U u y v := by rw [herr]; exact le_max_left _ _
  have hσ : σ U u v y ≤ τ U u v y / (y * H ^ 2) + major u v y + err U u y v := by
    have := le_max_right 0 (σ U u v y - τ U u v y / (y * H ^ 2) -
      Csrc * H ^ 4 * markedKernel L (B y) (v - u))
    rw [← herr] at this
    show _ ≤ _ + Csrc * H ^ 4 * markedKernel L (B y) (v - u) + _
    linarith
  obtain ⟨hb, hbσ, hbr⟩ := clip hypos (show 0 ≤ τ U u v y from ENNReal.toReal_nonneg)
    (hσ0 v) (add_nonneg hm herr0) (by rw [← add_assoc]; exact hσ)
  exact ⟨hb, hbσ, hbr, hσ⟩
