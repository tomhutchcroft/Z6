module

public import Mathlib
public import Z6.Combinatorics.PivotalMonotone
public import Z6.Combinatorics.PivotalOrder
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.Defs.EntryStanding
public import Z6.Defs.Frontier
public import Z6.Defs.Sec10
public import Z6.Defs.Sec3
public import Z6.Defs.Sec5
public import Z6.Defs.Sec6
public import Z6.Defs.Sec7
public import Z6.Foundations.SquareDiagram
public import Z6.Defs.Sec2
public import Z6.Defs.Sec9
public import Z6.External.Russo
public import Z6.Foundations.EntryParameters
import Z6.Bridge.Moments
import Z6.Evolution.DeficitPositivityAux
import all Z6.Evolution.FutureVolumeErrorNorms
import Z6.Proofs.ClockConstantBLastUnitImprovementAux
import Z6.Proofs.ClockGeneratorSeedMergerTermsAux
import Z6.Proofs.SpatialClockDiscrepancyImproperIntegralConvergesAux2

/-!
# The corrected scalar coordinate

Write the error using the time derivative and the two clock discrepancies to obtain measurability
independently of the witnesses in the forcing estimate.
-/

public section

open Filter MeasureTheory UnitAddTorus Set
open Z6.TreeWitnesses (Site)
open scoped NNReal ENNReal Topology ComplexConjugate RealInnerProductSpace

namespace Z6
namespace Auxiliary733

private theorem meas_lintegral (L : ℕ) {f : (Bond → Bool) → ℝ≥0∞} (hf : Measurable f) :
    Measurable fun β => ∫⁻ ω, f ω ∂percolationMeasure L β :=
  Auxiliary54.meas_expect L (fun _ => f) (hf.comp measurable_snd)

private theorem meas_off (L : ℕ) (F : Finset Site) (k l : ℕ) (x y : Site) :
    Measurable fun β => offDeficit L β F k l x y := by
  have hm (n : ℕ) (z : Site) :
      Measurable fun ω => ((clusterOff F ω z).encard : ℝ≥0∞) ^ n :=
    (Bridge.measurable_coe_encard.comp (Auxiliary47.measurable_clusterOff' F z)).pow_const n
  have hs : MeasurableSet {ω | clusterOff F ω x ≠ clusterOff F ω y} := by
    have e : {ω | clusterOff F ω x = clusterOff F ω y} =
        ⋂ z : Site, {ω | z ∈ clusterOff F ω x ↔ z ∈ clusterOff F ω y} := by
      ext ω
      simp only [mem_ofPred_eq, mem_iInter]
      exact Set.ext_iff
    change MeasurableSet {ω | clusterOff F ω x = clusterOff F ω y}ᶜ
    rw [e]
    exact (MeasurableSet.iInter fun z =>
      (Auxiliary47.measurable_clusterOff' F x (measurableSet_mem z)).iff
        (Auxiliary47.measurable_clusterOff' F y (measurableSet_mem z))).compl
  unfold offDeficit offMoment
  simp_rw [← lintegral_indicator hs]
  exact ((meas_lintegral L (hm k x)).ennreal_toReal.mul
    (meas_lintegral L (hm l y)).ennreal_toReal).sub
      (meas_lintegral L (((hm k x).mul (hm l y)).indicator hs)).ennreal_toReal

private theorem meas_deficit (L : ℕ) (F : Finset Site) (k l : ℕ+) (b c : Site) :
    Measurable fun β => clockDeficit L β F k l b c := by
  unfold clockDeficit F18.contactSum
  exact Measurable.tsum fun x => Measurable.tsum fun y =>
    measurable_const.mul (meas_off L F k l x y)

private theorem meas_seed (L : ℕ) (F : Finset Site) (E : Finset Bond) (b c : Site) (N : ℕ) :
    Measurable fun β => F18.seedClockMass L β F E b c N := by
  simp_rw [Auxiliary629.mass_atom]
  exact meas_lintegral L (Auxiliary629.atom_meas F E b c N)

private theorem meas_sum {α : Type} [MeasurableSpace α] (L : ℕ)
    (K : ℝ≥0 → Finset Site → Finset Bond → Site → Site → ℕ → Measure α)
    {s : Set α} (hs : MeasurableSet s)
    (hK : ∀ F E b c N, Measurable fun β => K β F E b c N s) :
    Measurable fun β => F18.seedClockSum L β (K β) s := by
  simp only [F18.seedClockSum, Measure.sum_apply _ hs, sum_apply, smul_apply, smul_eq_mul]
  exact Measurable.tsum fun F => Finset.measurable_fun_sum _ fun E _ =>
    Finset.measurable_fun_sum _ fun b _ => Finset.measurable_fun_sum _ fun c _ =>
      Measurable.tsum fun N => (meas_seed L F E b c N).mul (hK F E b c N)

private theorem meas_seedH (L : ℕ) {s : Set (Finset Site × ℕ)} (hs : MeasurableSet s) :
    Measurable fun β => clockSeedH L β s := by
  unfold clockSeedH
  refine meas_sum L (fun β F _ b c N =>
    ENNReal.ofReal (clockDeficit L β F 1 1 b c) • Measure.dirac (F, N)) hs ?_
  intro F E b c N
  exact (meas_deficit L F 1 1 b c).ennreal_ofReal.mul_const _

private theorem meas_H (L : ℕ) :
    Measurable fun β => clockMuH L β univ := by
  simp only [clockMuH, Measure.map_apply measurable_snd MeasurableSet.univ, preimage_univ]
  exact meas_seedH L MeasurableSet.univ

private theorem meas_ZH (L : ℕ) :
    Measurable fun β => clockMuZH L β univ := by
  simp only [clockMuZH, Measure.map_apply measurable_snd MeasurableSet.univ, preimage_univ,
    withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ, lintegral_countable']
  exact Measurable.tsum fun p => measurable_const.mul (meas_seedH L (measurableSet_singleton p))

private theorem meas_K (L : ℕ) :
    Measurable fun β => clockMuK L β univ := by
  unfold clockMuK
  refine meas_sum L (fun β F _ b c N =>
    ENNReal.ofReal (clockDeficit L β F 1 2 b c) • Measure.dirac N) MeasurableSet.univ ?_
  intro F E b c N
  exact (meas_deficit L F 1 2 b c).ennreal_ofReal.mul_const _

private theorem meas_zeta (L : ℕ) : Measurable (zetaReal L) := by
  have hm : Measurable (volumeSecondMoment L) :=
    meas_lintegral L ((Bridge.measurable_coe_encard.comp (Bridge.measurable_cluster 0)).pow_const 2)
  exact (hm.ennreal_toReal.comp measurable_real_toNNReal).div (Auxiliary54.meas_chi L)

private theorem meas_lambda (L : ℕ) : Measurable (flowLambda L) := by
  have hm : Measurable (spatialSecondMoment L) := by
    unfold spatialSecondMoment
    simp_rw [Bridge.tsum_cluster_eq_indicator]
    exact meas_lintegral L
      (Bridge.measurable_tsum_indicator_sqLength.comp (Bridge.measurable_cluster 0))
  have hχ := Auxiliary54.meas_chi L
  have hS : Measurable (flowS L) :=
    ((hm.ennreal_toReal.comp measurable_real_toNNReal).div hχ).div hχ
  have hV : Measurable (flowV L) := (meas_zeta L).div (hχ.pow_const 2)
  exact measurable_const.mul ((hV.pow_const 2).div (hS.pow_const 3))

private theorem meas_discrepancies (L : ℕ) :
    Measurable (clockDiscrepancyH L) ∧ Measurable (clockDiscrepancyD L) := by
  have hU : Measurable fun β => cycleUnitU L β 2 := by
    simp_rw [cycleUnitU_two]
    exact ((((Auxiliary54.meas_G L).pow_const 2).mul ((Auxiliary54.meas_chi L).pow_const 3)).mul
      (meas_lambda L)).comp NNReal.continuous_coe.measurable
  have hZ := (meas_zeta L).comp NNReal.continuous_coe.measurable
  have hH : Measurable fun β => clockHTransform L β (0 : ℝ) := by
    simp only [clockHTransform, clockTest, zero_div, sub_zero, one_pow, integral_const,
      smul_eq_mul, mul_one, Measure.real, clockH, smul_apply]
    exact (hU.inv.ennreal_ofReal.mul (meas_H L)).ennreal_toReal
  have hM : Measurable fun β => clockMTransform L β (0 : ℝ) := by
    simp only [clockMTransform, clockTest, zero_div, sub_zero, one_pow, integral_const,
      smul_eq_mul, mul_one, Measure.real, clockM, clockK, add_apply, smul_apply]
    exact ((((hU.mul hZ).inv.ennreal_ofReal).mul (meas_ZH L)).add
      (((hU.mul hZ).inv.ennreal_ofReal).mul (meas_K L))).ennreal_toReal
  exact ⟨hH.sub measurable_const,
    ((hM.sub hH).sub measurable_const).sub (hH.sub measurable_const)⟩

private theorem meas_deriv (f : ℝ → ℝ) :
    Measurable fun β : ℝ≥0 => derivWithin f (Ici 0) β := by
  apply ((measurable_deriv f).comp NNReal.continuous_coe.measurable).measurable_of_countable_ne
  refine (Set.countable_singleton (0 : ℝ≥0)).mono fun β h => ?_
  by_contra hne
  have hp : 0 < β := pos_of_ne_zero hne
  exact h (derivWithin_of_mem_nhds (Ici_mem_nhds (NNReal.coe_pos.mpr hp))).symm

private theorem meas_error (L : ℕ) (Q : ℝ → ℝ) :
    Measurable fun β : ℝ≥0 => timeDeriv L Q β -
      (-2 * flowLambda L β * clockDiscrepancyH L β -
        6 * flowLambda L β * clockDiscrepancyD L β) := by
  have hm := (meas_lambda L).comp NNReal.continuous_coe.measurable
  obtain ⟨hH, hD⟩ := meas_discrepancies L
  exact ((meas_deriv Q).div (meas_deriv (flowTime L))).sub
    (((measurable_const.mul hm).mul hH).sub ((measurable_const.mul hm).mul hD))

private theorem corrected_deriv {L : ℕ} {x F : ℝ}
    (hx : 0 < x) (hxC : ENNReal.ofReal x < criticalIntensity L) (hG : 0 < flowG L x)
    (hdG : DifferentiableAt ℝ (fun b => Real.log (flowG L b)) x)
    (hdV : DifferentiableAt ℝ (fun b => Real.log (flowV L b)) x)
    (hdv : DifferentiableWithinAt ℝ (vRate L) (Ici 0) x)
    (he : timeDeriv L (vRate L) x + (1 + gRate L x + vRate L x / 3) * vRate L x =
      F - 3 * gRate L x) :
    let Q : ℝ → ℝ := fun b => 2 * Real.log (flowB L b) + vRate L b
    DifferentiableWithinAt ℝ Q (Ici 0) x ∧
    timeDeriv L Q x = F - 5 * gRate L x - gRate L x * vRate L x - vRate L x ^ 2 / 3 := by
  intro Q
  have hB := (Auxiliary755.differentiableAt_logB hx hxC hG).differentiableWithinAt (s := Ici 0)
  refine ⟨(hB.const_mul 2).add hdv, ?_⟩
  have hlog : timeDeriv L (fun b => Real.log (flowB L b)) x =
      vRate L x / 2 - gRate L x := Auxiliary755.timeDeriv_logB hx hxC hG hdG hdV
  have hadd : timeDeriv L Q x =
      2 * timeDeriv L (fun b => Real.log (flowB L b)) x + timeDeriv L (vRate L) x := by
    unfold Q timeDeriv
    rw [derivWithin_fun_add (hB.const_mul 2) hdv, derivWithin_const_mul 2 hB,
      add_div, mul_div_assoc]
  rw [hadd, hlog]
  linarith only [he]

private theorem error_bound {g v u lam C A c rv : ℝ}
    (hv : |rv| ≤ C * lam ^ (1 + c))
    (hr : |g| + |v| + |u| ≤ A * lam) :
    |rv - g * v - v ^ 2 / 3| ≤ C * lam ^ (1 + c) + A ^ 2 * lam ^ 2 := by
  have h : |g| + |v| ≤ A * lam := (le_add_of_nonneg_right (abs_nonneg u)).trans hr
  have hs := pow_le_pow_left₀ (add_nonneg (abs_nonneg g) (abs_nonneg v)) h 2
  have hq : |g * v| + |v ^ 2 / 3| ≤ A ^ 2 * lam ^ 2 := by
    rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ v ^ 2 / 3)]
    rw [mul_pow] at hs
    have hp := mul_nonneg (abs_nonneg g) (abs_nonneg v)
    nlinarith only [hs, hp, sq_abs v, sq_nonneg |g|, sq_nonneg v]
  refine (abs_sub _ _).trans ?_
  linarith only [hv, hq, abs_sub rv (g * v)]

private theorem integrated_error {L : ℕ} (hL : 1 ≤ L) {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t)
    (ht : ENNReal.ofReal t < criticalIntensity L)
    {r : ℝ≥0 → ℝ} (hm : Measurable r) {A C c : ℝ} (hC : 0 < C) (hc : 0 < c)
    (hpoint : ∀ b ∈ Icc s t, 0 < flowLambda L b ∧
      |r b.toNNReal| ≤ C * flowLambda L b ^ (1 + c) + A ^ 2 * flowLambda L b ^ 2)
    (hpow : ∀ ε : ℝ, 0 < ε →
      IntervalIntegrable (fun b => flowLambda L b ^ (1 + ε) * (flowG L b * chiReal L b))
        volume s t ∧
      F18.weightedTimeIntegral L (flowTime L s) (flowTime L t)
        (fun b => flowLambda L b ^ ε) ≤ flowLambda L s ^ ε / (10 * ε)) :
    IntervalIntegrable (fun b : ℝ => |r b.toNNReal| * (flowG L b * chiReal L b)) volume s t ∧
    (∫ b in s..t, |r b.toNNReal| * (flowG L b * chiReal L b)) ≤
      (C / (10 * c) + A ^ 2 / 10) * (flowLambda L s ^ c + flowLambda L s) := by
  let f (ε b : ℝ) := flowLambda L b ^ (1 + ε) * (flowG L b * chiReal L b)
  have hpower (ε : ℝ) (hε : 0 < ε) :
      IntervalIntegrable (f ε) volume s t ∧
      (∫ b in s..t, f ε b) ≤ flowLambda L s ^ ε / (10 * ε) := by
    obtain ⟨hi, hb⟩ := hpow ε hε
    rw [Auxiliary774.wti_eq_integral hL _ hs hst ht] at hb
    refine ⟨hi, le_trans (le_of_eq (intervalIntegral.integral_congr ?_)) hb⟩
    rw [uIcc_of_le hst]
    intro b hb
    simp only [f, Real.coe_toNNReal _ (hs.trans hb.1), Real.rpow_add (hpoint b hb).1,
      Real.rpow_one]
  obtain ⟨hi, hci⟩ := hpower c hc
  obtain ⟨hj, h1i⟩ := hpower 1 zero_lt_one
  let g (b : ℝ) := |r b.toNNReal| * (flowG L b * chiReal L b)
  let u (b : ℝ) := C * f c b + A ^ 2 * f 1 b
  have hu : IntervalIntegrable u volume s t :=
    (hi.const_mul C).add (hj.const_mul (A ^ 2))
  have hbound (b : ℝ) (hb : b ∈ Icc s t) : 0 ≤ g b ∧ g b ≤ u b := by
    have hbC := (ENNReal.ofReal_le_ofReal hb.2).trans_lt ht
    have hJ := mul_pos (Auxiliary774.flowG_pos' hL (hs.trans hb.1) hbC) (chiReal_pos hbC)
    refine ⟨mul_nonneg (abs_nonneg _) hJ.le, ?_⟩
    have h2 : flowLambda L b ^ (1 + (1 : ℝ)) = flowLambda L b ^ 2 := by
      rw [Real.rpow_add (hpoint b hb).1, Real.rpow_one, sq]
    unfold u f g
    rw [h2, ← mul_assoc C, ← mul_assoc (A ^ 2), ← add_mul]
    exact mul_le_mul_of_nonneg_right (hpoint b hb).2 hJ.le
  have hgm : Measurable g :=
    (hm.comp measurable_real_toNNReal).abs.mul ((Auxiliary54.meas_G L).mul (Auxiliary54.meas_chi L))
  have hg : IntervalIntegrable g volume s t := by
    refine hu.mono_fun' hgm.aestronglyMeasurable ?_
    rw [uIoc_of_le hst]
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with b hb
    obtain ⟨h0, hle⟩ := hbound b (Ioc_subset_Icc_self hb)
    simpa only [Real.norm_eq_abs, abs_of_nonneg h0] using hle
  refine ⟨hg, (intervalIntegral.integral_mono_on hst hg hu (fun b hb => (hbound b hb).2)).trans ?_⟩
  unfold u
  rw [intervalIntegral.integral_add (hi.const_mul C) (hj.const_mul (A ^ 2)),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
  rw [Real.rpow_one, mul_one] at h1i
  refine (add_le_add (mul_le_mul_of_nonneg_left hci hC.le)
    (mul_le_mul_of_nonneg_left h1i (sq_nonneg A))).trans ?_
  have hl := (hpoint s (left_mem_Icc.mpr hst)).1
  have hlc := Real.rpow_pos_of_pos hl c
  have hcross : 0 ≤ C / (10 * c) * flowLambda L s + A ^ 2 / 10 * flowLambda L s ^ c := by
    positivity
  exact (le_add_of_nonneg_right hcross).trans_eq (by ring)

end Auxiliary733

/-- The forcing expansion supplies the exponent and the linear error, scalar evolution gives the
volume equation, the scale consequences control the quadratic terms, and the power integral bounds
both contributions. -/
theorem clock_corrected_B_derivative_and_error_of_inputs_v2
    (h_clock_scalar_forcing_expansions :
      ∀ (R : ℕ) (_hR : 2700 ≤ R) (_hReven : Even R) (Cb CopAbs : ℝ) (Cboundary δ c₀ Cvar : ℝ) (K K' : ℕ → ℝ)
    (_hδ : δ ≤ 1e-8) (_hc₀ : 0 < c₀) (_hc₀₁ : c₀ ≤ 1) (rowLoss rowDecay rowWindow rowPower rowWidth : ℝ),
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
      ∃ rg rv : ℝ≥0 → ℝ,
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
          F_V + 15 * lam + 12 * lam * h + 6 * lam * d = 5 * rg β + rv β ∧
          |rg β| + |rv β| ≤ C * lam ^ (1 + c)))
    (h_scalar_evolution :
      ∀ (L : ℕ) (_hL : 1 ≤ L) (β : ℝ≥0) (_hβ0 : 0 < β)
    (_hβ : (β : ℝ≥0∞) < criticalIntensity L),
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
    (h_clock_stopped_scale_consequences :
      ∀ (δ M_B c₀ : ℝ) (K K' : ℕ → ℝ) (_hc₀ : 0 < c₀) (_hc₀₁ : c₀ ≤ 1),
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
      ∀ (δ M_B c₀ : ℝ) (K K' : ℕ → ℝ) (_hc₀ : 0 < c₀) (_hc₀₁ : c₀ ≤ 1),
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
    (R : ℕ) (hR : 2700 ≤ R) (hReven : Even R) (Cb CopAbs : ℝ) (Cboundary δ c₀ Cvar : ℝ) (K K' : ℕ → ℝ)
    (hδ : δ ≤ 1e-8) (hc₀ : 0 < c₀) (hc₀₁ : c₀ ≤ 1) (rowLoss rowDecay rowWindow rowPower rowWidth : ℝ) :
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
      ∃ rB : ℝ≥0 → ℝ,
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
          let Q : ℝ → ℝ := fun b => 2 * Real.log (flowB L b) + vRate L b
          0 < flowB L β ∧ DifferentiableWithinAt ℝ (flowTime L) (Set.Ici 0) β ∧
          0 < derivWithin (flowTime L) (Set.Ici 0) β ∧
          DifferentiableWithinAt ℝ Q (Set.Ici 0) β ∧
          timeDeriv L Q β = F_V - 5 * gRate L β - gRate L β * vRate L β - vRate L β ^ 2 / 3 ∧
          timeDeriv L Q β = -2 * lam * h - 6 * lam * d + rB β) ∧
      (∀ βs βt : ℝ≥0, βs ≤ βt → (βt : ℝ≥0∞) < criticalIntensity L →
        entryS0 L ≤ flowTime L βs → flowTime L βt ≤ T →
        IntervalIntegrable (fun b : ℝ => |rB b.toNNReal| * (flowG L b * chiReal L b))
          volume (βs : ℝ) (βt : ℝ) ∧
        (∫ b in (βs : ℝ)..(βt : ℝ), |rB b.toNNReal| * (flowG L b * chiReal L b)) ≤
          C * (flowLambda L βs ^ c + flowLambda L βs)) := by
  intro M_B
  obtain ⟨τ₀, hτ₀, hτ⟩ := h_clock_scalar_forcing_expansions R hR hReven Cb CopAbs
    Cboundary δ c₀ Cvar K K' hδ hc₀ hc₀₁ rowLoss rowDecay rowWindow rowPower rowWidth M_B
  refine ⟨τ₀, hτ₀, ?_⟩
  intro τe hτe hτle γ ce Ce hγ hce hCe
  obtain ⟨c, hc, hlate⟩ := hτ τe hτe hτle γ ce Ce hγ hce hCe
  refine ⟨c, hc, ?_⟩
  intro Klook profileOrder rowContactOrder rowMomentOrder rowTailOrder Re ae rowRadius
    rowThreshold rowCut CI Cweak Cop Cprofile Cmark Cform rowCutConst rowPairConst
    rowTailConst rowPivotalConst rowSourceConst rowTraceConst rowSplitConst rowEnvelopeConst hpo
  obtain ⟨C, hC, L₁, hL₁, hforce⟩ := hlate Klook profileOrder rowContactOrder rowMomentOrder
    rowTailOrder Re ae rowRadius rowThreshold rowCut CI Cweak Cop Cprofile Cmark Cform
    rowCutConst rowPairConst rowTailConst rowPivotalConst rowSourceConst rowTraceConst
    rowSplitConst rowEnvelopeConst hpo
  obtain ⟨A, _, _, _, hscale⟩ := h_clock_stopped_scale_consequences δ M_B c₀ K K' hc₀ hc₀₁
  obtain ⟨_, _, L₂, hsc⟩ := hscale 0
  obtain ⟨L₃, hpow⟩ := h_clock_stopped_coupling_power_integral δ M_B c₀ K K' hc₀ hc₀₁
  refine ⟨C / (10 * c) + A ^ 2 / 10, by positivity, max L₁ (max L₂ L₃),
    hL₁.trans (le_max_left _ _), ?_⟩
  intro L hL₀ T hE hVar hRank hStop
  obtain ⟨hl₁, hl₂, hl₃⟩ := (show L₁ ≤ L ∧ L₂ ≤ L ∧ L₃ ≤ L by
    simpa only [max_le_iff] using hL₀)
  have hL := hL₁.trans hl₁
  obtain ⟨rg, rv, hf⟩ := hforce L hl₁ T hE hVar hRank hStop
  specialize hsc L hl₂ T hE.1 hStop
  specialize hpow L hl₃ T hE.1 hStop
  let Q (b : ℝ) := 2 * Real.log (flowB L b) + vRate L b
  let rB (β : ℝ≥0) := timeDeriv L Q β -
    (-2 * flowLambda L β * clockDiscrepancyH L β - 6 * flowLambda L β * clockDiscrepancyD L β)
  have hpos (β : ℝ≥0) (hs : entryS0 L ≤ flowTime L β) : 0 < (β : ℝ) :=
    Auxiliary755.pos_of_flowTime_pos β.2 ((sq_pos_of_pos (zero_lt_one.trans_le (one_le_entryR hL))).trans_le hs)
  have hQ (β : ℝ≥0) (hβ : (β : ℝ≥0∞) < criticalIntensity L)
      (hs : entryS0 L ≤ flowTime L β) (ht : flowTime L β ≤ T) :=
    Auxiliary733.corrected_deriv (L := L) (hpos β hs) (by rwa [ENNReal.ofReal_coe_nnreal])
      (hf β hβ hs ht).2.2.1 (hsc β hβ hs ht).1 (hsc β hβ hs ht).2.1
      (h_scalar_evolution L hL β (NNReal.coe_pos.mp (hpos β hs)) hβ).1.2.2.1
      (h_scalar_evolution L hL β (NNReal.coe_pos.mp (hpos β hs)) hβ).1.2.2.2
  refine ⟨rB, ?_, ?_⟩
  · intro β hβ hs ht m₂ F_V lam h d
    obtain ⟨hm, hmp, hG, hχ, hl, hdG, hdm, hd₂, -⟩ := hf β hβ hs ht
    have hβ' : ENNReal.ofReal (β : ℝ) < criticalIntensity L := by
      rwa [ENNReal.ofReal_coe_nnreal]
    have hdt : 0 < derivWithin (flowTime L) (Ici 0) β := by
      exact (mul_pos hG hχ).trans_eq (derivWithin_flowTime β.2 hβ').symm
    refine ⟨hm, hmp, hG, hχ, hl, hdG, hdm, hd₂, Auxiliary755.flowB_pos hβ' hG,
      differentiableWithinAt_of_derivWithin_ne_zero hdt.ne', hdt,
      (hQ β hβ hs ht).1, (hQ β hβ hs ht).2, ?_⟩
    exact (add_sub_cancel _ _).symm
  · intro βs βt hst hcrit hs ht
    have htC : ENNReal.ofReal (βt : ℝ) < criticalIntensity L := by
      rwa [ENNReal.ofReal_coe_nnreal]
    refine Auxiliary733.integrated_error (r := rB) hL βs.2 hst htC (Auxiliary733.meas_error L Q) hC hc ?_
      (fun ε hε => hpow ε hε βs βt hst hcrit hs ht)
    intro b hb
    have hb0 := βs.2.trans hb.1
    have hbC := (ENNReal.ofReal_le_ofReal hb.2).trans_lt htC
    have hbs := hs.trans (Auxiliary774.flowTime_le_of_le hL βs.2 hb.1 hbC)
    have hbt := (Auxiliary774.flowTime_le_of_le hL hb0 hb.2 htC).trans ht
    have he := Real.coe_toNNReal b hb0
    rw [← he] at hbs hbt
    obtain ⟨-, -, -, -, hl, -, -, -, -, hF, -, hr⟩ := hf b.toNNReal hbC hbs hbt
    obtain ⟨-, -, -, -, -, -, -, hrate, -⟩ := hsc b.toNNReal hbC hbs hbt
    have heq := (hQ b.toNNReal hbC hbs hbt).2
    have hrB : rB b.toNNReal = rv b.toNNReal - gRate L b.toNNReal * vRate L b.toNNReal -
        vRate L b.toNNReal ^ 2 / 3 := by
      unfold rB Q
      rw [heq, hF]
      ring
    have hrv := (le_add_of_nonneg_left (abs_nonneg (rg b.toNNReal))).trans hr
    have hbound := Auxiliary733.error_bound hrv hrate
    rw [hrB, he]
    rw [he] at hl hbound
    exact ⟨hl, hbound⟩

end Z6

end
