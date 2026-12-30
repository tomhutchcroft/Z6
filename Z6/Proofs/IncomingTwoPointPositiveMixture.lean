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
import Z6.Proofs.CriticalDistanceIntegralInLogTime
import Z6.Proofs.SmoothedPivotalGoodPartBound
import Z6.Proofs.SmoothedPivotalGoodPartBoundAux2
import Z6.Proofs.LargeContactLowFrequencyCap
import all Z6.Evolution.FutureVolumeErrorNorms

/-!
# Incoming positive mixture

Variation of constants supplies the integrable propagated source. Take its excess over the
propagated good majorant to avoid any measurability assumption on the error in the clipped bound.
Using that bound at P + 3W pays for the worst rescaling from the stopped window.
-/

public section

open MeasureTheory UnitAddTorus Filter
open scoped NNReal ENNReal Topology ComplexConjugate

namespace Z6
namespace Auxiliary350
open Set

abbrev Site := Fin 6 → ℤ

theorem marked_integrable {L : ℕ} {β : ℝ≥0} (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    {a x : ℝ} (hax : a ≤ x) {B : ℝ → ℝ≥0} (hc : ContinuousOn B (Icc a x))
    (hb : ∀ y ∈ Icc a x, B y ≤ β) (z : Site) :
    IntervalIntegrable (fun y => markedKernel L (B y) z) volume a x := by
  have hm : Measurable fun b => volumeMarkedTwoPoint L b z := by
    simp only [volumeMarkedTwoPoint, ← lintegral_indicator (measurableSet_mem_cluster z)]
    apply Auxiliary54.meas_expect L (fun _ => _)
    exact (measurable_encard_cluster.indicator (measurableSet_mem_cluster z)).comp measurable_snd
  have hn : Measurable fun b => volumeMoment L b 2 :=
    Auxiliary54.meas_expect L (fun _ ω => ((cluster ω 0).encard : ℝ≥0∞) ^ 2)
      ((measurable_encard_cluster.pow_const 2).comp measurable_snd)
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hax]
  have hB := (hc.mono Ioc_subset_Icc_self).aemeasurable (μ := volume) measurableSet_Ioc
  refine (integrable_const (1 : ℝ)).mono'
    ((hm.ennreal_toReal.div hn.ennreal_toReal).comp_aemeasurable hB).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with y hy
  rw [Real.norm_of_nonneg (show 0 ≤ markedKernel L (B y) z from
    div_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)]
  exact Auxiliary426.marked_le_one ((ENNReal.coe_le_coe.mpr (hb y (Ioc_subset_Icc_self hy))).trans_lt hβ) z

theorem excess_integrable {a x D : ℝ} {g b q : ℝ → ℝ}
    (hg : IntervalIntegrable g volume a x)
    (hb : IntervalIntegrable (fun y => Real.exp (∫ z in y..x, g z) * b y) volume a x)
    (hq : IntervalIntegrable q volume a x) :
    IntervalIntegrable (fun y => Real.exp (∫ z in y..x, g z) * max (b y - D * q y) 0)
      volume a x := by
  have hi : IntegrableOn g (uIcc a x) volume :=
    (integrableOn_Icc_iff_integrableOn_Ioc (by finiteness)).mpr hg.def'
  have he := (intervalIntegral.continuousOn_primitive_interval_left hi).rexp
  have hf := hb.sub ((hq.const_mul D).continuousOn_mul he)
  simp_rw [mul_max_of_nonneg _ _ (Real.exp_pos _).le, mul_sub, mul_zero]
  exact ⟨hf.1.pos_part, hf.2.pos_part⟩

/-- Push the logarithmic density forward by division by the endpoint. -/
theorem mixture {x v D : ℝ} (hx : 0 < x) (hv : 0 < v) (hv1 : v ≤ 1) (hD : 0 ≤ D) :
    ∃ μ : Measure ℝ, μ (Icc v 1)ᶜ = 0 ∧ μ (Icc v 1) ≤ ENNReal.ofReal (D * Real.log (1 / v)) ∧
      ∀ q : ℝ → ℝ, IntervalIntegrable q volume (v * x) x →
        Integrable (fun t => t * q (t * x)) μ ∧
        (∫ t, t * q (t * x) ∂μ) = x⁻¹ * ∫ y in v*x..x, D * q y := by
  let ν := volume.restrict (Ioc (v * x) x)
  let ρ := fun y : ℝ => ENNReal.ofReal (D * y⁻¹)
  have hρ : Measurable ρ := (measurable_const.mul measurable_id.inv).ennreal_ofReal
  have hfin : ∀ᵐ y ∂ν, ρ y < ⊤ := Eventually.of_forall fun _ => ENNReal.ofReal_lt_top
  have hmap : MeasurableEmbedding (fun y : ℝ => y / x) :=
    (measurable_id.div_const x).measurableEmbedding (fun a b h => (div_left_inj₀ hx.ne').mp h)
  have hl : v * x ≤ x := mul_le_of_le_one_left hx.le hv1
  have ha : 0 < v * x := mul_pos hv hx
  have hpos : ∀ᵐ y ∂ν, 0 < y := (ae_restrict_mem measurableSet_Ioc).mono fun _ hy => ha.trans hy.1
  refine ⟨(ν.withDensity ρ).map (fun y => y / x), ?_, ?_, ?_⟩
  · rw [Measure.map_apply hmap.measurable measurableSet_Icc.compl]
    apply withDensity_absolutelyContinuous
    rw [Measure.restrict_apply (measurableSet_Icc.compl.preimage hmap.measurable)]
    convert measure_empty (μ := (volume : Measure ℝ)) using 2
    exact eq_empty_of_forall_notMem fun y h => h.1
      ⟨(le_div_iff₀ hx).mpr h.2.1.le, (div_le_one hx).mpr h.2.2⟩
  · refine (measure_mono (subset_univ _)).trans ?_
    rw [Measure.map_apply hmap.measurable MeasurableSet.univ, preimage_univ,
      withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    have hi : Integrable (fun y : ℝ => D * y⁻¹) ν := by
      apply (intervalIntegrable_iff_integrableOn_Ioc_of_le hl).mp
      apply ContinuousOn.intervalIntegrable
      rw [uIcc_of_le hl]
      exact continuousOn_const.mul (continuousOn_id.inv₀ fun _ hy => (ha.trans_le hy.1).ne')
    change (∫⁻ y, ENNReal.ofReal (D * y⁻¹) ∂ν) ≤ _
    rw [← ofReal_integral_eq_lintegral_ofReal hi
      (hpos.mono fun _ hy => mul_nonneg hD (inv_nonneg.mpr hy.le))]
    unfold ν
    rw [← intervalIntegral.integral_of_le hl, intervalIntegral.integral_const_mul,
      integral_inv_of_pos ha hx, show x / (v * x) = 1 / v by field_simp]
  · intro q hq
    have he : (fun y => (ρ y).toReal • (y / x * q (y / x * x))) =ᵐ[ν]
        (fun y => x⁻¹ * (D * q y)) := by
      filter_upwards [hpos] with y hy
      simp only [ρ, ENNReal.toReal_ofReal (mul_nonneg hD (inv_nonneg.mpr hy.le)),
        smul_eq_mul, div_mul_cancel₀ _ hx.ne']
      field_simp
    rw [hmap.integrable_map_iff, integrable_withDensity_iff_integrable_smul' hρ hfin,
      hmap.integral_map, integral_withDensity_eq_integral_toReal_smul hρ hfin,
      integral_congr_ae he, integral_const_mul, intervalIntegral.integral_of_le hl]
    exact ⟨(((intervalIntegrable_iff_integrableOn_Ioc_of_le hl).mp hq).integrable.const_mul D
      |>.const_mul x⁻¹).congr he.symm, rfl⟩

theorem norm_sq (f : Site → ℝ) :
    eLpNorm f 2 Measure.count ^ 2 = ∑' z, ‖f z‖ₑ ^ 2 := by
  have h := eLpNorm_nnreal_pow_eq_lintegral (μ := Measure.count) (p := (2 : ℝ≥0))
    (by norm_num) (measurable_of_countable f).aestronglyMeasurable
  simpa only [ENNReal.coe_ofNat, NNReal.coe_ofNat, ENNReal.rpow_two, lintegral_count] using h

theorem norm_integral {μ : Measure ℝ} {f : ℝ → Site → ℝ} {R : ℝ≥0∞}
    (hi : ∀ z, Integrable (fun y => f y z) μ)
    (hb : ∀ᵐ y ∂μ, eLpNorm (f y) 2 Measure.count ≤ R) :
    eLpNorm (fun z => ∫ y, f y z ∂μ) 2 Measure.count ≤ μ univ * R := by
  have hm (z : Site) : AEMeasurable (fun y => ‖f y z‖ₑ) μ :=
    (hi z).aestronglyMeasurable.eNorm
  have hcs (z : Site) : ‖∫ y, f y z ∂μ‖ₑ ^ 2 ≤ μ univ * ∫⁻ y, ‖f y z‖ₑ ^ 2 ∂μ := by
    refine (ENNReal.pow_le_pow_left (eNorm_integral_le_lintegral_eNorm _)).trans ?_
    simpa using Auxiliary426.cs_two μ (f := fun _ => 1) aemeasurable_const (hm z)
  apply (ENNReal.rpow_le_rpow_iff (by norm_num : (0 : ℝ) < 2)).mp
  rw [ENNReal.rpow_two, ENNReal.rpow_two, norm_sq]
  refine (tsum_le_tsum hcs).trans ?_
  rw [ENNReal.tsum_mul_left, ← lintegral_tsum (f := fun z y => ‖f y z‖ₑ ^ 2)
    (fun z => (hm z).pow_const 2)]
  have hle : (∫⁻ y, ∑' z, ‖f y z‖ₑ ^ 2 ∂μ) ≤ ∫⁻ _y, R ^ 2 ∂μ := by
    apply lintegral_mono_ae
    filter_upwards [hb] with y hy
    rw [← norm_sq]
    exact ENNReal.pow_le_pow_left hy
  refine (mul_le_mul_right hle _).trans_eq ?_
  rw [lintegral_const, mul_pow, sq (μ univ)]
  ac_rfl

theorem scaled_two (L : ℕ) (β : ℝ≥0) (f : Site → ℝ) :
    scaledNorm L β 2 f = ENNReal.ofReal (corrLength L β ^ 3) * eLpNorm f 2 Measure.count := by
  unfold scaledNorm
  rw [show (6 * (1 - (2 : ℝ≥0∞).toReal⁻¹)) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]

theorem scaled_integral {L : ℕ} {β : ℝ≥0} {a x : ℝ} (ha : 0 ≤ a) (hx : 0 < x) (hax : a ≤ x)
    {f : ℝ → Site → ℝ} {R : ℝ≥0∞} (hi : ∀ z, IntervalIntegrable (fun y => f y z) volume a x)
    (hb : ∀ y ∈ Icc a x, scaledNorm L β 2 (f y) ≤ R) :
    scaledNorm L β 2 (fun z => x⁻¹ * ∫ y in a..x, f y z) ≤ R := by
  let μ := volume.restrict (Ioc a x)
  let c := corrLength L β ^ 3
  have hc : 0 ≤ c := pow_nonneg (Real.sqrt_nonneg _) _
  have h (g : Site → ℝ) : scaledNorm L β 2 g = eLpNorm (c • g) 2 Measure.count := by
    rw [scaled_two, eLpNorm_const_smul, ← ofReal_norm, Real.norm_of_nonneg hc]
  have hn : eLpNorm (fun z => ∫ y, c * f y z ∂μ) 2 Measure.count ≤ μ univ * R := by
    apply norm_integral (f := fun y => c • f y)
    · exact fun z => ((intervalIntegrable_iff_integrableOn_Ioc_of_le hax).mp (hi z)).integrable.const_mul c
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with y hy
      rw [← h]
      exact hb y (Ioc_subset_Icc_self hy)
  rw [h, show c • (fun z => x⁻¹ * ∫ y in a..x, f y z) =
      x⁻¹ • (fun z => ∫ y, c * f y z ∂μ) by
        funext z
        simp only [Pi.smul_apply, smul_eq_mul, integral_const_mul, intervalIntegral.integral_of_le hax]
        exact mul_left_comm _ _ _,
    eLpNorm_const_smul, ← ofReal_norm, Real.norm_of_nonneg (inv_nonneg.mpr hx.le)]
  have hm : μ univ ≤ ENNReal.ofReal x := by
    simp only [μ, Measure.restrict_apply_univ, Real.volume_Ioc]
    exact ENNReal.ofReal_le_ofReal (sub_le_self _ ha)
  refine (mul_le_mul_right (hn.trans (mul_le_mul_left hm R)) _).trans_eq ?_
  rw [← mul_assoc, ← ENNReal.ofReal_mul (inv_nonneg.mpr hx.le), inv_mul_cancel₀ hx.ne',
    ENNReal.ofReal_one, one_mul]

theorem scaled_mono {L : ℕ} {β : ℝ≥0} {g f : Site → ℝ}
    (hf : ∀ z, 0 ≤ f z) (hle : ∀ z, f z ≤ g z) :
    scaledNorm L β 2 f ≤ scaledNorm L β 2 g := by
  apply mul_le_mul_right
  apply eLpNorm_mono_real (measurable_of_countable f).aestronglyMeasurable
  exact fun z => (Real.norm_of_nonneg (hf z)).le.trans (hle z)

theorem transfer {L : ℕ} {β γ : ℝ≥0} {d s A P W C : ℝ}
    (hd : 0 < d) (hd1 : d ≤ 1) (hs : 0 < s) (hsd : s ≤ 2 * d)
    (hξ : d ^ W * corrLength L β ≤ 2 * corrLength L γ)
    (hA : 0 < A) (hP : 0 < P) (hW : 0 < W)
    (hC : 16 * A * 2 ^ (P + W * 3) ≤ C)
    {g f : Site → ℝ} (hf : ∀ z, 0 ≤ f z) (hle : ∀ z, f z ≤ 2 * g z)
    (hg : scaledNorm L γ 2 g ≤ ENNReal.ofReal (A * s ^ (P + W * 3))) :
    scaledNorm L β 2 f ≤ ENNReal.ofReal (C * d ^ (P - W / 2)) := by
  let r := 2 / d ^ W
  have hr : 0 < r := by unfold r; positivity
  have hξ' : corrLength L β ≤ r * corrLength L γ := by
    unfold r
    rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity), mul_comm]
    exact hξ
  have hscl : scaledNorm L β 2 f ≤
      ENNReal.ofReal (r ^ 3 * 2) * scaledNorm L γ 2 g := by
    refine (scaled_mono (g := (2 : ℝ) • g) hf hle).trans ?_
    rw [scaled_two, scaled_two, eLpNorm_const_smul, ← ofReal_norm,
      Real.norm_of_nonneg (show (0 : ℝ) ≤ 2 by norm_num)]
    calc
      _ ≤ ENNReal.ofReal ((r * corrLength L γ) ^ 3) *
          (ENNReal.ofReal 2 * eLpNorm g 2 Measure.count) :=
        mul_le_mul_left (ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (Real.sqrt_nonneg _) hξ' _)) _
      _ = _ := by
        rw [mul_pow, ENNReal.ofReal_mul (pow_nonneg hr.le _), ENNReal.ofReal_mul (pow_nonneg hr.le _)]
        ac_rfl
  refine (hscl.trans (mul_le_mul_right hg _)).trans ?_
  rw [← ENNReal.ofReal_mul (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  have hC0 : 0 < C := lt_of_lt_of_le (by positivity) hC
  calc
    _ ≤ r ^ 3 * 2 * (A * (2 * d) ^ (P + W * 3)) := by gcongr
    _ = 16 * A * 2 ^ (P + W * 3) * d ^ P := by
      rw [Real.mul_rpow (by norm_num) hd.le, Real.rpow_add hd P,
        show d ^ (W * 3) = (d ^ W) ^ 3 by simpa using Real.rpow_mul_natCast hd.le W 3]
      unfold r
      field_simp
      ring
    _ ≤ C * d ^ (P - W / 2) := mul_le_mul hC
      (Real.rpow_le_rpow_of_exponent_ge hd hd1 (by linarith)) (by positivity) hC0.le

theorem small (Cw : ℝ) {c : ℝ} (hc : 0 < c) :
    ∃ N : ℕ, ∀ L : ℕ, N ≤ L → 1 ≤ L → ∀ d : ℝ, 0 < d → d ≤ c⁻¹ * entryJ L →
      d ≤ 1 / 4 ∧ d ≤ c ^ 2 ∧ Cw * d * Real.log (1 / d) ≤ 1 / 2 := by
  have hlog : Tendsto (fun d : ℝ => Cw * d * Real.log (1 / d)) (𝓝[>] 0) (𝓝 0) := by
    simpa only [Real.rpow_one, one_div, Real.log_inv, mul_neg, mul_zero, neg_zero,
      mul_comm, mul_left_comm, mul_assoc] using
      ((tendsto_log_mul_rpow_nhdsGT_zero (r := 1) zero_lt_one).const_mul Cw).neg
  obtain ⟨η, hη, hs⟩ := mem_nhdsGT_iff_exists_Ioc_subset.mp
    (hlog.eventually_le_const (by norm_num : (0 : ℝ) < 1 / 2))
  obtain ⟨N, hN⟩ := Auxiliary269.exists_entryJ_small hc
    (show 0 < min (1 / 4) (min (c ^ 2) η) from lt_min (by norm_num) (lt_min (sq_pos_of_pos hc) hη))
  refine ⟨N, fun L hNL hL d hd hdj => ?_⟩
  obtain ⟨h1, h2, h3⟩ := (le_min_iff.trans (and_congr_right fun _ => le_min_iff)).mp
    (hdj.trans (hN L hNL hL))
  exact ⟨h1, h2, hs ⟨hd, h3⟩⟩

theorem logs {d s : ℝ} (hd : 0 < d) (hd4 : d ≤ 1 / 4) (hs : 0 < s)
    (hlo : d ^ 2 ≤ s) (hhi : s ≤ 2 * d) :
    Real.log (1 / s) ≤ 2 * Real.log (1 / d) ∧ Real.log (1 / d) ≤ 2 * Real.log (1 / s) := by
  simp only [one_div, Real.log_inv]
  have hs2 : s ^ 2 ≤ d := calc
    _ ≤ (2 * d) ^ 2 := pow_le_pow_left₀ hs.le hhi _
    _ ≤ d := by nlinarith
  have h1 := Real.log_le_log (sq_pos_of_pos hd) hlo
  have h2 := Real.log_le_log (sq_pos_of_pos hs) hs2
  rw [Real.log_pow] at h1 h2
  norm_num at h1 h2
  constructor <;> linarith

theorem window {L : ℕ} {δ M c T W Cw : ℝ} {K K' : ℕ → ℝ}
    (hist : EntryHistory L δ M c K K' T) (hc : 0 < c) {β : ℝ≥0}
    {d x : ℝ} (hx : 0 < x) (ht : flowTime L β = Real.log x)
    (hd : 0 < d) (hd4 : d ≤ 1 / 4) (hdc : d ≤ c ^ 2) (hdj : d ≤ c⁻¹ * entryJ L)
    (he : Cw * d * Real.log (1 / d) ≤ 1 / 2)
    (hW : 0 < W)
    (hm : ∀ γ : ℝ≥0, γ ≤ β → entryS0 L ≤ flowTime L γ → d ≤ flowLambda L γ)
    (hw : ∀ γ : ℝ≥0, γ ≤ β → flowTime L β - flowTime L γ ≤ W * Real.log (1 / d) →
      flowLambda L γ ≤ 2 * d ∧
      |xiSqReal L γ / (xiSqReal L β * Real.exp (-(flowTime L β - flowTime L γ))) - 1| ≤
        Cw * d * Real.log (1 / d))
    {γ : ℝ≥0} (hγ : (γ : ℝ≥0∞) < criticalIntensity L) (hγβ : γ ≤ β)
    (hentry : entryS0 L / 2 ≤ flowTime L γ)
    (hy : d ^ W * x ≤ chiReal L γ) :
    0 < flowLambda L γ ∧ flowLambda L γ ≤ 2 * d ∧
    d ^ W * corrLength L β ≤ 2 * corrLength L γ ∧
    Real.log (1 / flowLambda L γ) ≤ 2 * Real.log (1 / d) ∧
    Real.log (1 / d) ≤ 2 * Real.log (1 / flowLambda L γ) := by
  have hv : 0 < d ^ W := Real.rpow_pos_of_pos hd _
  have hv1 : d ^ W ≤ 1 := Real.rpow_le_one hd.le (by linarith) hW.le
  have hdlog : Real.log (1 / d ^ W) = W * Real.log (1 / d) := by
    rw [one_div, one_div, Real.log_inv, Real.log_inv, Real.log_rpow hd]
    ring
  have hlag : flowTime L β - flowTime L γ ≤ W * Real.log (1 / d) := by
    rw [ht, ← hdlog, one_div, Real.log_inv, flowTime]
    have hy' := Real.log_le_log (mul_pos hv hx) hy
    rw [Real.log_mul hv.ne' hx.ne'] at hy'
    linarith
  obtain ⟨hs, hξ⟩ := hw γ hγβ hlag
  have hlo : d ^ 2 ≤ flowLambda L γ := by
    rcases le_total (entryS0 L) (flowTime L γ) with h | h
    · exact (pow_le_of_le_one hd.le (by linarith) (by decide : (2 : ℕ) ≠ 0)).trans (hm γ hγβ h)
    · have hj : c * d ≤ entryJ L := (le_inv_mul_iff₀ hc).mp hdj
      calc
        _ ≤ c ^ 2 * d := by rw [sq d]; gcongr
        _ = c * (c * d) := by ring
        _ ≤ c * entryJ L := by gcongr
        _ ≤ _ := (hist.2 γ hγ hentry h).2.1
  have hs0 := (sq_pos_of_pos hd).trans_le hlo
  refine ⟨hs0, hs, ?_, logs hd hd4 hs0 hlo hs⟩
  have hexp : d ^ W ≤ Real.exp (-(flowTime L β - flowTime L γ)) := by
    rw [← Real.exp_log hv]
    apply Real.exp_le_exp.mpr
    rw [← hdlog, one_div, Real.log_inv] at hlag
    linarith
  have hβ0 : 0 ≤ xiSqReal L β := by rw [← corrLength_sq]; positivity
  have hp : 0 < xiSqReal L β * Real.exp (-(flowTime L β - flowTime L γ)) := by
    refine lt_of_le_of_ne (mul_nonneg hβ0 (Real.exp_pos _).le) ?_
    intro hz
    rw [← hz, div_zero] at hξ
    norm_num at hξ he
    linarith
  have hhalf : 1 / 2 ≤ xiSqReal L γ /
      (xiSqReal L β * Real.exp (-(flowTime L β - flowTime L γ))) :=
    by linarith [(abs_le.mp hξ).1]
  have hkey := (le_div_iff₀ hp).mp hhalf
  have hb : 0 ≤ corrLength L β := Real.sqrt_nonneg _
  have hg : 0 ≤ corrLength L γ := Real.sqrt_nonneg _
  apply (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by decide : (2 : ℕ) ≠ 0)).mp
  rw [mul_pow, mul_pow, corrLength_sq, corrLength_sq, mul_comm ((d ^ W) ^ 2)]
  have hv2 : (d ^ W) ^ 2 ≤ d ^ W := by nlinarith
  have := mul_le_mul_of_nonneg_left (hv2.trans hexp) hβ0
  linarith [mul_nonneg hβ0 (sq_nonneg (d ^ W))]

theorem comparison {A C H J : ℝ} (hA : 0 < A) (hC : 256 * A ≤ C)
    (hH : 0 ≤ H) (hJ : J ≤ 2 * H) (hH' : H ≤ 2 * J) :
    A * J ^ 4 ≤ 16 * A * H ^ 4 ∧ 16 * A * H ^ 4 ≤ C * J ^ 4 := by
  have hJ0 : 0 ≤ J := by linarith
  constructor
  · calc
      _ ≤ A * (2 * H) ^ 4 := by gcongr
      _ = _ := by ring
  · calc
      _ ≤ 16 * A * (2 * J) ^ 4 := by gcongr
      _ = 256 * A * J ^ 4 := by ring
      _ ≤ _ := by gcongr

theorem clipped {t s y H D J q b : ℝ} (ht : 0 ≤ t) (hy : 0 < y)
    (heq : b = s - (if t = 0 then 0 else min ((H ^ 2)⁻¹) (y * s / t)) * t / y)
    (hd : D ≤ J) (hq : 0 ≤ q) :
    b ≤ J * q + max (b - D * q) 0 ∧
    s ≤ t / (y * H ^ 2) + J * q + max (b - D * q) 0 := by
  have hb : b ≤ J * q + max (b - D * q) 0 :=
    by linarith [le_max_left (b - D * q) 0, mul_le_mul_of_nonneg_right hd hq]
  refine ⟨hb, ?_⟩
  have ha : (if t = 0 then 0 else min ((H ^ 2)⁻¹) (y * s / t)) ≤ (H ^ 2)⁻¹ := by
    split
    · positivity
    · exact min_le_left _ _
  have hu := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right ha ht) hy.le
  rw [show (H ^ 2)⁻¹ * t / y = t / (y * H ^ 2) by ring] at hu
  linarith

theorem normalize {L : ℕ} {β : ℝ≥0} {x v D : ℝ} {B : ℝ → ℝ≥0} {z : Site}
    (hx : 0 < x) (hv : 0 < v) (hv1 : v ≤ 1) (hD : 0 ≤ D)
    (hend : B x = β) (hstart : chiReal L (B (v * x)) = v * x) (hχ : chiReal L β = x)
    {E b e q : ℝ → ℝ}
    (hvar : (twoPointOff L (B x) ∅ 0 z).toReal =
      E (v * x) * (twoPointOff L (B (v * x)) ∅ 0 z).toReal +
        ∫ y in v*x..x, E y * b y)
    (hb : IntervalIntegrable (fun y => E y * b y) volume (v * x) x)
    (hE : ∀ y ∈ Icc (v * x) x, 1 ≤ E y ∧ E y ≤ 2)
    (hq : IntervalIntegrable q volume (v * x) x) (hq0 : ∀ y, 0 ≤ q y)
    (he : IntervalIntegrable (fun y => E y * e y) volume (v * x) x)
    (heq : ∀ y, e y = max (b y - D * q y) 0) :
    normalizedTwoPoint L β z ≤ 2 * v * normalizedTwoPoint L (B (v * x)) z +
      (x⁻¹ * ∫ y in v*x..x, 2 * D * q y) + x⁻¹ * ∫ y in v*x..x, E y * e y := by
  have ha : v * x ≤ x := mul_le_of_le_one_left hx.le hv1
  rw [hend, Auxiliary426.twoPointOff_empty, Auxiliary426.twoPointOff_empty] at hvar
  have hi : (∫ y in v*x..x, E y * b y) ≤
      (∫ y in v*x..x, 2 * D * q y) + ∫ y in v*x..x, E y * e y := by
    rw [← intervalIntegral.integral_add (hq.const_mul (2 * D)) he]
    apply intervalIntegral.integral_mono_on ha hb ((hq.const_mul (2 * D)).add he)
    intro y hy
    have h0 : 0 ≤ E y := zero_le_one.trans (hE y hy).1
    have h1 : b y ≤ D * q y + e y := by rw [heq]; linarith [le_max_left (b y - D * q y) 0]
    linarith [mul_le_mul_of_nonneg_left h1 h0,
      mul_le_mul_of_nonneg_right (hE y hy).2 (mul_nonneg hD (hq0 y))]
  rw [normalizedTwoPoint, normalizedTwoPoint, hχ, hstart, hvar,
    show 2 * v * ((twoPoint L (B (v * x)) z).toReal / (v * x)) =
      x⁻¹ * (2 * (twoPoint L (B (v * x)) z).toReal) by field_simp,
    div_eq_inv_mul, ← mul_add, ← mul_add, add_assoc]
  exact mul_le_mul_of_nonneg_left (add_le_add
    (mul_le_mul_of_nonneg_right (hE _ (left_mem_Icc.mpr ha)).2 ENNReal.toReal_nonneg) hi)
    (inv_nonneg.mpr hx.le)

end Auxiliary350

open Auxiliary350

set_option linter.unusedVariables false in
/-- The exceptional kernel uses the integrated error majorant, and the positive mixing measure is
concentrated on the stated interval. The estimates use the early energy and Fourier inputs from (H1)
and (H2).
The contraction tolerance is fixed small before the entry constants: ∃ τe₀ precedes them, as in
the continuation. -/
theorem incoming_two_point_positive_mixture_of_inputs
    (h_deleted_two_point_positive_variation : ∀ (W : ℝ) (hW : 0 < W) (Cb CopAbs : ℝ) (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (hδ : δ ≤ 1e-8) (hc₀ : 0 < c₀)
        (hc₀1 : c₀ ≤ 1) (rowLoss rowDecay rowWindow rowPower rowWidth : ℝ),
        ∃ τe₀ > (0 : ℝ), ∀ τe : ℝ, 0 < τe → τe ≤ τe₀ →
        ∀ (Klook : ℝ) (profileOrder rowContactOrder rowMomentOrder rowTailOrder : ℕ)
          (Re ae rowRadius rowThreshold rowCut CI Cweak Cop Cprofile Cmark : ℝ) (Cform : ℕ → ℝ)
          (rowCutConst rowPairConst rowTailConst rowPivotalConst rowSourceConst rowTraceConst
            rowSplitConst rowEnvelopeConst : ℝ),
        ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → ∀ T : ℝ,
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
            (∀ (U : Finset (Fin 6 → ℤ)) u v,
              IntervalIntegrable (fun y => a U u v y / y) volume x₀ x ∧
              IntervalIntegrable (fun y => E U u v y * b U u v y) volume x₀ x ∧
              τ U u v x = E U u v x₀ * τ U u v x₀ + ∫ y in x₀..x, E U u v y * b U u v y) ∧
            (∀ (U : Finset (Fin 6 → ℤ)) u v y, y ∈ Set.Icc x₀ x → 1 ≤ E U u v y ∧ E U u v y ≤ 2))
    (h_clipped_deleted_source_bounds : ∀ (W : ℝ) (hW : 0 < W) (P : ℝ) (hP : 0 < P) (Cb CopAbs : ℝ) (δ M c₀ : ℝ) (K K' : ℕ → ℝ)
        (hδ : δ ≤ 1e-8) (hc₀ : 0 < c₀) (hc₀1 : c₀ ≤ 1) (rowLoss rowDecay rowWindow rowPower rowWidth : ℝ),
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
              σ U u v y ≤ τ U u v y / (y * H y ^ 2) + major u v y + err U u y v))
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
          σ U u v y ≤ τ U u v y / (y * H y ^ 2) + major u v y + err U u y v) ∧
        let errTot := fun (U : Finset (Fin 6 → ℤ)) u v =>
          x⁻¹ * ∫ y in x₀..x, E U u v y * err U u y v
        (∀ (U : Finset (Fin 6 → ℤ)) u,
          (∀ v, IntervalIntegrable (fun y => E U u v y * err U u y v) volume x₀ x) ∧
          scaledNorm L β 2 (errTot U u) ≤ ENNReal.ofReal (C * flowLambda L β ^ (P - W / 2))) ∧
        ∃ ϖ : Measure ℝ, ϖ (Set.Icc v₀ 1)ᶜ = 0 ∧
          ϖ (Set.Icc v₀ 1) ≤ ENNReal.ofReal (C * H x ^ 5) ∧
          ∀ z : (Fin 6 → ℤ), Integrable (fun v => v * markedKernel L (B (v * x)) z) ϖ ∧
            normalizedTwoPoint L β z ≤ 2 * v₀ * normalizedTwoPoint L (B x₀) z +
              (∫ v, v * markedKernel L (B (v * x)) z ∂ϖ) + errTot ∅ 0 z := by
  let Q := P + W * 3
  have hQ : 0 < Q := by unfold Q; positivity
  obtain ⟨t, ht, hvary⟩ := h_deleted_two_point_positive_variation W hW Cb CopAbs δ M c₀ K K'
    hδ hc₀ hc₀1 rowLoss rowDecay rowWindow rowPower rowWidth
  obtain ⟨s, hs, hclip⟩ := h_clipped_deleted_source_bounds W hW Q hQ Cb CopAbs δ M c₀ K K'
    hδ hc₀ hc₀1 rowLoss rowDecay rowWindow rowPower rowWidth
  obtain ⟨_, _, _, _, Cw, _, _, _, N, hwin⟩ :=
    h_stopped_scale_window W 1 hW.le one_pos δ M c₀ K K' hc₀ hc₀1
  obtain ⟨N₀, hsmall⟩ := small Cw hc₀
  refine ⟨min t s, lt_min ht hs, ?_⟩
  intro τe he het kl po co mo to' re ae rr rt rc ci cw cop cp cm cf c1 c2 c3 c4 c5 c6 c7 c8
  obtain ⟨N₁, hvar⟩ := hvary τe he (le_min_iff.mp het).1 kl po co mo to' re ae rr rt rc ci cw
    cop cp cm cf c1 c2 c3 c4 c5 c6 c7 c8
  obtain ⟨A, hA, N₂, hsrc⟩ := hclip τe he (le_min_iff.mp het).2 kl po co mo to' re ae rr rt rc
    ci cw cop cp cm cf c1 c2 c3 c4 c5 c6 c7 c8
  let C := max (256 * A) (max (16 * A * 2 ^ Q) (32 * A * W))
  have hCA : 256 * A ≤ C := le_max_left _ _
  have hCQ : 16 * A * 2 ^ Q ≤ C := (le_max_left _ _).trans (le_max_right _ _)
  have hCW : 32 * A * W ≤ C := (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨C, lt_of_lt_of_le (by positivity) hCA, N + N₀ + N₁ + N₂ + 1, ?_⟩
  intro L hL T hst β hβ hentry hT x v x₀
  have hL1 : 1 ≤ L := by omega
  obtain ⟨B, hxB, hcB, hiB, hvB⟩ := hvar L (by omega) T hst β hβ hentry hT
  obtain ⟨B', _, _, hiB', hsrc'⟩ := hsrc L (by omega) T hst β hβ hentry hT
  obtain ⟨e, he1, he2⟩ := hsrc'
  obtain ⟨hvariation, hE⟩ := hvB
  obtain ⟨-, -, hm, hw, -⟩ :=
    (hwin L (by omega) T hst.1).2.1 β hβ hentry hT
  obtain ⟨hhalf, hdj⟩ := Auxiliary269.lambda_le_of_stopped hL1 hst.1 hβ hentry hT
  have hβ' : ENNReal.ofReal (β : ℝ) < criticalIntensity L := by simpa using hβ
  let d := flowLambda L β
  have hx : 0 < x := chiReal_pos hβ'
  have hd : 0 < d := flowLambda_pos hL1 (by linarith only [hhalf]) hβ'
  obtain ⟨hd4, hdc, heps⟩ := hsmall L (by omega) hL1 d hd hdj
  have hd1 : d ≤ 1 := by linarith only [hd4]
  have hv : 0 < v := Real.rpow_pos_of_pos hd W
  have hv1 : v ≤ 1 := Real.rpow_le_one hd.le hd1 hW.le
  have hx₀ : 0 < x₀ := mul_pos hv hx
  have hxx : x₀ ≤ x := mul_le_of_le_one_left hx.le hv1
  have hsub (y) (hy : y ∈ Set.Icc x₀ x) : (B y : ℝ≥0∞) < criticalIntensity L :=
    (ENNReal.coe_le_coe.mpr (hiB y hy).1).trans_lt hβ
  have heq (y) (hy : y ∈ Set.Icc x₀ x) : B' y = B y := by
    have hsub' := (ENNReal.coe_le_coe.mpr (hiB' y hy).1).trans_lt hβ
    exact NNReal.coe_injective ((Auxiliary745.chi_strictMonoOn hL1).1.injOn
      (Auxiliary745.coe_mem hL1 hsub') (Auxiliary745.coe_mem hL1 (hsub y hy))
      ((hiB' y hy).2.1.trans (hiB y hy).2.1.symm))
  refine ⟨B, hxB, hcB, hiB, ?_⟩
  intro τ σ H a b E
  let Ht := Real.log (1 / d)
  have ht0 : 0 ≤ Ht := Real.log_nonneg ((one_le_div hd).mpr hd1)
  let D := 16 * A * Ht ^ 4
  have hD : 0 ≤ D := by unfold D; positivity
  have data (y) (hy : y ∈ Set.Icc x₀ x) :
      0 < flowLambda L (B y) ∧ flowLambda L (B y) ≤ 2 * d ∧
      v * corrLength L β ≤ 2 * corrLength L (B y) ∧
      A * H y ^ 4 ≤ D ∧ D ≤ C * H y ^ 4 := by
    obtain ⟨hyβ, hyχ, hys⟩ := hiB y hy
    obtain ⟨h1, h2, h3, h4, h5⟩ := window hst.1 hc₀ (β := β) hx rfl hd hd4 hdc hdj heps hW
      (fun γ hγ h => (hm γ hγ h).2.2.2)
      (fun γ hγ h => ⟨(hw γ hγ h).1, (hw γ hγ h).2.2.1⟩)
      (hsub y hy) hyβ hys (hy.1.trans_eq hyχ.symm)
    exact ⟨h1, h2, h3, comparison hA hCA ht0 h4 h5⟩
  let q := fun (z : Site) y => markedKernel L (B y) z
  have hq (z y) : 0 ≤ q z y := div_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg
  have hiq (z) : IntervalIntegrable (q z) volume x₀ x :=
    marked_integrable hβ hxx hcB (fun y hy => (hiB y hy).1) z
  let err := fun U u y z => max (b U u z y - D * q (z - u) y) 0
  have herr (U u y) (hy : y ∈ Set.Icc x₀ x) :
      scaledNorm L (B y) 2 (err U u y) ≤ ENNReal.ofReal (A * flowLambda L (B y) ^ Q) := by
    obtain ⟨hn, hnorm⟩ := he1 U u y hy
    rw [heq y hy] at hnorm
    refine (scaled_mono (fun z => le_max_right _ _) ?_).trans hnorm
    intro z
    have hb := (he2 U u z y hy).2.2.1
    simp only [heq y hy] at hb
    have hb' : b U u z y ≤ A * H y ^ 4 * q (z - u) y + e U u y z := hb
    apply max_le _ (hn z)
    exact sub_le_iff_le_add'.mpr (hb'.trans (add_le_add_left
      (mul_le_mul_of_nonneg_right (data y hy).2.2.2.1 (hq _ _)) _))
  refine ⟨err, ?_⟩
  intro major
  refine ⟨?_, ?_, ?_⟩
  · intro U u y hy
    refine ⟨fun z => le_max_right _ _, (herr U u y hy).trans (ENNReal.ofReal_le_ofReal ?_)⟩
    have hy1 : flowLambda L (B y) ≤ 1 := (data y hy).2.1.trans (by linarith only [hd4])
    exact mul_le_mul (by linarith only [hCA, hA])
      (Real.rpow_le_rpow_of_exponent_ge (data y hy).1 hy1 (by unfold Q; linarith only [hW]))
      (Real.rpow_nonneg (data y hy).1.le _) (by linarith only [hCA, hA])
  · intro U u z y hy
    have hb := he2 U u z y hy
    simp only [heq y hy] at hb
    exact ⟨hb.1, hb.2.1, clipped (t := τ U u z y) ENNReal.toReal_nonneg (hx₀.trans_le hy.1)
      rfl (data y hy).2.2.2.2 (hq _ _)⟩
  intro errTot
  have hi (U u z) : IntervalIntegrable (fun y => E U u z y * err U u y z) volume x₀ x :=
    excess_integrable (b := b U u z) (hvariation U u z).1 (hvariation U u z).2.1 (hiq (z - u))
  constructor
  · intro U u
    refine ⟨hi U u, scaled_integral (f := fun y z => E U u z y * err U u y z)
      hx₀.le hx hxx (hi U u) ?_⟩
    intro y hy
    obtain ⟨h1, h2, h3, -⟩ := data y hy
    exact transfer hd hd1 h1 h2 h3 hA hP hW hCQ
      (fun z => mul_nonneg (zero_le_one.trans (hE U u z y hy).1) (le_max_right _ _))
      (fun z => mul_le_mul_of_nonneg_right (hE U u z y hy).2 (le_max_right _ _)) (herr U u y hy)
  obtain ⟨μ, hμ, hmμ, hqμ⟩ := mixture hx hv hv1 (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hD)
  refine ⟨μ, hμ, hmμ.trans (ENNReal.ofReal_le_ofReal ?_), ?_⟩
  · have hHx : H x = Ht := by unfold H; rw [hxB]
    have hlog : Real.log (1 / v) = W * Ht := by
      change Real.log (1 / d ^ W) = W * Real.log (1 / d)
      rw [one_div, one_div, Real.log_inv, Real.log_inv, Real.log_rpow hd]
      ring
    rw [hlog, hHx]
    calc
      _ = 32 * A * W * Ht ^ 5 := by unfold D; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hCW (pow_nonneg ht0 _)
  · intro z
    obtain ⟨hz, hmix⟩ := hqμ (q z) (hiq z)
    refine ⟨hz, ?_⟩
    rw [show (∫ t, t * markedKernel L (B (t * x)) z ∂μ) = _ from hmix]
    apply normalize (E := E ∅ 0 z) (b := b ∅ 0 z) (e := fun y => err ∅ 0 y z)
      hx hv hv1 hD hxB (hiB x₀ (Set.left_mem_Icc.mpr hxx)).2.1 rfl
      (hvariation ∅ 0 z).2.2 (hvariation ∅ 0 z).2.1 (hE ∅ 0 z) (hiq z) (hq z) (hi ∅ 0 z)
    intro y
    simp only [err, sub_zero]

end Z6
