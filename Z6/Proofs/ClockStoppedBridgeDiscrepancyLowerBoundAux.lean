module

public import Mathlib
public import Z6.Combinatorics.PivotalOrder
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.Defs.EntryStanding
public import Z6.Defs.Sec9
import Z6.Proofs.ClockHMassDominatesPairBridgeClosure
import Z6.Proofs.ClockHMassDominatesPairBridgeClosureAux
import Z6.Proofs.CriticalDistanceIntegralInLogTime
import Z6.Evolution.DeficitPositivityAux
import Z6.Evolution.FutureFourierMarkTransportAux
import Z6.Foundations.CovarianceSign
import Z6.Model.CriticalFinite
import Z6.Bridge.Moments

/-!
# Integration for the stopped bridge bound

Represent the positive closure by a measure on counts. Establish intensity measurability
separately for the H mass and compare the two log-time integrals on their common intensity
interval.
-/

public section

open MeasureTheory Filter
open Z6.TreeWitnesses (Site)
open scoped NNReal ENNReal BigOperators ContDiff Topology

namespace Z6
namespace Auxiliary712

private theorem count_meas (U : Finset Site) (x x' y y' : Site) :
    Measurable (fun cfg : Bond → Bool =>
      {e ∈ pivotalBonds (closeAt U cfg) x y |
        x' ∈ clusterOff U (Function.update cfg e false) x ∧
        y' ∈ clusterOff U (Function.update cfg e false) y}.ncard) := by
  apply measurable_ncard.comp
  apply Measurable.of_mem
  intro e
  apply measurableSet_setOfPred.mp
  have hu : Measurable (fun w : Bond → Bool => Function.update w e false) := by fun_prop
  have hp : MeasurableSet {w : Bond → Bool | e ∈ pivotalBonds w x y} := by
    have hm := Bridge.measurable_cluster x (measurableSet_mem y)
    exact (measurableSet_eq_fun (measurable_pi_apply e) measurable_const).inter
      (hm.inter (hm.preimage hu).compl)
  exact (hp.preimage (measurable_closeAt U)).inter
    (((Auxiliary47.measurable_clusterOff' U x (measurableSet_mem x')).preimage hu).inter
      ((Auxiliary47.measurable_clusterOff' U y (measurableSet_mem y')).preimage hu))

theorem closure_measure {L : ℕ} {β : ℝ≥0} (hβ : (β : ℝ≥0∞) < criticalIntensity L) :
    let bridges (U : Finset Site) (cfg : Bond → Bool) (x x' y y' : Site) :=
      {e ∈ pivotalBonds (closeAt U cfg) x y |
        x' ∈ clusterOff U (Function.update cfg e false) x ∧
        y' ∈ clusterOff U (Function.update cfg e false) y}
    ∃ μ : Measure ℕ, ∀ f : ℕ → ℝ≥0∞,
      clusterAverage L β (finLift fun U : Finset Site =>
        ∑ b ∈ U, ∑ c ∈ U,
          ∑' x : {x : Site // x ∉ U}, ∑' y : {y : Site // y ∉ U},
            ENNReal.ofReal (interaction L (x.val - b) * interaction L (y.val - c)) *
              (∫⁻ cfg, ∑' x' : Site, ∑' y' : Site, f (bridges U cfg x x' y y').ncard
                ∂percolationMeasure L β)) / ENNReal.ofReal (cycleUnitU L β 2) =
        ∫⁻ N, f N ∂μ := by
  intro bridges
  let P := percolationMeasure L β
  let m (U : Finset Site) (x y : Site) := Measure.sum fun x' : Site =>
    Measure.sum fun y' : Site => P.map fun cfg => (bridges U cfg x x' y y').ncard
  let M (U : Finset Site) := ∑ b ∈ U, ∑ c ∈ U,
    Measure.sum fun x : {x : Site // x ∉ U} => Measure.sum fun y : {y : Site // y ∉ U} =>
      ENNReal.ofReal (interaction L (x.val - b) * interaction L (y.val - c)) • m U x y
  refine ⟨(ENNReal.ofReal (cycleUnitU L β 2))⁻¹ • Measure.sum fun U : Finset Site =>
    P {w | cluster w 0 = (U : Set Site)} • ((U.card : ℝ≥0∞)⁻¹ • M U), fun f => ?_⟩
  have hf : Measurable f := measurable_of_countable f
  have hm (U : Finset Site) (x y : Site) :
      (∫⁻ N, f N ∂m U x y) = ∫⁻ cfg, ∑' x' : Site, ∑' y' : Site,
        f (bridges U cfg x x' y y').ncard ∂P := by
    have hme (x' y' : Site) : Measurable fun cfg => f (bridges U cfg x x' y y').ncard :=
      hf.comp (count_meas U x x' y y')
    have hs (x' : Site) : Measurable fun cfg => ∑' y', f (bridges U cfg x x' y y').ncard :=
      Measurable.tsum (hme x')
    rw [lintegral_tsum fun x' => (hs x').aemeasurable]
    unfold m
    rw [lintegral_sum_measure]
    refine tsum_congr fun x' => ?_
    rw [lintegral_tsum fun y' => (hme x' y').aemeasurable,
      lintegral_sum_measure]
    exact tsum_congr fun y' => lintegral_map hf (count_meas U x x' y y')
  rw [lintegral_smul_measure, smul_eq_mul, div_eq_mul_inv, mul_comm, clusterAverage]
  congr 1
  rw [lintegral_comp_cluster_eq_tsum hβ (fun A => finLift _ A / (A.encard : ℝ≥0∞)),
    lintegral_sum_measure]
  refine tsum_congr fun U => ?_
  simp only [finLift_coe, Set.encard_coe_eq_coe_finsetCard, ENat.toENNReal_coe,
    lintegral_smul_measure, smul_eq_mul, div_eq_mul_inv, M, lintegral_finsetSum_measure,
    lintegral_sum_measure, hm, P]
  rw [mul_comm _ (↑U.card : ℝ≥0∞)⁻¹]

private theorem measurable_expectation (L : ℕ) {f : (Bond → Bool) → ℝ≥0∞} (hf : Measurable f) :
    Measurable fun b : ℝ≥0 => ∫⁻ w, f w ∂percolationMeasure L b := by
  have hm : Measurable fun p : ℝ≥0 × (Bond → unitInterval) => Auxiliary2966.thresholds L p.1 p.2 := by
    refine measurable_pi_iff.mpr fun e => ?_
    have hp : Measurable fun b : ℝ≥0 => (percolationProfile L b e : ℝ) := by
      unfold percolationProfile
      fun_prop
    have hset : MeasurableSet {p : ℝ≥0 × (Bond → unitInterval) |
        p.2 e ≤ percolationProfile L p.1 e} :=
      measurableSet_le (α := ℝ) (measurable_subtype_coe.comp ((measurable_pi_apply e).comp measurable_snd))
        (hp.comp measurable_fst)
    convert Measurable.ite hset (measurable_const (a := true)) (measurable_const (a := false)) using 1
    funext p
    simp [Auxiliary2966.thresholds]
    exact fun p => inferInstanceAs (Decidable (p.2 e ≤ percolationProfile L p.1 e))
  convert (hf.comp hm).lintegral_prod_right' (ν := Auxiliary2966.clockLaw) using 1
  funext b
  rw [← (Auxiliary2966.thresholds_law L b).map_eq, lintegral_map hf (Auxiliary2966.thresholds_law L b).measurable]
  rfl

private theorem measurable_off (L : ℕ) (U : Finset Site) (x y : Site) :
    Measurable fun b : ℝ≥0 => offDeficit L b U 1 1 x y := by
  have hm (z : Site) := (Bridge.measurable_coe_encard.comp (Auxiliary47.measurable_clusterOff' U z)).pow_const 1
  unfold offDeficit offMoment
  simp_rw [← lintegral_indicator (Auxiliary47.measurable_off_distinct U x y)]
  exact ((measurable_expectation L (hm x)).ennreal_toReal.mul
    (measurable_expectation L (hm y)).ennreal_toReal).sub
      (measurable_expectation L (((hm x).mul (hm y)).indicator
        (Auxiliary47.measurable_off_distinct U x y))).ennreal_toReal

private theorem measurable_muH (L : ℕ) :
    ∃ g : ℝ≥0 → ℝ≥0∞, Measurable g ∧ ∀ b : ℝ≥0, (b : ℝ≥0∞) < criticalIntensity L →
      g b = clockMuH L b Set.univ := by
  refine ⟨fun b => ∑' U : Finset Site, percolationMeasure L b {w | cluster w 0 = (U : Set Site)} *
    (U.card : ℝ≥0∞)⁻¹ * ENNReal.ofReal (boundaryDeficit L b U 1 1), ?_, ?_⟩
  · apply Measurable.tsum
    intro U
    have hd : Measurable fun b => boundaryDeficit L b U 1 1 := by
      unfold boundaryDeficit
      exact Measurable.tsum fun x => Measurable.tsum fun y =>
        measurable_const.mul (measurable_off L U x y)
    have hm : Measurable fun b => percolationMeasure L b {w | cluster w 0 = (U : Set Site)} := by
      simp_rw [← lintegral_indicator_one (measurableSet_cluster_eq 0 (U : Set Site))]
      exact measurable_expectation L (measurable_const.indicator (measurableSet_cluster_eq 0 _))
    exact (hm.mul measurable_const).mul hd.ennreal_ofReal
  · intro b hb
    rw [Auxiliary710.clockMuH_univ hb]
    simp_rw [Auxiliary710.rootBracket_seedInd hb]

theorem discrepancy_eq (L : ℕ) (b : ℝ≥0) :
    clockDiscrepancyH L b = (clockH L b Set.univ).toReal - 1 := by
  simp [clockDiscrepancyH, clockHTransform, clockTest, integral_const, Measure.real]

private theorem neg_meas {L : ℕ} {a b : ℝ}
    (hsub : ∀ x ∈ Set.Ioc a b, 0 ≤ x ∧ ENNReal.ofReal x < criticalIntensity L)
    (hc : ContinuousOn (fun x => chiReal L x * (flowG L x * chiReal L x) ^ 2 *
      flowLambda L x) (Set.Ioc a b)) :
    AEMeasurable (fun x : ℝ => max 0 (-clockDiscrepancyH L x.toNNReal))
      (volume.restrict (Set.Ioc a b)) := by
  obtain ⟨g, hg, he⟩ := measurable_muH L
  have hm := (hc.aestronglyMeasurable (μ := volume) measurableSet_Ioc).aemeasurable
  have h := (((hm.inv.ennreal_ofReal.mul (hg.comp measurable_real_toNNReal).aemeasurable
    ).ennreal_toReal.sub_const 1).neg.const_sup 0)
  refine h.congr ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
  obtain ⟨hx0, hxc⟩ := hsub x hx
  simp only [discrepancy_eq, clockH, smul_apply, smul_eq_mul, cycleUnitU,
    Real.coe_toNNReal _ hx0, Function.comp_apply, he x.toNNReal hxc, Pi.neg_apply, Pi.mul_apply, Pi.inv_apply]

private theorem weighted_eq {L : ℕ} (hL : 1 ≤ L) {a b : ℝ≥0} (hab : a ≤ b)
    (hb : (b : ℝ≥0∞) < criticalIntensity L) (f : ℝ≥0 → ℝ) :
    F18.weightedTimeIntegral L (flowTime L a) (flowTime L b) f =
      ∫ x in Set.Ioc (a : ℝ) b, flowLambda L x * (flowG L x * chiReal L x) * f x.toNNReal := by
  have ha := (ENNReal.coe_le_coe.mpr hab).trans_lt hb
  have ma := Auxiliary745.coe_mem hL ha
  have mb := Auxiliary745.coe_mem hL hb
  have hm := (Auxiliary745.flowTime_strictMonoOn hL).1
  have ht : flowTime L a ≤ flowTime L b := (hm.le_iff_le ma mb).2 hab
  have he : {x : ℝ | 0 ≤ x ∧ ENNReal.ofReal x < criticalIntensity L ∧
      flowTime L x ∈ Set.Ioc (flowTime L a) (flowTime L b)} = Set.Ioc (a : ℝ) b := by
    ext x
    have hs := Auxiliary745.mem_iff (L := L) (x := x) (criticalIntensity_lt_top L hL).ne
    constructor
    · rintro ⟨h0,hc,h1,h2⟩
      have mx := hs.2 ⟨h0,hc⟩
      exact ⟨(hm.lt_iff_lt ma mx).1 h1, (hm.le_iff_le mx mb).1 h2⟩
    · intro hx
      have mx : x ∈ Set.Ico 0 (criticalIntensity L).toReal :=
        ⟨ma.1.trans hx.1.le, hx.2.trans_lt mb.2⟩
      exact ⟨(hs.1 mx).1, (hs.1 mx).2, (hm.lt_iff_lt ma mx).2 hx.1, (hm.le_iff_le mx mb).2 hx.2⟩
  unfold F18.weightedTimeIntegral
  simp only [he, Set.Ioc_eq_empty_of_le ht, Set.notMem_empty, and_false, Set.ofPred_false,
    Measure.restrict_empty, integral_zero_measure, sub_zero]
  exact setIntegral_congr_fun measurableSet_Ioc fun x _ => mul_right_comm _ _ _

theorem integrate_bound {L : ℕ} (hL : 1 ≤ L) {a b : ℝ≥0} (hab : a ≤ b)
    (hb : (b : ℝ≥0∞) < criticalIntensity L) {κ C : ℝ} (hC : 0 < C)
    (hp : ∀ v : ℝ≥0, (v : ℝ≥0∞) < criticalIntensity L → flowTime L a ≤ flowTime L v →
      flowTime L v ≤ flowTime L b →
        DifferentiableAt ℝ (fun y => Real.log (flowG L y)) (v : ℝ) ∧
        DifferentiableAt ℝ (flowLambda L) (v : ℝ) ∧ 0 < flowLambda L v ∧
        -C * flowLambda L v ^ κ ≤ clockDiscrepancyH L v)
    (hi : IntervalIntegrable (fun x => flowLambda L x ^ (1 + κ) * (flowG L x * chiReal L x))
      volume (a : ℝ) (b : ℝ))
    (hbound : F18.weightedTimeIntegral L (flowTime L a) (flowTime L b)
        (fun v => flowLambda L v ^ κ) ≤ flowLambda L a ^ κ / (10 * κ)) :
    let neg (v : ℝ≥0) := max 0 (-clockDiscrepancyH L v)
    let f (x : ℝ) := flowLambda L x * (flowG L x * chiReal L x) * neg x.toNNReal
    IntervalIntegrable f volume (a : ℝ) (b : ℝ) ∧
    F18.weightedTimeIntegral L (flowTime L a) (flowTime L b) neg ≤
      C * flowLambda L a ^ κ / (10 * κ) := by
  intro neg f
  let I := Set.Ioc (a : ℝ) b
  let g (x : ℝ) := flowLambda L x ^ (1 + κ) * (flowG L x * chiReal L x)
  have ma := Auxiliary745.coe_mem hL ((ENNReal.coe_le_coe.mpr hab).trans_lt hb)
  have mb := Auxiliary745.coe_mem hL hb
  have hm := (Auxiliary745.flowTime_strictMonoOn hL).1
  have mI : I ⊆ Set.Ico 0 (criticalIntensity L).toReal :=
    fun _ hx => ⟨ma.1.trans hx.1.le, hx.2.trans_lt mb.2⟩
  have hs (x) (hx : x ∈ I) := (Auxiliary745.mem_iff (criticalIntensity_lt_top L hL).ne).1 (mI hx)
  have hx' (x) (hx : x ∈ I) :
      DifferentiableAt ℝ (fun y => Real.log (flowG L y)) x ∧
      DifferentiableAt ℝ (flowLambda L) x ∧ 0 < flowLambda L x ∧
      -C * flowLambda L x ^ κ ≤ clockDiscrepancyH L x.toNNReal := by
    have he := Real.coe_toNNReal _ (hs x hx).1
    have h := hp x.toNNReal (hs x hx).2
    rw [he] at h
    exact h ((hm.le_iff_le ma (mI hx)).2 hx.1.le) ((hm.le_iff_le (mI hx) mb).2 hx.2)
  have hpG (x) (hx : x ∈ I) := (Auxiliary745.chi_deriv hL (hs x hx).1 (hs x hx).2).1
  have hcχ := (Auxiliary745.chi_strictMonoOn hL).2.mono mI
  have hcLam : ContinuousOn (flowLambda L) I := fun x hx =>
    (hx' x hx).2.1.continuousAt.continuousWithinAt
  have hcG : ContinuousOn (flowG L) I := by
    have hc : ContinuousOn (fun y => Real.log (flowG L y)) I := fun x hx =>
      (hx' x hx).1.continuousAt.continuousWithinAt
    exact (Real.continuous_exp.comp_continuousOn hc).congr fun x hx => (Real.exp_log (hpG x hx)).symm
  have hneg := neg_meas hs ((hcχ.mul ((hcG.mul hcχ).pow 2)).mul hcLam)
  have hfm : AEStronglyMeasurable f (volume.restrict I) :=
    ((hcLam.mul (hcG.mul hcχ)).aestronglyMeasurable measurableSet_Ioc).mul hneg.aestronglyMeasurable
  have hid (x) (hx : x ∈ I) : g x = flowLambda L x * (flowG L x * chiReal L x) *
      flowLambda L (x.toNNReal : ℝ) ^ κ := by
    unfold g
    rw [Real.coe_toNNReal _ (hs x hx).1, Real.rpow_add (hx' x hx).2.2.1, Real.rpow_one,
      mul_right_comm]
  have hfg : ∀ᵐ x ∂volume.restrict I, 0 ≤ f x ∧ f x ≤ C * g x := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
    have hl := (hx' x hx).2.2.1
    have hw := (mul_pos hl (mul_pos (hpG x hx) (chiReal_pos (hs x hx).2))).le
    refine ⟨mul_nonneg hw (le_max_left _ _), ?_⟩
    rw [hid x hx, Real.coe_toNNReal _ (hs x hx).1, mul_left_comm C]
    apply mul_le_mul_of_nonneg_left _ hw
    exact max_le (by positivity) (by linarith only [(hx' x hx).2.2.2])
  have hab' : (a : ℝ) ≤ b := hab
  have hgi : Integrable g (volume.restrict I) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hab').mp hi
  have hfi := (hgi.const_mul C).mono_nonneg hfm (hfg.mono fun _ h => h.1) (hfg.mono fun _ h => h.2)
  refine ⟨(intervalIntegrable_iff_integrableOn_Ioc_of_le hab').mpr hfi, ?_⟩
  rw [weighted_eq hL hab hb] at hbound ⊢
  calc
    _ ≤ ∫ x in I, C * g x := integral_mono_ae hfi (hgi.const_mul C) (hfg.mono fun _ h => h.2)
    _ = C * F18.weightedTimeIntegral L (flowTime L a) (flowTime L b)
        (fun v => flowLambda L v ^ κ) := by
      rw [weighted_eq hL hab hb, integral_const_mul, setIntegral_congr_fun measurableSet_Ioc hid]
    _ ≤ _ := by
      rw [weighted_eq hL hab hb, mul_div_assoc]
      exact mul_le_mul_of_nonneg_left hbound hC.le

end Auxiliary712
end Z6
