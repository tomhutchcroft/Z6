module

public import Mathlib
public import Z6.Combinatorics.PivotalOrder
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.Defs.EntryStanding
public import Z6.Defs.Sec10
public import Z6.Defs.Sec9
import Z6.Bridge.Moments
import Z6.Common.FlowRatesContinuous
import Z6.Evolution.DeficitPositivityAux
import Z6.Proofs.ClockGeneratorSeedMergerTermsAux
import Z6.Proofs.FullAttachmentOperatorTransportAux
import Z6.Proofs.SpatialClockDiscrepancyImproperIntegralConvergesAux2

/-! # Analytic estimates for the integrated spatial clock -/

public section

open Filter MeasureTheory UnitAddTorus Classical Set
open Z6.TreeWitnesses (Site)
open scoped DiscreteConvolution NNReal ENNReal Topology RealInnerProductSpace Pointwise ComplexConjugate

namespace Z6

namespace Auxiliary2969

noncomputable section

private def U : Set ℂ := Metric.ball (1 / 4 : ℂ) (1 / 4)
private def V : Set ℂ := Metric.closedBall (1 / 4 : ℂ) (1 / 4)

private theorem disk_subset : Metric.closedBall (1 / 4 : ℂ) (1 / 8) ⊆ U :=
  Metric.closedBall_subset_ball (by norm_num)

private theorem U_subset_V : U ⊆ V := Metric.ball_subset_closedBall

private theorem real_mem_V {z : ℝ} (hz : z ∈ Icc (0 : ℝ) (1 / 2)) : (z : ℂ) ∈ V := by
  rw [V, Metric.mem_closedBall, dist_eq_norm, ← Complex.ofReal_ofNat, ← Complex.ofReal_one,
    ← Complex.ofReal_div, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, abs_le]
  exact ⟨by linarith [hz.1], by linarith [hz.2]⟩

/-- Integrate a locally holomorphic family with one integrable bound. -/
private theorem analytic_integral {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {S : Set ℂ} (hS : IsOpen S) {F : ℂ → α → ℂ} {B : α → ℝ}
    (hB : Integrable B μ) (hm : ∀ z ∈ S, AEStronglyMeasurable (F z) μ)
    (ha : ∀ᵐ a ∂μ, DifferentiableOn ℂ (F · a) S ∧ ∀ z ∈ S, ‖F z a‖ ≤ B a) :
    AnalyticOnNhd ℂ (fun z => ∫ a, F z a ∂μ) S := by
  apply DifferentiableOn.analyticOnNhd _ hS
  intro z hz
  have hzS := hS.mem_nhds hz
  obtain ⟨r, hr, hrS⟩ := Metric.mem_nhds_iff.mp hzS
  let u (n : ℕ) : ℂ := 1 / ((n : ℂ) + 1)
  have hu : Tendsto u atTop (𝓝[≠] (0 : ℂ)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨tendsto_one_div_add_atTop_nhds_zero_nat, ?_⟩
    exact Eventually.of_forall fun n => by
      simpa [u] using (Nat.cast_add_one_ne_zero (R := ℂ) n)
  have huS : ∀ᶠ n in atTop, z + u n ∈ S := by
    have ht : Tendsto (fun n => z + u n) atTop (𝓝 z) := by
      simpa using tendsto_const_nhds.add (hu.mono_right nhdsWithin_le_nhds)
    exact ht.eventually hzS
  let F' (w : ℂ) (a : α) := deriv (F · a) w
  have hm' : AEStronglyMeasurable (F' z) μ := by
    apply aestronglyMeasurable_of_tendsto_ae atTop
      (f := fun n a => if z + u n ∈ S then (u n)⁻¹ • (F (z + u n) a - F z a) else 0)
    · intro n
      by_cases hn : z + u n ∈ S
      · rw [show (fun a => if z + u n ∈ S then (u n)⁻¹ • (F (z + u n) a - F z a) else 0) =
          (u n)⁻¹ • (F (z + u n) - F z) from funext fun a => by simp [hn]]
        exact ((hm _ hn).sub (hm z hz)).const_smul ((u n)⁻¹)
      · simp [hn, aestronglyMeasurable_const]
    · filter_upwards [ha] with a h
      exact (((h.1 z hz).differentiableAt hzS).hasDerivAt.tendsto_slope_zero.comp hu).congr'
        (huS.mono fun n hn => by simp [hn])
  have hball : ∀ w ∈ Metric.ball z (r / 2), Metric.closedBall w (r / 2) ⊆ S := by
    intro w hw
    exact (Metric.closedBall_subset_ball' (by linarith [Metric.mem_ball.mp hw])).trans hrS
  have hb : ∀ᵐ a ∂μ, ∀ w ∈ Metric.ball z (r / 2), ‖F' w a‖ ≤ B a / (r / 2) := by
    filter_upwards [ha] with a h w hw
    exact Complex.norm_deriv_le_of_forall_mem_sphere_norm_le (half_pos hr)
      (h.1.diffContOnCl_ball (hball w hw))
      (fun y hy => h.2 y (hball w hw (Metric.sphere_subset_closedBall hy)))
  have hd : ∀ᵐ a ∂μ, ∀ w ∈ Metric.ball z (r / 2), HasDerivAt (F · a) (F' w a) w := by
    filter_upwards [ha] with a h w hw
    have hwS := hrS (Metric.ball_subset_ball (by linarith : r / 2 ≤ r) hw)
    exact ((h.1 w hwS).differentiableAt (hS.mem_nhds hwS)).hasDerivAt
  have hi := hB.mono' (hm z hz) (ha.mono fun a h => h.2 z hz)
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (Metric.ball_mem_nhds z (half_pos hr))
    ((show ∀ᶠ w in 𝓝 z, w ∈ S from hzS).mono fun w hw => hm w hw) hi hm' hb (hB.div_const _) hd).2.differentiableAt.differentiableWithinAt

private theorem test_norm {n : ℝ} (hn : 1 ≤ n) {z : ℂ} (hz : z ∈ V) (N : ℕ) :
    ‖clockTest n z N‖ ≤ 1 := by
  have hn₀ : 0 < n := zero_lt_one.trans_le hn
  have hne : (n : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hn₀.ne'
  have he : (1 : ℂ) - z / (n : ℂ) =
      ((1 - (1 / 4) / n : ℝ) : ℂ) - (z - 1 / 4) / (n : ℂ) := by
    push_cast
    field_simp
    ring
  have hz' : ‖z - 1 / 4‖ ≤ 1 / 4 := by
    simpa [V, Metric.mem_closedBall, dist_eq_norm] using hz
  have h₁ : 0 ≤ 1 - (1 / 4) / n :=
    sub_nonneg.mpr ((div_le_one hn₀).2 (by linarith))
  rw [clockTest, norm_pow]
  apply pow_le_one₀ (norm_nonneg _)
  calc
    ‖1 - z / (n : ℂ)‖ ≤ ‖((1 - (1 / 4) / n : ℝ) : ℂ)‖ + ‖(z - 1 / 4) / (n : ℂ)‖ :=
      he ▸ norm_sub_le _ _
    _ ≤ (1 - (1 / 4) / n) + (1 / 4) / n := by
      rw [norm_div, Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg h₁,
        Real.norm_of_nonneg hn₀.le]
      gcongr
    _ = 1 := by ring

private theorem test_integral {α : Type*} [MeasurableSpace α] [Countable α]
    [MeasurableSingletonClass α] {μ : Measure α} {p : α → ℝ} {N : α → ℕ}
    (hp : Integrable p μ) (hp₀ : ∀ a, 0 ≤ p a) {n : ℝ} (hn : 1 ≤ n) :
    (∀ z ∈ V, Integrable (fun a => (p a : ℂ) * clockTest n z (N a)) μ ∧
      ‖∫ a, (p a : ℂ) * clockTest n z (N a) ∂μ‖ ≤ ∫ a, p a ∂μ) ∧
    AnalyticOnNhd ℂ (fun z => ∫ a, (p a : ℂ) * clockTest n z (N a) ∂μ) U := by
  have hnorm (z : ℂ) (hz : z ∈ V) (a : α) : ‖(p a : ℂ) * clockTest n z (N a)‖ ≤ p a := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hp₀ a)]
    exact mul_le_of_le_one_right (hp₀ a) (test_norm hn hz _)
  refine ⟨fun z hz => ⟨hp.mono' (measurable_of_countable _).aestronglyMeasurable
    (ae_of_all μ (hnorm z hz)), norm_integral_le_of_norm_le hp (ae_of_all μ (hnorm z hz))⟩, ?_⟩
  apply analytic_integral Metric.isOpen_ball hp (fun _ _ => (measurable_of_countable _).aestronglyMeasurable)
  refine ae_of_all μ fun a => ⟨?_, fun z hz => hnorm z (U_subset_V hz) a⟩
  apply Differentiable.differentiableOn
  unfold clockTest
  fun_prop

private theorem radial_data {z : ℂ} (hz : z ∈ V) {r : ℝ} (hr : r ∈ Icc (0 : ℝ) 1) :
    (1 + z * (r : ℂ)) ≠ 0 ∧ ‖clockRadialKernel z r‖ ≤ 1 := by
  have hRe : 0 ≤ z.re := by
    have h := (Complex.abs_re_le_norm (z - 1 / 4)).trans
      (show ‖z - 1 / 4‖ ≤ 1 / 4 by simpa [V, Metric.mem_closedBall, dist_eq_norm] using hz)
    rw [abs_le] at h
    norm_num [Complex.sub_re, Complex.div_re] at h
    linarith [h.1]
  have hnorm : 1 ≤ ‖1 + z * (r : ℂ)‖ := by
    calc
      1 ≤ (1 + z * (r : ℂ)).re := by
        simp only [Complex.add_re, Complex.one_re, Complex.mul_re, Complex.ofReal_re,
          Complex.ofReal_im, mul_zero, sub_zero]
        linarith [mul_nonneg hRe hr.1]
      _ ≤ _ := Complex.re_le_norm _
  exact ⟨norm_pos_iff.mp (zero_lt_one.trans_le hnorm), by simpa [clockRadialKernel, norm_inv]
    using (inv_le_inv₀ (zero_lt_one.trans_le hnorm) zero_lt_one).2 hnorm⟩

private theorem radial_integral {p : ℝ → ℂ} {A : ℝ} (hp : Measurable p)
    (hA : ∀ r ∈ Icc (0 : ℝ) 1, ‖p r‖ ≤ A) :
    (∀ z ∈ V, IntervalIntegrable (fun r => p r * clockRadialKernel z r) volume 0 1 ∧
      ‖∫ r in (0 : ℝ)..1, p r * clockRadialKernel z r‖ ≤ A) ∧
    AnalyticOnNhd ℂ (fun z => ∫ r in (0 : ℝ)..1, p r * clockRadialKernel z r) U := by
  let μ := volume.restrict (Ioc (0 : ℝ) 1)
  have hmem : ∀ᵐ r ∂μ, r ∈ Icc (0 : ℝ) 1 :=
    (ae_restrict_mem measurableSet_Ioc).mono fun _ h => Ioc_subset_Icc_self h
  have hm (z : ℂ) : Measurable (fun r => p r * clockRadialKernel z r) := by
    apply hp.mul
    unfold clockRadialKernel
    fun_prop
  have hb (z : ℂ) (hz : z ∈ V) (r : ℝ) (hr : r ∈ Icc (0 : ℝ) 1) :
      ‖p r * clockRadialKernel z r‖ ≤ A := by
    rw [norm_mul]
    exact (mul_le_of_le_one_right (norm_nonneg _) (radial_data hz hr).2).trans (hA _ hr)
  simp only [intervalIntegral.integral_of_le zero_le_one, intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
  refine ⟨fun z hz => ⟨(integrable_const A).mono' (hm z).aestronglyMeasurable (hmem.mono (hb z hz)), ?_⟩, ?_⟩
  · have h := norm_integral_le_of_norm_le_const (μ := μ) (hmem.mono (hb z hz))
    simpa [μ, Measure.real, Real.volume_Ioc] using h
  apply analytic_integral Metric.isOpen_ball (integrable_const A) (fun z _ => (hm z).aestronglyMeasurable)
  filter_upwards [hmem] with r hr
  refine ⟨fun z hz => ?_, fun z hz => hb z (U_subset_V hz) r hr⟩
  have hd : DifferentiableAt ℂ (fun w => 1 + w * (r : ℂ)) z := by fun_prop
  exact ((hd.inv (radial_data (U_subset_V hz) hr).1).const_mul _).differentiableWithinAt

private theorem meas_expect (L : ℕ) (F : ℝ≥0 → (Bond → Bool) → ℝ≥0∞)
    (hF : Measurable (Function.uncurry F)) :
    Measurable fun b => ∫⁻ ω, F b ω ∂percolationMeasure L b := by
  open PercLib.Percolation.Bond in
  let q := intensityProfile (Bridge.boxKernel L)
  let cfg := fun (p : ℝ≥0 × (Sym2 Site → unitInterval)) =>
    Bridge.toBondConfig {e | p.2 e ≤ q p.1 e}
  have hm : Measurable cfg := by
    apply Bridge.measurable_toBondConfig.comp
    apply measurable_set_iff.mpr
    intro e
    apply measurableSet_setOfPred.mp
    change MeasurableSet {p : ℝ≥0 × (Sym2 Site → unitInterval) | (p.2 e : ℝ) ≤ (q p.1 e : ℝ)}
    exact measurableSet_le (measurable_subtype_coe.comp ((measurable_pi_apply e).comp measurable_snd))
      ((PercLib.Percolation.Bond.continuous_intensityProfile (Bridge.boxKernel L) e).measurable.comp
        measurable_fst)
  let ν := Measure.infinitePi fun _ : Sym2 Site => (volume : Measure unitInterval)
  have hμ (b : ℝ≥0) : percolationMeasure L b = ν.map (fun u => cfg (b, u)) := by
    rw [Bridge.percolationMeasure_eq_map]
    change (PercLib.Probability.prodBernoulli (q b)).map _ = _
    rw [← PercLib.Probability.infinitePi_volume_map_setOf_le_eq_prodBernoulli,
      Measure.map_map Bridge.measurable_toBondConfig]
    · rfl
    · exact measurable_set_iff.mpr fun e => ((measurable_pi_apply e) measurableSet_Iic).mem
  convert (hF.comp (measurable_fst.prodMk hm)).lintegral_prod_right' (ν := ν) using 1
  funext b
  rw [hμ, lintegral_map (show Measurable (F b) from hF.comp measurable_prodMk_left)
    (show Measurable (fun u => cfg (b, u)) from hm.comp measurable_prodMk_left)]
  rfl

private theorem meas_lintegral (L : ℕ) {f : (Bond → Bool) → ℝ≥0∞} (hf : Measurable f) :
    Measurable fun β => ∫⁻ config, f config ∂percolationMeasure L β :=
  meas_expect L (fun _ => f) (hf.comp measurable_snd)

private theorem meas_event (L : ℕ) {s : Set (Bond → Bool)} (hs : MeasurableSet s) :
    Measurable fun β => percolationMeasure L β s := by
  simpa [lintegral_indicator hs] using meas_lintegral L (measurable_const.indicator hs :
    Measurable (s.indicator fun _ => (1 : ℝ≥0∞)))

private theorem meas_deficit (L : ℕ) (F : Finset Site) (b c : Site) :
    Measurable (fun β => clockDeficit L β F 1 1 b c) := by
  have hoff (x y : Site) : Measurable (fun β => offDeficit L β F 1 1 x y) := by
    have hm (v : Site) : Measurable (fun config => ((clusterOff F config v).encard : ℝ≥0∞) ^ (1 : ℕ)) :=
      (Bridge.measurable_coe_encard.comp (Auxiliary47.measurable_clusterOff' F v)).pow_const _
    have hs : MeasurableSet {config | clusterOff F config x ≠ clusterOff F config y} := by
      have e : {config | clusterOff F config x = clusterOff F config y} =
          ⋂ v : Site, {config | v ∈ clusterOff F config x ↔ v ∈ clusterOff F config y} := by
        ext config
        simp only [mem_ofPred_eq, mem_iInter]
        exact Set.ext_iff
      change MeasurableSet {config | clusterOff F config x = clusterOff F config y}ᶜ
      rw [e]
      exact (MeasurableSet.iInter fun v =>
        (Auxiliary47.measurable_clusterOff' F x (measurableSet_mem v)).iff
          (Auxiliary47.measurable_clusterOff' F y (measurableSet_mem v))).compl
    unfold offDeficit offMoment
    simp_rw [← lintegral_indicator hs]
    exact ((meas_lintegral L (hm x)).ennreal_toReal.mul (meas_lintegral L (hm y)).ennreal_toReal).sub
      (meas_lintegral L (((hm x).mul (hm y)).indicator hs)).ennreal_toReal
  unfold clockDeficit F18.contactSum
  exact Measurable.tsum fun x => Measurable.tsum fun y => measurable_const.mul (hoff x y)

private theorem meas_vertex (L : ℕ) (F : Finset Site) (x u y v : Site) :
    Measurable (fun β => vertexDeficit L β F x u y v) := by
  have hm (p q : Site) : MeasurableSet {config | q ∈ clusterOff F config p} :=
    Auxiliary47.measurable_clusterOff' F p (measurableSet_mem q)
  unfold vertexDeficit twoPointOff
  exact (((meas_event L (hm x u)).mul (meas_event L (hm y v))).ennreal_toReal).sub
    (meas_event L ((hm x u).inter ((hm y v).inter (hm x y).compl))).ennreal_toReal

private theorem meas_seed_sum {α : Type*} [MeasurableSpace α] (L : ℕ)
    (K : ℝ≥0 → Finset Site → Finset Bond → Site → Site → ℕ → Measure α)
    {s : Set α} (hs : MeasurableSet s)
    (hK : ∀ F E b c N, Measurable (fun β => K β F E b c N s)) :
    Measurable (fun β => F18.seedClockSum L β (K β) s) := by
  have hseed (F : Finset Site) (E : Finset Bond) (b c : Site) (N : ℕ) :
      Measurable fun β => F18.seedClockMass L β F E b c N := by
    simp_rw [Auxiliary629.mass_atom]
    exact meas_lintegral L (Auxiliary629.atom_meas F E b c N)
  simp only [F18.seedClockSum, Measure.sum_apply _ hs, sum_apply, smul_apply, smul_eq_mul]
  exact Measurable.tsum fun F => Finset.measurable_fun_sum _ fun E _ =>
    Finset.measurable_fun_sum _ fun b _ => Finset.measurable_fun_sum _ fun c _ =>
      Measurable.tsum fun N => (hseed F E b c N).mul (hK F E b c N)

private abbrev Label := (Finset Site × Finset Bond) × ℕ × Site × Site

private theorem meas_label (L : ℕ) {s : Set Label} (hs : MeasurableSet s) :
    Measurable (fun β => clockLabelledMeasure L β s) := by
  unfold clockLabelledMeasure
  refine meas_seed_sum L _ hs (fun F E b c N => ?_)
  have hf : Measurable (fun p : Site × Site => ((F, E), N, p)) := measurable_of_countable _
  simp only [Measure.map_apply hf hs, F18.exteriorLabels, Measure.sum_apply _ (hf hs),
    smul_apply, smul_eq_mul, F18.contactSum]
  apply Measurable.tsum
  intro p
  have hv : Measurable (fun β =>
      ∑' x : {x : Site // x ∉ F}, ∑' y : {y : Site // y ∉ F},
        interaction L (x.val - b) * interaction L (y.val - c) *
          vertexDeficit L β F x.val p.1 y.val p.2) :=
    Measurable.tsum fun x => Measurable.tsum fun y =>
      measurable_const.mul (meas_vertex L F x.val p.1 y.val p.2)
  exact hv.ennreal_ofReal.mul_const _

private def distSq (p : Label) : ℝ := ‖latticeEuclid (p.2.2.2 - p.2.2.1)‖ ^ 2

private theorem meas_factors (L : ℕ) :
    Measurable (xiSqReal L) ∧ Measurable (flowLambda L) ∧
      Measurable (fun β : ℝ≥0 => cycleUnitU L β 2) ∧ Measurable (clockScale L) := by
  have hχ := Auxiliary121.meas_chi L
  have hG := Auxiliary121.meas_G L
  have hc : Measurable ((↑) : ℝ≥0 → ℝ) := NNReal.continuous_coe.measurable
  have hm : Measurable (spatialSecondMoment L) := by
    unfold spatialSecondMoment
    simp_rw [Bridge.tsum_cluster_eq_indicator]
    exact meas_lintegral L (Bridge.measurable_tsum_indicator_sqLength.comp (Bridge.measurable_cluster 0))
  have hx : Measurable (xiSqReal L) :=
    (hm.ennreal_toReal.comp measurable_real_toNNReal).div hχ
  have hv : Measurable (volumeSecondMoment L) :=
    meas_lintegral L ((Bridge.measurable_coe_encard.comp (Bridge.measurable_cluster 0)).pow_const 2)
  have hV : Measurable (flowV L) :=
    ((hv.ennreal_toReal.comp measurable_real_toNNReal).div hχ).div (hχ.pow_const 2)
  have hl : Measurable (flowLambda L) :=
    measurable_const.mul ((hV.pow_const 2).div ((hx.div hχ).pow_const 3))
  have hsw : Measurable (switchingFactor L) := by unfold switchingFactor; fun_prop
  refine ⟨hx, hl, ?_, ((hG.mul hχ).comp hc).div hsw⟩
  simp_rw [cycleUnitU_two]
  exact (((hG.pow_const 2).mul (hχ.pow_const 3)).mul hl).comp hc

private theorem meas_H (L : ℕ) (S : Set ℕ) : Measurable (fun β => clockH L β S) := by
  have hs : MeasurableSet S := S.to_countable.measurableSet
  have hseed : Measurable (fun β => clockSeedH L β (Prod.snd ⁻¹' S)) :=
    meas_seed_sum L _ (measurable_snd hs) (fun F _ b c _ => by
      simp only [smul_apply, smul_eq_mul]
      exact (meas_deficit L F b c).ennreal_ofReal.mul_const _)
  simp only [clockH, clockMuH, smul_apply, smul_eq_mul, Measure.map_apply measurable_snd hs]
  exact (meas_factors L).2.2.1.inv.ennreal_ofReal.mul hseed

private theorem meas_integral_countable {α ι : Type*} [MeasurableSpace α] [MeasurableSpace ι]
    [Countable ι] [MeasurableSingletonClass ι] {ν : Measure α}
    {μ : α → Measure ι} {f : α → ι → ℂ}
    (hμ : ∀ i, Measurable (fun a => μ a {i})) (hf : ∀ i, Measurable (fun a => f a i))
    (hi : ∀ᵐ a ∂ν, Integrable (f a) (μ a)) :
    AEStronglyMeasurable (fun a => ∫ i, f a i ∂μ a) ν := by
  have hm : Measurable (fun a => ∑' i, (μ a).real {i} • f a i) :=
    Measurable.tsum (fun i => (hμ i).ennreal_toReal.smul (hf i))
  exact hm.aestronglyMeasurable.congr (hi.mono fun a ha => (integral_countable ha).symm)

private theorem clock_model {L : ℕ} {β : ℝ≥0} {A : ℝ}
    (hn : 1 ≤ clockScale L β) (hd : 0 < cycleUnitU L β 2 * xiSqReal L β)
    (hs : clockSigma L β (0 : ℝ) ≤ A) (hx : |clockX L β (0 : ℝ)| ≤ A)
    (hiH : Integrable (fun _ : ℕ => (1 : ℝ)) (clockH L β))
    (hiS : Integrable distSq (clockLabelledMeasure L β)) :
    (∀ z ∈ V, Integrable (clockTest (clockScale L β) z) (clockH L β) ∧
      Integrable (fun p : Label => (distSq p : ℂ) * clockTest (clockScale L β) z p.2.1)
        (clockLabelledMeasure L β) ∧ ‖clockX L β z‖ ≤ 3 * A) ∧
    AnalyticOnNhd ℂ (clockX L β) U := by
  obtain ⟨hH, haH⟩ := test_integral (N := id) hiH (fun _ => zero_le_one) hn
  obtain ⟨hS, haS⟩ := test_integral (N := fun p : Label => p.2.1)
    hiS (fun p => sq_nonneg _) hn
  have hH₀ : clockHTransform L β (0 : ℝ) = ∫ N : ℕ, (1 : ℝ) ∂clockH L β := by
    simp [clockHTransform, clockTest]
  have hS₀ : clockSigma L β (0 : ℝ) =
      (∫ p, distSq p ∂clockLabelledMeasure L β) / (cycleUnitU L β 2 * xiSqReal L β) := by
    simp [clockSigma, clockLabelledH, clockTest, distSq]
  have hHle : (∫ N : ℕ, (1 : ℝ) ∂clockH L β) ≤ A := by
    rw [← hH₀]
    rw [clockX, abs_le] at hx
    linarith [hx.1]
  refine ⟨fun z hz => ?_, ?_⟩
  · refine ⟨by simpa using (hH z hz).1, (hS z hz).1, ?_⟩
    have hSz : ‖clockSigma L β z‖ ≤ A := by
      rw [clockSigma, clockLabelledH, norm_div]
      change ‖∫ p, (distSq p : ℂ) * clockTest (clockScale L β) z p.2.1
        ∂clockLabelledMeasure L β‖ / ‖((cycleUnitU L β 2 * xiSqReal L β : ℝ) : ℂ)‖ ≤ A
      rw [Complex.norm_real, Real.norm_of_nonneg hd.le]
      exact (div_le_div_of_nonneg_right (hS z hz).2 hd.le).trans (hS₀ ▸ hs)
    have hHz : ‖clockHTransform L β z‖ ≤ A := by
      simpa [clockHTransform] using ((hH z hz).2.trans hHle)
    rw [clockX]
    refine (norm_sub_le _ _).trans ?_
    rw [norm_mul, Complex.norm_ofNat]
    linarith
  have hSigma : AnalyticOnNhd ℂ (clockSigma L β) U :=
    haS.div_const
  have hH' : AnalyticOnNhd ℂ (clockHTransform L β) U := by
    apply haH.congr Metric.isOpen_ball
    intro z _
    simp [clockHTransform]
  exact hSigma.sub (analyticOnNhd_const.mul hH')

private theorem meas_clockX {L : ℕ} {ν : Measure ℝ} {z : ℂ}
    (hi : ∀ᵐ b ∂ν, Integrable (clockTest (clockScale L b.toNNReal) z) (clockH L b.toNNReal) ∧
      Integrable (fun p : Label => (distSq p : ℂ) * clockTest (clockScale L b.toNNReal) z p.2.1)
        (clockLabelledMeasure L b.toNNReal)) :
    AEStronglyMeasurable (fun b => clockX L b.toNNReal z) ν := by
  obtain ⟨hx, _, hU, hn⟩ := meas_factors L
  have hn' := hn.comp measurable_real_toNNReal
  have htest (N : ℕ) : Measurable (fun b : ℝ => clockTest (clockScale L b.toNNReal) z N) := by
    exact ((measurable_const.sub (measurable_const.div (Complex.continuous_ofReal.measurable.comp hn'))).pow_const N)
  have hmH := meas_integral_countable
    (fun i => (meas_H L {i}).comp measurable_real_toNNReal) htest (hi.mono fun _ h => h.1)
  have hmS := meas_integral_countable
    (fun p => (meas_label L (measurableSet_singleton p)).comp measurable_real_toNNReal)
    (fun p => measurable_const.mul (htest p.2.1)) (hi.mono fun _ h => h.2)
  have hd : Measurable (fun b : ℝ => ((cycleUnitU L b.toNNReal 2 * xiSqReal L b.toNNReal : ℝ) : ℂ)) :=
    Complex.continuous_ofReal.measurable.comp
      ((hU.mul (hx.comp NNReal.continuous_coe.measurable)).comp measurable_real_toNNReal)
  refine ((hmS.mul hd.inv.aestronglyMeasurable).sub
    ((aestronglyMeasurable_const (b := (2 : ℂ))).mul hmH)).congr (ae_of_all _ fun b => ?_)
  simp [clockX, clockSigma, clockLabelledH, clockHTransform, distSq, div_eq_mul_inv]

private theorem clockX_cast (L : ℕ) (β : ℝ≥0) (z : ℝ) :
    clockX L β (z : ℂ) = ((clockX L β z : ℝ) : ℂ) := by
  have ht (N : ℕ) : clockTest (clockScale L β) (z : ℂ) N =
      ((clockTest (clockScale L β) z N : ℝ) : ℂ) := by simp [clockTest]
  simp only [clockX, clockSigma, clockLabelledH, clockHTransform, ht, Complex.ofReal_sub,
    Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_ofNat, ← integral_complex_ofReal]
  rfl

private theorem radial_cast (z r : ℝ) :
    clockRadialKernel (z : ℂ) r = ((clockRadialKernel z r : ℝ) : ℂ) := by
  simp [clockRadialKernel]

theorem block_of_mass {L : ℕ} (hL : 1 ≤ L) {βs βt : ℝ≥0}
    (hst : βs ≤ βt) (ht : (βt : ℝ≥0∞) < criticalIntensity L)
    (hs : entryS0 L ≤ flowTime L βs) {A ℓ₀ : ℝ} (hA : 0 < A)
    (hdata : ∀ β ∈ Icc βs βt,
      0 ≤ flowLambda L β * (flowG L β * chiReal L β) ∧
      1 ≤ clockScale L β ∧ 0 < cycleUnitU L β 2 * xiSqReal L β ∧
      clockSigma L β (0 : ℝ) ≤ A ∧ |clockX L β (0 : ℝ)| ≤ A ∧
      Integrable (fun _ : ℕ => (1 : ℝ)) (clockH L β) ∧
      Integrable (fun p : (Finset Site × Finset Bond) × ℕ × Site × Site =>
        ‖latticeEuclid (p.2.2.2 - p.2.2.1)‖ ^ 2) (clockLabelledMeasure L β)) :
        let s := flowTime L βs
        let t := flowTime L βt
        let weight (b : ℝ) := flowLambda L b * (flowG L b * chiReal L b)
        let hzero : F22.IsRadialClockParameter (0 : ℝ) := fun _ _ => by simp
        let Xdiff (z : ℝ) (hz : F22.IsRadialClockParameter z) (b : ℝ≥0) :=
          clockX L b z - stationarySpatialClockProfile z hz
        let J (z : ℝ) (hz : F22.IsRadialClockParameter z) :=
          F18.weightedTimeIntegral L s t (Xdiff z hz)
        let K₂ (z : ℝ) := 2 * ∫ r in (0 : ℝ)..1, r * clockRadialKernel z r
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
          AnalyticOnNhd ℂ E D ∧ (∀ z ∈ D, ‖E z‖ ≤ (3 * (3 * A + 3)) * ℓ₀)) := by
  intro s t weight hzero Xdiff J K₂ hℓ D profileC XdiffC Jc K₂c E
  let a : ℝ := βs
  let b : ℝ := βt
  let ν := volume.restrict (Ioc a b)
  have hab : a ≤ b := NNReal.coe_le_coe.mpr hst
  have hb : ENNReal.ofReal b < criticalIntensity L := by simpa [b] using ht
  obtain ⟨_, hstart, hstart', _⟩ := Auxiliary269.exists_entry_time hL
    ((ENNReal.coe_le_coe.mpr hst).trans_lt ht) hs
  have ha : 0 < a := by dsimp [a]; linarith
  have hsub (x : ℝ) (hx : x ∈ Icc a b) : 0 < x ∧ ENNReal.ofReal x < criticalIntensity L :=
    ⟨ha.trans_le hx.1, (ENNReal.ofReal_le_ofReal hx.2).trans_lt hb⟩
  have hG : ContinuousOn (flowG L) (Icc a b) := by
    refine (show ContinuousOn (fun x => deriv (chiReal L) x / chiReal L x ^ 2) (Icc a b) from
      fun x hx => ?_).congr fun x hx => flowG_eq_deriv L (hsub x hx).1
    have h := Auxiliary269.analyticOnNhd_chiReal L x (hsub x hx)
    exact (h.deriv.continuousAt.div (h.continuousAt.pow 2)
      (pow_ne_zero _ (chiReal_pos (hsub x hx).2).ne')).continuousWithinAt
  have hw : Integrable weight ν := by
    have hwc : ContinuousOn weight (Icc a b) :=
      ((Common.ParametricScore.flowLambda_continuousOn hL).mono hsub).mul
        (hG.mul fun x hx => (Auxiliary269.analyticOnNhd_chiReal L x (hsub x hx)).continuousAt.continuousWithinAt)
    exact (intervalIntegrable_iff_integrableOn_Ioc_of_le hab).1 (hwc.intervalIntegrable_of_Icc hab)
  have hmem : ∀ᵐ x ∂ν, x.toNNReal ∈ Icc βs βt ∧ (x.toNNReal : ℝ) = x := by
    filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioc (a := a) (b := b))] with x hx
    have he := Real.coe_toNNReal x (ha.le.trans hx.1.le)
    exact ⟨⟨NNReal.coe_le_coe.mp (by rw [he]; exact hx.1.le),
      NNReal.coe_le_coe.mp (by rw [he]; exact hx.2)⟩, he⟩
  have hw₀ : ∀ᵐ x ∂ν, 0 ≤ weight x := hmem.mono fun x ⟨hx, he⟩ => he ▸ (hdata _ hx).1
  have hX (β : ℝ≥0) (hβ : β ∈ Icc βs βt) :=
    let ⟨_, hn, hd, hsig, hX, hH, hS⟩ := hdata β hβ
    clock_model hn hd hsig hX hH hS
  obtain ⟨hR, haR⟩ := radial_integral (p := fun r => (r : ℂ)) (A := 1)
    Complex.continuous_ofReal.measurable
    (fun r hr => by simpa [Complex.norm_real, Real.norm_of_nonneg hr.1] using hr.2)
  obtain ⟨hP, haP⟩ := radial_integral
    (p := fun r => ((3 * (1 - r) ^ 2 * (r * (1 + 2 * r)) : ℝ) : ℂ)) (A := 9)
    (by fun_prop) (fun r hr => by
      have h₁ : 0 ≤ 1 - r := sub_nonneg.mpr hr.2
      have h₂ : 0 ≤ 1 + 2 * r := by linarith [hr.1]
      have hprod : 0 ≤ r * (1 + 2 * r) := mul_nonneg hr.1 h₂
      have hb₁ : (1 - r) ^ 2 ≤ 1 := by nlinarith [mul_nonneg h₁ hr.1]
      have hb₂ : r * (1 + 2 * r) ≤ 3 := by
        have hb₂' := mul_le_mul hr.2 (show 1 + 2 * r ≤ 3 by linarith [hr.2]) h₂ zero_le_one
        linarith
      rw [Complex.norm_real, Real.norm_of_nonneg (mul_nonneg (by positivity) hprod)]
      calc
        _ ≤ (3 * 1) * 3 :=
          mul_le_mul (mul_le_mul_of_nonneg_left hb₁ (by norm_num)) hb₂ hprod (by norm_num)
        _ = _ := by norm_num)
  have hPa : AnalyticOnNhd ℂ profileC U := haP.div_const
  have hRa : AnalyticOnNhd ℂ K₂c U := analyticOnNhd_const.mul haR
  have hPb (z : ℂ) (hz : z ∈ V) : ‖profileC z‖ ≤ 3 := by
    dsimp [profileC]
    rw [norm_div, Complex.norm_ofNat, div_le_iff₀ (by norm_num : (0 : ℝ) < 3)]
    exact (hP z hz).2.trans_eq (by norm_num)
  have hRb (z : ℂ) (hz : z ∈ V) : ‖K₂c z‖ ≤ 2 := by
    dsimp [K₂c]
    rw [norm_mul, Complex.norm_ofNat]
    linarith [(hR z hz).2]
  let F (z : ℂ) (x : ℝ) := (weight x : ℂ) * XdiffC z x.toNNReal
  let W := ∫ x, weight x ∂ν
  let B := 3 * A + 3
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hWℓ : W ≤ ℓ₀ := by
    rw [Auxiliary774.wti_one_eq_integral hL ha.le hab hb, intervalIntegral.integral_of_le hab] at hℓ
    exact hℓ
  have hm (z : ℂ) (hz : z ∈ V) : AEStronglyMeasurable (F z) ν := by
    have hmx := meas_clockX (hmem.mono fun x hx =>
      let h := (hX _ hx.1).1 z hz
      ⟨h.1, h.2.1⟩)
    exact (Complex.continuous_ofReal.comp_aestronglyMeasurable hw.aestronglyMeasurable).mul
      (hmx.sub aestronglyMeasurable_const)
  have hbound {x : ℝ} (hx : x.toNNReal ∈ Icc βs βt) (hwx : 0 ≤ weight x)
      {z : ℂ} (hz : z ∈ V) : ‖F z x‖ ≤ weight x * B := by
    have hXb := ((hX _ hx).1 z hz).2.2
    rw [show F z x = (weight x : ℂ) * (clockX L x.toNNReal z - profileC z) from rfl,
      norm_mul, Complex.norm_real, Real.norm_of_nonneg hwx]
    exact mul_le_mul_of_nonneg_left
      ((norm_sub_le _ _).trans (add_le_add hXb (hPb z hz))) hwx
  have hnorm (z : ℂ) (hz : z ∈ V) : ∀ᵐ x ∂ν, ‖F z x‖ ≤ weight x * B :=
    (hmem.and hw₀).mono fun _ hx => hbound hx.1.1 hx.2 hz
  have hFi (z : ℂ) (hz : z ∈ V) : Integrable (F z) ν :=
    (hw.mul_const B).mono' (hm z hz) (hnorm z hz)
  have hFa : AnalyticOnNhd ℂ (fun z => ∫ x, F z x ∂ν) U := by
    apply analytic_integral Metric.isOpen_ball (hw.mul_const B) (fun z hz => hm z (U_subset_V hz))
    filter_upwards [hmem, hw₀] with x hx hwx
    exact ⟨((analyticOnNhd_const (v := (weight x : ℂ))).mul
      ((hX _ hx.1).2.sub hPa)).differentiableOn, fun _ hz => hbound hx.1 hwx (U_subset_V hz)⟩
  have hJc (z : ℂ) (hz : z ∈ V) : Jc z = ∫ x, F z x ∂ν := by
    apply Complex.ext
    · dsimp only [Jc]
      rw [Auxiliary774.wti_eq_integral hL _ ha.le hab hb, intervalIntegral.integral_of_le hab,
        ← RCLike.re_eq_complex_re, ← integral_re (hFi z hz)]
      exact integral_congr_ae (ae_of_all _ fun x => by simp [F, weight, mul_right_comm])
    · dsimp only [Jc]
      rw [Auxiliary774.wti_eq_integral hL _ ha.le hab hb, intervalIntegral.integral_of_le hab,
        ← RCLike.im_eq_complex_im, ← integral_im (hFi z hz)]
      exact integral_congr_ae (ae_of_all _ fun x => by simp [F, weight, mul_right_comm])
  have hJa : AnalyticOnNhd ℂ Jc U :=
    hFa.congr Metric.isOpen_ball (fun z hz => (hJc z (U_subset_V hz)).symm)
  have hJb (z : ℂ) (hz : z ∈ V) : ‖Jc z‖ ≤ W * B := by
    rw [hJc z hz, ← integral_mul_const]
    exact norm_integral_le_of_norm_le (hw.mul_const B) (hnorm z hz)
  have hprofile (z : ℝ) (hz : F22.IsRadialClockParameter z) :
      profileC (z : ℂ) = ((stationarySpatialClockProfile z hz : ℝ) : ℂ) := by
    change (∫ r in (0 : ℝ)..1,
        ((3 * (1 - r) ^ 2 * (r * (1 + 2 * r)) : ℝ) : ℂ) * clockRadialKernel (z : ℂ) r) / 3 =
      (((∫ r in (0 : ℝ)..1, (3 * (1 - r) ^ 2 * (r * (1 + 2 * r))) * clockRadialKernel z r) / 3 : ℝ) : ℂ)
    rw [Complex.ofReal_div, Complex.ofReal_ofNat, ← intervalIntegral.integral_ofReal]
    simp_rw [radial_cast, ← Complex.ofReal_mul]
  have hJreal (z : ℝ) (hz : F22.IsRadialClockParameter z) : Jc (z : ℂ) = (J z hz : ℂ) := by
    have hc (v : ℝ≥0) : XdiffC (z : ℂ) v = (Xdiff z hz v : ℂ) := by
      simp [XdiffC, Xdiff, hprofile z hz, clockX_cast]
    apply Complex.ext
    · simp [Jc, J, hc]
    · simp [Jc, hc, F18.weightedTimeIntegral]
  have hzeroV : (0 : ℂ) ∈ V := by
    simpa only [Complex.ofReal_zero] using real_mem_V (z := 0) (by norm_num)
  have hIns : insert 0 D ⊆ V := by
    intro z hz
    rcases eq_or_mem_of_mem_insert hz with rfl | hz
    · exact hzeroV
    · exact U_subset_V (disk_subset hz)
  refine ⟨fun z hz => ?_, ?_, fun z _ hz => ?_,
    (hJa.sub (hRa.mul analyticOnNhd_const)).mono disk_subset, fun z hz => ?_⟩
  · have hz' := hIns hz
    exact ⟨fun r hr => (radial_data hz' hr).1, rfl,
      (intervalIntegrable_iff_integrableOn_Ioc_of_le hab).2 (hFi z hz'),
      (hR z hz').1, (hP z hz').1⟩
  · simpa only [Complex.ofReal_zero] using hJreal 0 hzero
  · have hκ : K₂c (z : ℂ) = (K₂ z : ℂ) := by
      simp only [K₂c, K₂, Complex.ofReal_mul, Complex.ofReal_ofNat, radial_cast,
        ← intervalIntegral.integral_ofReal]
    have hJ₀ : Jc 0 = (J 0 hzero : ℂ) := by simpa only [Complex.ofReal_zero] using hJreal 0 hzero
    simp only [E, hJreal z hz, hJ₀, hκ, Complex.ofReal_sub, Complex.ofReal_mul]
  · have hz' := U_subset_V (disk_subset hz)
    calc
      ‖E z‖ ≤ ‖Jc z‖ + ‖K₂c z‖ * ‖Jc 0‖ := by simpa [E, norm_mul] using norm_sub_le (Jc z) (K₂c z * Jc 0)
      _ ≤ W * B + 2 * (W * B) := add_le_add (hJb z hz')
        (mul_le_mul (hRb z hz') (hJb 0 hzeroV) (norm_nonneg _) (by norm_num))
      _ = (3 * B) * W := by ring
      _ ≤ (3 * B) * ℓ₀ := mul_le_mul_of_nonneg_left hWℓ (by positivity)

end

end Auxiliary2969

end Z6
