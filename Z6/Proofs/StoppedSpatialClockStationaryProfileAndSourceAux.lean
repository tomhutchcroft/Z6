module

public import Mathlib
public import Z6.Defs.Sec9
import all Z6.Proofs.ClockTransportIntegralsContDiffNearZero
import all Z6.Proofs.ClockTransportIntegralsContDiffNearZeroAux
import all Z6.Proofs.ClockStoppedScaleConsequencesAux
import Z6.Proofs.PhasedDeficitPathInnerDerivativeAux
import Z6.Foundations.Rerooting
import Z6.Proofs.ClockExteriorDisplacementCapAndTail
import Z6.Proofs.PathDeficitsLeClosingCycleAux
import Z6.Proofs.LargeContactLowFrequencyCap
import Z6.Foundations.Brackets
import Z6.Foundations.TwoPoint.Translation
import Z6.Evolution.DeficitPositivityAux
import Z6.Evolution.ContactoperatorSelfAdjointAux
import Z6.Bridge.Sharpness
import all Z6.Proofs.StoppedSpatialClockTransportEquationsAux
import all Z6.Proofs.StoppedSpatialClockMassEquationAux
import all Z6.Proofs.NormalizedSpatialPathDeficitEquationAux
import all Z6.Proofs.EntryInitialMarginsAndPathsAux
import all Z6.Proofs.LabelledLatticeIntegrability

/-!
# Regularity of the spatial clock in the clock parameter

The exterior displacement sum is bounded by the spread of an unrestricted cluster. This leaves a
seed expectation with an exponential clock weight.
-/

public section

open MeasureTheory Filter Classical
open scoped NNReal ENNReal Topology
open Z6.TreeWitnesses (Site)

namespace Z6
namespace Auxiliary1059

variable {L : ℕ} {β : ℝ≥0}

private noncomputable def d (u : Site) := ENNReal.ofReal (‖latticeEuclid u‖ ^ 2)

private lemma spread_eq (A : Finset Site) :
    Auxiliary574.spread A = ∑ u ∈ A, ∑ v ∈ A, d (v - u) := by
  rw [Auxiliary574.spread, Finset.sum_comm, ENNReal.ofReal_sum_of_nonneg
    (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)]
  exact Finset.sum_congr rfl fun _ _ => ENNReal.ofReal_sum_of_nonneg fun _ _ => sq_nonneg _

private noncomputable def mass (L : ℕ) (β : ℝ≥0) :=
  ∫⁻ ω, finLift Auxiliary574.spread (cluster ω 0) ∂percolationMeasure L β

private lemma mass_lt (hb : (β : ℝ≥0∞) < criticalIntensity L) : mass L β < ⊤ := by
  simpa only [mass, pow_zero, mul_one] using Auxiliary574.spread_moments hb 0

private lemma off_le (hb : (β : ℝ≥0∞) < criticalIntensity L) (F : Finset Site) (x y : Site) :
    (∫⁻ ω in {ω | y ∈ clusterOff F ω x},
      finLift (fun A => ∑ u ∈ A, ∑ v ∈ A, d (v - u)) (clusterOff F ω x)
        ∂percolationMeasure L β) ≤ mass L β := by
  unfold mass
  rw [← (measurePreserving_shiftConfig L β (-x)).lintegral_comp'
    (aemeasurable_comp_cluster' hb (finLift Auxiliary574.spread))]
  refine (lintegral_mono' Measure.restrict_le_self (fun _ => le_rfl)).trans ?_
  refine lintegral_mono_ae ?_
  filter_upwards [Auxiliary45.ae_all_clusters_finite hb] with ω hω
  have hsub := Auxiliary47.clusterOff_subset_cluster F ω x
  obtain ⟨A, hA⟩ := (hω x).exists_finset_coe
  obtain ⟨B, hB⟩ := ((hω x).subset hsub).exists_finset_coe
  have hs : B ⊆ A := by
    rw [← Finset.coe_subset, hA, hB]
    exact hsub
  have ht : cluster (shiftConfig (-x) ω) 0 =
      ↑((Equiv.addRight (-x)).finsetCongr A) := by
    simpa [Equiv.finsetCongr, hA] using cluster_shiftConfig (-x) ω x
  rw [← hB, ht, finLift_coe, finLift_coe, Auxiliary574.spread_move, spread_eq]
  exact (Finset.sum_le_sum fun _ _ => Finset.sum_le_sum_of_subset hs).trans
    (Finset.sum_le_sum_of_subset hs)

private lemma exterior_le (hL : 1 ≤ L) (hb : (β : ℝ≥0∞) < criticalIntensity L)
    (F : Finset Site) (b c : Site) :
    (∑' x : {x : Site // x ∉ F}, ∑' y : {y : Site // y ∉ F},
      ENNReal.ofReal (interaction L (x.val - b) * interaction L (y.val - c)) *
        ∫⁻ ω in {ω | y.val ∈ clusterOff F ω x},
          finLift (fun A => ∑ u ∈ A, ∑ v ∈ A, d (v - u)) (clusterOff F ω x)
            ∂percolationMeasure L β) ≤ mass L β := by
  -- The row normalization follows ClockJointVolumeAndClockDerivativeAux.deficit_bound.
  let J := fun b x : Site => ENNReal.ofReal (interaction L (x-b))
  have hj (a : Site) : (∑' x : {x : Site // x ∉ F}, J a x) ≤ 1 := by
    refine (tsum_comp_le_tsum_of_injective Subtype.val_injective (J a)).trans_eq ?_
    rw [show (∑' x, J a x) = ∑' y, ENNReal.ofReal (interaction L y) from
      (Equiv.subRight a).tsum_eq (fun y => ENNReal.ofReal (interaction L y)),
      ← ENNReal.ofReal_tsum_of_nonneg (Bridge.interaction_nonneg L)
        (Bridge.summable_interaction L), Auxiliary269.tsum_interaction_eq_one hL, ENNReal.ofReal_one]
  calc
    _ ≤ ∑' x : {x : Site // x ∉ F}, ∑' y : {y : Site // y ∉ F}, J b x * (J c y * mass L β) := by
      refine tsum_le_tsum fun x => tsum_le_tsum fun y => ?_
      rw [ENNReal.ofReal_mul (Bridge.interaction_nonneg _ _), mul_assoc]
      exact mul_le_mul_right (mul_le_mul_right (off_le hb F x y) _) _
    _ ≤ mass L β := by
      simp only [ENNReal.tsum_mul_left, ENNReal.tsum_mul_right]
      exact (mul_le_mul' (hj b) (mul_le_mul_left (hj c) (mass L β))).trans_eq (by simp)

private lemma seedExp (hb : (β : ℝ≥0∞) < criticalIntensity L) {r : ℝ} (hr : 0 < r)
    (hExp : (∫⁻ η, ENNReal.ofReal
      (((cluster η 0).ncard : ℝ) ^ 3 * Real.exp (r * (cluster η 0).ncard))
      ∂percolationMeasure L β) ≠ ⊤)
    (W : Finset Site → Site → Site → ℝ≥0∞) {C : ℝ} (hC : 0 ≤ C)
    (hw : ∀ F a c, W F a c ≤ ENNReal.ofReal C) :
    (∫⁻ N : ℕ, ENNReal.ofReal (Real.exp (r * N))
      ∂F18.seedClockSum L β (fun F _ a c N => W F a c • Measure.dirac N)) ≠ ⊤ := by
  rw [Auxiliary671.seed_lintegral hb (fun _ N => N) W _ (fun _ => ENNReal.ofReal_ne_top)]
  refine (Auxiliary671.seed_expectation_regular (S := Set.univ) (v := fun _ : ℝ => β) hb hr.le hExp
    continuousOn_const (fun _ _ => le_rfl) (fun _ => W)
    (fun _ N => ENNReal.ofReal (Real.exp (r * N))) (fun _ _ _ => continuousOn_const)
    (fun _ => continuousOn_const) hC zero_le_one ?_ (by simp)).2 0 (Set.mem_univ _)
  intro _ _ F hF a c
  exact (hw F a c).trans (ENNReal.ofReal_le_ofReal (le_mul_of_one_le_right hC
    (by exact_mod_cast hF.card_pos)))

private abbrev Label := (Finset Site × Finset Bond) × ℕ × Site × Site

private noncomputable def distSq (p : Label) : ℝ :=
  ‖latticeEuclid (p.2.2.2 - p.2.2.1)‖ ^ 2

private lemma exp_moments (hL : 1 ≤ L) (hb : (β : ℝ≥0∞) < criticalIntensity L) :
    ∃ r > (0 : ℝ),
      Integrable (fun p : Label => distSq p * Real.exp (r * p.2.1)) (clockLabelledMeasure L β) ∧
      Integrable (fun N : ℕ => (1 : ℝ) * Real.exp (r * N)) (clockMuH L β) := by
  obtain ⟨r, hr, hExp⟩ := Auxiliary671.exp_volume hL hb
  let φ := fun N : ℕ => ENNReal.ofReal (Real.exp (r * N))
  refine ⟨r, hr, ?_, ?_⟩
  · have hf := seedExp hb hr (hExp 3) (fun _ _ _ => mass L β)
      (C := (mass L β).toReal) ENNReal.toReal_nonneg
      (fun _ _ _ => (ENNReal.ofReal_toReal (mass_lt hb).ne).symm.le)
    refine ⟨(measurable_of_countable _).aestronglyMeasurable, (hasFiniteIntegral_iff_norm _).mpr ?_⟩
    have he (p : Label) : ENNReal.ofReal ‖distSq p * Real.exp (r * p.2.1)‖ =
        d (p.2.2.2 - p.2.2.1) * φ p.2.1 := by
      have hp : 0 ≤ distSq p := sq_nonneg _
      rw [Real.norm_of_nonneg (by positivity), ENNReal.ofReal_mul hp]
      rfl
    simp only [he]
    apply lt_of_le_of_lt _ (lt_top_iff_ne_top.mpr hf)
    unfold clockLabelledMeasure F18.seedClockSum
    simp only [lintegral_sum_measure, lintegral_finsetSum_measure, lintegral_smul_measure,
      lintegral_dirac, smul_eq_mul]
    refine tsum_le_tsum fun F => Finset.sum_le_sum fun E _ => Finset.sum_le_sum fun b _ =>
      Finset.sum_le_sum fun c _ => tsum_le_tsum fun N => ?_
    exact mul_le_mul_right ((Auxiliary703.atom_le hb d φ F E b c N).trans
      (mul_le_mul_left (exterior_le hL hb F b c) _)) _
  · have hf := seedExp hb hr (hExp 3) (fun F a c => ENNReal.ofReal (clockDeficit L β F 1 1 a c))
      (C := (volumeMoment L β 1).toReal * (volumeMoment L β 1).toReal) (by positivity)
      (fun F a c => ENNReal.ofReal_le_ofReal (Auxiliary671.deficit_bound hL le_rfl hb F 1 1 a c))
    refine ⟨(measurable_of_countable _).aestronglyMeasurable, (hasFiniteIntegral_iff_norm _).mpr ?_⟩
    simp only [one_mul, Real.norm_of_nonneg (Real.exp_pos _).le]
    rw [clockMuH, lintegral_map (measurable_of_countable _) measurable_snd]
    apply lt_of_le_of_lt _ (lt_top_iff_ne_top.mpr hf)
    unfold clockSeedH F18.seedClockSum
    simp only [lintegral_sum_measure, lintegral_finsetSum_measure, lintegral_smul_measure,
      lintegral_dirac, smul_eq_mul]
    exact le_rfl

open Set Auxiliary671

private lemma weighted_c1 {α : Type} [Countable α] [MeasurableSpace α] [MeasurableSingletonClass α]
    {μ : Measure α} {n r : ℝ} (hn : 0 < n) (hr : 0 < r)
    (w : α → ℝ) (N : α → ℕ) (hw : ∀ x, 0 ≤ w x)
    (hi : Integrable (fun x => w x * Real.exp (r * N x)) μ) :
    ContDiffAt ℝ 1 (fun z : ℝ => ∫ x, w x * clockTest n z (N x) ∂μ) 0 := by
  let ε := n * min (1 / 2) (r / 2)
  let I := Ioo (-ε) ε
  have hε : 0 < ε := by unfold ε; positivity
  have h0 : (0 : ℝ) ∈ I := ⟨neg_lt_zero.mpr hε, hε⟩
  let F := fun z : ℝ => fun x => w x * clockTest n z (N x)
  let D := fun z : ℝ => fun x => w x * -clockSlope n z (N x)
  let B := fun x => 2 / (n * r) * (w x * Real.exp (r * N x))
  have hB : Integrable B μ := hi.const_mul _
  have hle (x : α) (z : ℝ) (hz : z ∈ I) : ‖D z x‖ ≤ B x := by
    obtain ⟨_, hpos, hbound⟩ := kernel_bounds hn le_rfl hr le_rfl hz (N x)
    unfold D B
    rw [norm_mul, norm_neg, Real.norm_of_nonneg (hw x), Real.norm_of_nonneg hpos, mul_left_comm]
    exact mul_le_mul_of_nonneg_left hbound (hw x)
  have hder (z : ℝ) (hz : z ∈ I) :
      HasDerivAt (fun z => ∫ x, F z x ∂μ) (∫ x, D z x ∂μ) z := by
    refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := F) (F' := D)
      (isOpen_Ioo.mem_nhds hz) (Eventually.of_forall fun _ =>
        (measurable_of_countable _).aestronglyMeasurable) ?_
      (measurable_of_countable _).aestronglyMeasurable
      (ae_of_all _ hle) hB (ae_of_all _ fun x y _ =>
        (clockTest_hasDerivAt n y (N x)).const_mul (w x))).2
    refine hi.mono' (measurable_of_countable _).aestronglyMeasurable (ae_of_all _ fun x => ?_)
    obtain ⟨hpos, hbound⟩ := (kernel_bounds hn le_rfl hr le_rfl hz (N x)).1
    unfold F
    rw [norm_mul, Real.norm_of_nonneg (hw x), Real.norm_of_nonneg hpos]
    exact mul_le_mul_of_nonneg_left hbound (hw x)
  apply ContDiffOn.contDiffAt (s := I) _ (isOpen_Ioo.mem_nhds h0)
  rw [show (1 : WithTop ℕ∞) = 0 + 1 by norm_num, contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioo]
  refine ⟨fun z hz => (hder z hz).differentiableAt.differentiableWithinAt, by simp,
    contDiffOn_zero.mpr ?_⟩
  have hc : ContinuousOn (fun z => ∫ x, D z x ∂μ) I := by
    intro z hz
    refine ContinuousAt.continuousWithinAt (continuousAt_of_dominated (F := D)
      (Eventually.of_forall fun _ => (measurable_of_countable _).aestronglyMeasurable)
      (Eventually.mono (isOpen_Ioo.mem_nhds hz) fun y hy => ae_of_all _ fun x => hle x y hy)
      hB (ae_of_all _ fun x => ?_))
    unfold D clockSlope
    fun_prop
  exact hc.congr fun z hz => (hder z hz).deriv

theorem clockX_c1 (hL : 1 ≤ L) (hb : (β : ℝ≥0∞) < criticalIntensity L)
    (hn : 1 ≤ clockScale L β) :
    ContDiffAt ℝ 1 (fun z : ℝ => clockX L β z) 0 := by
  have hn' := zero_lt_one.trans_le hn
  obtain ⟨r, hr, hs, hh⟩ := exp_moments hL hb
  have hσ : ContDiffAt ℝ 1 (fun z : ℝ => clockSigma L β z) 0 :=
    (weighted_c1 hn' hr distSq (fun p => p.2.1) (fun _ => sq_nonneg _) hs).div_const _
  have hH : ContDiffAt ℝ 1 (fun z : ℝ => clockHTransform L β z) 0 := by
    simp only [clockHTransform,clockH,integral_smul_measure,smul_eq_mul]
    refine contDiffAt_const.mul ?_
    simpa only [one_mul] using weighted_c1 hn' hr (fun _ => 1) (fun N : ℕ => N)
      (fun _ => zero_le_one) hh
  exact hσ.sub (contDiffAt_const.mul hH)

/-- It suffices to control the variation in intensity of the difference from the
constant test. The bound may be local in intensity for each clock parameter. -/
theorem time_endpoint {F : ℝ → ℝ → ℝ} {b : ℝ} (hb : 0 ≤ b)
    (hd : ∀ z ∈ Set.Ioc (0 : ℝ) (1 / 2),
      DifferentiableWithinAt ℝ (fun a => F a z) (Set.Ici 0) b)
    (hm : ∀ ε > (0 : ℝ), ∀ᶠ z in 𝓝[>] (0 : ℝ), ∀ᶠ a in 𝓝[Set.Ici 0] b,
      |(F a z - F a 0) - (F b z - F b 0)| ≤ ε * |a - b|) (L : ℕ) :
    DifferentiableWithinAt ℝ (fun a => F a 0) (Set.Ici 0) b ∧
    ContinuousWithinAt (fun z => timeDeriv L (fun a => F a z) b) (Set.Ioi 0) 0 := by
  let l := 𝓝[Set.Ici 0 \ {b}] b
  have hl : 𝓝[>] b ≤ l :=
    nhdsWithin_mono b fun _ hx => ⟨hb.trans (le_of_lt hx), ne_of_gt hx⟩
  have : l.NeBot := Filter.NeBot.mono (by infer_instance : (𝓝[>] b).NeBot) hl
  let S (z : ℝ) := slope (fun a => F a z) b
  let D (z : ℝ) := derivWithin (fun a => F a z) (Set.Ici 0) b
  have approx (ε : ℝ) (hε : 0 < ε) :
      ∀ᶠ z in 𝓝[>] (0 : ℝ), Tendsto (S z) l (𝓝 (D z)) ∧
        ∀ᶠ a in l, dist (S z a) (S 0 a) ≤ ε := by
    filter_upwards [hm ε hε, Ioc_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2)] with z h hz
    refine ⟨hasDerivWithinAt_iff_tendsto_slope.mp (hd z hz).hasDerivWithinAt, ?_⟩
    filter_upwards [h.filter_mono (nhdsWithin_mono b Set.sdiff_subset),
      self_mem_nhdsWithin] with a ha ha'
    have hne : a ≠ b := ha'.2
    unfold S
    rw [Real.dist_eq, slope_def_field, slope_def_field, ← sub_div, abs_div,
      div_le_iff₀ (abs_pos.mpr (sub_ne_zero.mpr hne))]
    convert ha using 2
    ring
  have hc : Cauchy (map (S 0) l) := by
    refine Metric.cauchy_iff.mpr ⟨inferInstance, ?_⟩
    intro ε hε
    obtain ⟨z, ht, he⟩ := (approx (ε / 5) (by positivity)).exists
    refine ⟨Metric.ball (D z) (ε / 2), ?_, fun x hx y hy => ?_⟩
    · rw [Filter.mem_map]
      filter_upwards [he, Metric.tendsto_nhds.mp ht (ε / 5) (by positivity)] with a ha ha'
      change dist (S 0 a) (D z) < ε / 2
      linarith [dist_triangle_left (S 0 a) (D z) (S z a), dist_comm (S z a) (S 0 a)]
    · rw [Metric.mem_ball] at hx hy
      linarith [dist_triangle_right x y (D z)]
  obtain ⟨d, ht⟩ := CompleteSpace.complete hc
  have ht' : Tendsto (S 0) l (𝓝 d) := ht
  have hd0 : HasDerivWithinAt (fun a => F a 0) d (Set.Ici 0) b :=
    hasDerivWithinAt_iff_tendsto_slope.mpr ht'
  have hD : Tendsto D (𝓝[>] (0 : ℝ)) (𝓝 (D 0)) := by
    have heq : D 0 = d := hd0.derivWithin (uniqueDiffOn_Ici _ b hb)
    rw [heq]
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    filter_upwards [approx (ε / 2) (by positivity)] with z hz
    exact lt_of_le_of_lt (le_of_tendsto (hz.1.dist ht') hz.2) (half_lt_self hε)
  exact ⟨hd0.differentiableWithinAt, hD.div_const _⟩

section Variation
private lemma scales_diff (hL : 1 ≤ L) (hp : 0 < β) (hb : (β : ℝ≥0∞) < criticalIntensity L) :
    DifferentiableAt ℝ (fun a : ℝ => clockScale L a.toNNReal) (β : ℝ) ∧
    DifferentiableAt ℝ (fun a : ℝ => cycleUnitU L a.toNNReal 2) (β : ℝ) := by
  have hb' : ENNReal.ofReal (β : ℝ) < criticalIntensity L := by simpa using hb
  have hp' := NNReal.coe_pos.mpr hp
  have hχ := (Auxiliary269.analyticOnNhd_chiReal L _ ⟨hp', hb'⟩).differentiableAt
  have hG := Auxiliary645.differentiableAt_flowG hp' hb'
  have hlam : DifferentiableAt ℝ (flowLambda L) (β : ℝ) :=
    (((Auxiliary645.differentiableAt_flowV hp' hb').pow 2).div
      ((Auxiliary645.differentiableAt_flowS hp' hb').pow 3)
      (pow_ne_zero _ (flowS_pos hL hp' hb').ne')).const_mul _
  have hJ := entryJ_pos hL
  have hex := sub_pos.mpr (Real.one_lt_exp_iff.mpr (mul_pos hp' hJ))
  have hs : DifferentiableAt ℝ (fun a : ℝ => entryJ L / (Real.exp (a * entryJ L) - 1)) (β : ℝ) :=
    (differentiableAt_const (entryJ L)).div (((differentiableAt_id.mul_const _).exp).sub_const _) hex.ne'
  constructor
  · refine ((hG.mul hχ).div hs (div_pos hJ hex).ne').congr_of_eventuallyEq ?_
    filter_upwards [Ici_mem_nhds hp'] with a ha
    simp only [clockScale, switchingFactor, Real.coe_toNNReal _ ha]
    rfl
  · refine ((hχ.mul ((hG.mul hχ).pow 2)).mul hlam).congr_of_eventuallyEq ?_
    filter_upwards [Ici_mem_nhds hp'] with a ha
    simp only [cycleUnitU, Real.coe_toNNReal _ ha]
    rfl

private lemma small_variation {f : ℝ → ℝ} {b d C : ℝ} (hf : HasDerivAt f d b)
    (hd : |d| < C) : ∀ᶠ a in 𝓝 b, |f a - f b| ≤ C * |a - b| := by
  have h := (hasDerivAt_iff_tendsto_slope.mp hf).abs.eventually (gt_mem_nhds hd)
  rw [eventually_nhdsWithin_iff] at h
  filter_upwards [h] with a ha
  by_cases he : a = b
  · simp [he]
  specialize ha he
  rw [slope_def_field, abs_div, div_lt_iff₀ (abs_pos.mpr (sub_ne_zero.mpr he))] at ha
  exact ha.le

private lemma local_control {f : ℝ → ℝ} {b : ℝ} (hf : DifferentiableAt ℝ f b) :
    ∃ C > (0 : ℝ), |f b| < C ∧ ∀ᶠ a in 𝓝 b, |f a| ≤ C ∧ |f a - f b| ≤ C * |a-b| := by
  let C := |f b| + |deriv f b| + 1
  have h : |f b| < C := by unfold C; linarith [abs_nonneg (deriv f b)]
  refine ⟨C, (abs_nonneg _).trans_lt h, h, ?_⟩
  filter_upwards [hf.continuousAt.abs.eventually (gt_mem_nhds h),
    small_variation hf.hasDerivAt (show |deriv f b| < C by unfold C; linarith [abs_nonneg (f b)])]
    with a ha ha' using ⟨ha.le, ha'⟩

private lemma scaled_variation {F : ℝ → ℝ → ℝ} {u v : ℝ → ℝ} {b : ℝ}
    (hf : ContDiffAt ℝ 1 (F b) 0) (hu : DifferentiableAt ℝ u b)
    (hv : DifferentiableAt ℝ v b) (hp : 0 < u b)
    (hm : ∃ C > (0 : ℝ), ∀ᶠ a in 𝓝 b, ∀ w ∈ Icc (0 : ℝ) (1 / 2),
      |(F a w - F a 0) - (F b w - F b 0)| ≤ C * w * |a-b|) :
    let G (a z : ℝ) := v a * F a (u a * z)
    ∀ ε > (0 : ℝ), ∀ᶠ z in 𝓝[>] (0 : ℝ), ∀ᶠ a in 𝓝 b,
      |(G a z - G a 0) - (G b z - G b 0)| ≤ ε * |a-b| := by
  intro G ε hε
  obtain ⟨U, hU, hu', hu''⟩ := local_control hu
  obtain ⟨V, hV, _, hv''⟩ := local_control hv
  obtain ⟨C, hC, h⟩ := hm
  obtain ⟨K, S, hs, hk⟩ := hf.exists_lipschitzOnWith
  have lip (x y : ℝ) (hx : x ∈ S) (hy : y ∈ S) :
      |F b x - F b y| ≤ K * |x-y| := by
    simpa only [Real.dist_eq] using lipschitzOnWith_iff_dist_le_mul.mp hk x hx y hy
  obtain ⟨r, hr, hrs⟩ := Metric.mem_nhds_iff.mp (inter_mem hs
    (gt_mem_nhds (by norm_num : (0 : ℝ) < 1/2)))
  let R := V * (C * U) + V * (K * U) + V * (K * U)
  have near (M : ℝ) : Tendsto (fun z => M * z) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    simpa using (show Tendsto (fun z : ℝ => z) (𝓝[>] (0 : ℝ)) (𝓝 0) from nhdsWithin_le_nhds).const_mul M
  filter_upwards [(near R).eventually (gt_mem_nhds hε), (near U).eventually (gt_mem_nhds hr),
    self_mem_nhdsWithin] with z hz hz' hz0
  have hzp : 0 < z := hz0
  have hs' (x : ℝ) (hx : |x| ≤ U) : x * z ∈ S ∩ Iio (1/2) := by
    apply hrs
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_mul, abs_of_pos hzp]
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right hx hzp.le) hz'
  filter_upwards [h, hu'', hv'', hu.continuousAt.eventually (lt_mem_nhds hp)] with a ha ua va pa
  have sa := hs' _ ua.1
  have sb := hs' _ hu'.le
  have h1 := ha _ ⟨(mul_pos pa hzp).le, le_of_lt sa.2⟩
  have h2 := lip _ _ sa.1 sb.1
  rw [← sub_mul, abs_mul, abs_of_pos hzp] at h2
  have h3 := lip _ _ sb.1 (mem_of_mem_nhds hs)
  rw [sub_zero, abs_mul, abs_of_pos hzp] at h3
  unfold G
  simp only [mul_zero]
  rw [show v a * F a (u a * z) - v a * F a 0 - (v b * F b (u b * z) - v b * F b 0) =
      v a * ((F a (u a * z) - F a 0) - (F b (u a * z) - F b 0)) +
      v a * (F b (u a * z) - F b (u b * z)) +
      (v a - v b) * (F b (u b * z) - F b 0) by ring]
  refine (abs_add_le ..).trans ((add_le_add_left (abs_add_le ..) _).trans ?_)
  rw [abs_mul, abs_mul, abs_mul]
  refine (add_le_add (add_le_add (mul_le_mul va.1 h1 (abs_nonneg _) hV.le)
    (mul_le_mul va.1 h2 (abs_nonneg _) hV.le))
    (mul_le_mul va.2 h3 (abs_nonneg _) (by positivity))).trans ?_
  have hua := (le_abs_self _).trans ua.1
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hz.le (abs_nonneg _))
  calc
    _ ≤ V * (C * (U * z) * |a-b|) + V * (K * (U * |a-b| * z)) +
          V * |a-b| * (K * (U * z)) := by
        have := ua.2
        gcongr
    _ = _ := by unfold R; ring

end Variation

-- The test increment costs one seed size. The intensity derivative costs
-- one further power of the radius, in addition to four for curvature.
noncomputable section
open Auxiliary545 Auxiliary565 Auxiliary782 Auxiliary783 InnerProductSpace
variable {a : ℝ} {t : ℝ≥0}
private def rad := radius (radius (fun i : Auxiliary782.Id => sz i.1.1))
private def freqC (L : ℕ) := 1 + 24 * (L : ℝ)^2
private def pick (sp : Bool) (A : Space → ℂ) : ℂ := if sp then lap A else A 0
private def side (sp : Bool) (L : ℕ) (U : Auxiliary782.Id × Block → Block) (x w : ℝ) :=
  (pick sp (total (sidesW L (clockTest 1 w) U) wavesW x)).re

private lemma count_le (i : Auxiliary782.Id) (x : ℝ) (hμ : prob L i.1 x ≠ 0) :
    (Auxiliary782.count i : ℝ) ≤ sz i.1.1 := by
  obtain ⟨ω,hω⟩ := nonempty_of_measure_ne_zero (μ := percolationMeasure L x.toNNReal)
    (s := Auxiliary782.seed i.1) (fun h0 => hμ (by simp [prob, measureReal_def, h0]))
  unfold Auxiliary782.count
  rw [← seed_clock hω i.2.1.2]
  exact Nat.cast_le.mpr (Auxiliary883.pivotal_le hω.1 i.2.1.2 i.2.2.2)

private lemma side_data (hL : 1 ≤ L) (ha : 0 < a) (ht : (t : ℝ≥0∞) < criticalIntensity L)
    (U : Auxiliary782.Id × Block → Block) :
    let g := sidesW L (fun _ => 1) U
    Regular L a t g rad ∧ ∀ i x, g i x ≠ 0 →
      Auxiliary896.Controls (wavesW i) (ENNReal.ofReal (freqC L * rad i ^ 4)) ∧
      (Auxiliary782.count i.1.1 : ℝ) ≤ rad i := by
  intro g
  have hr := Auxiliary782.regular hL ha ht (φ := fun _ => 1) (D := 1) (fun _ => ⟨zero_le_one,le_rfl⟩)
  have hf := fits (L := L) (φ := fun _ => 1) (A := leftB) fun i => Finset.singleton_subset_iff.mpr i.2.1.2
  have hg := fits (L := L) (φ := fun _ => 1) (A := rightB) fun i => Finset.singleton_subset_iff.mpr i.2.2.2
  have h₁ := extend_reg hL ha ht hr Auxiliary782.base leftB hf
  have h₂ := extend_reg hL ha ht h₁ U (fun i => rightB i.1) (old_fit hr hg)
  refine ⟨h₂,fun i x h => ⟨waves (h₂.big i x h) (old_fit h₁ (ext_fit hr hf) i x h)
    (ext_fit h₁ (old_fit hr hg) i x h),?_⟩⟩
  have hb := fits (L := L) (φ := fun _ => 1) (A := Auxiliary782.base) fun i => le_rfl
  have hb' := old_fit h₁ (old_fit hr hb) i x h
  have hm : prob L i.1.1.1 x ≠ 0 := by
    unfold g sidesW Auxiliary565.extend coeff at h
    exact (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp h).1).1).1
  exact (count_le i.1.1 x hm).trans hb'.1

private lemma test_mem {w : ℝ} (hw : w ∈ Icc (0:ℝ) (1/2)) (n : ℕ) :
    clockTest 1 w n ∈ Icc (0:ℝ) 1 := by
  simp only [clockTest, RCLike.ofReal_real_eq_id, id_eq, div_one]
  have hp : 0 ≤ 1-w := by linarith [hw.2]
  exact ⟨pow_nonneg hp _, pow_le_one₀ hp (sub_le_self _ hw.1)⟩

private lemma side_sum (sp : Bool) (hL : 1 ≤ L) (ha : 0 < a) (ht : (t : ℝ≥0∞) < criticalIntensity L)
    (U : Auxiliary782.Id × Block → Block) {x w : ℝ} (hx : x ∈ Ioo a (t : ℝ))
    (hw : w ∈ Icc (0:ℝ) (1/2)) :
    HasSum (fun i => sidesW L (fun _ => 1) U i x * clockTest 1 w (Auxiliary782.count i.1.1) *
      (pick sp (wavesW i)).re) (side sp L U x w) := by
  obtain ⟨h,hg⟩ := side_data hL ha ht U
  let g := sidesW L (fun _ => 1) U
  let f := sidesW L (clockTest 1 w) U
  have he i : f i x = g i x * clockTest 1 w (Auxiliary782.count i.1.1) := by
    unfold f g sidesW Auxiliary565.extend coeff
    ring
  have hs := ((h.mom 4).choose_spec x (by simpa using Real.toNNReal_mono hx.2.le)).1.mul_left (freqC L)
  let F (i : Auxiliary782.J) (k : Space) := (f i x : ℂ) * wavesW i k
  have hc (i : Auxiliary782.J) :
      Auxiliary896.Controls (F i) (ENNReal.ofReal (freqC L * (g i x * rad i ^ 4))) ∧
      (pick sp (F i)).re = f i x * (pick sp (wavesW i)).re := by
    by_cases hz : g i x = 0
    · simp [F,he,hz,pick,lap,Auxiliary896.Controls]; exact contDiff_const
    have hv := (hg i x hz).1
    constructor
    · refine (hv.scale (f i x : ℂ)).mono ?_
      rw [← ofReal_norm, Complex.norm_real, Real.norm_eq_abs, he,
        abs_of_nonneg (mul_nonneg (h.pos ..) (test_mem hw _).1),
        ← ENNReal.ofReal_mul (mul_nonneg (h.pos ..) (test_mem hw _).1)]
      apply ENNReal.ofReal_le_ofReal
      rw [mul_left_comm (freqC L)]
      exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_right (h.pos ..) (test_mem hw _).2)
        (by unfold freqC; positivity)
    cases sp
    · simp [pick,F]
    change (Laplacian.laplacian ((f i x : ℂ) • wavesW i) 0).re = _
    rw [laplacian_smul _ (hv ENNReal.ofReal_ne_top).1.contDiffAt]
    simp [pick,lap]
  obtain ⟨hsum,_,hlap⟩ := smooth hs (fun i => (hc i).1)
  have hh : HasSum (fun i => pick sp (F i)) (pick sp (fun k => ∑' i, F i k)) := by
    cases sp
    · exact (hsum 0).hasSum
    exact hlap
  refine (hh.map Complex.reCLM.toAddMonoidHom Complex.reCLM.continuous).congr_fun fun i => ?_
  rw [← he]
  exact (hc i).2.symm

private lemma test_gap {w : ℝ} (hw : w ∈ Icc (0:ℝ) (1/2)) (n : ℕ) :
    |clockTest 1 w n - 1| ≤ w * n := by
  rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (test_mem hw n).2)]
  simp only [clockTest, RCLike.ofReal_real_eq_id, id_eq, div_one, sub_eq_add_neg]
  linarith [one_add_mul_le_pow (show -2 ≤ -w by linarith [hw.2]) n]

private lemma pick_bound {i : Auxiliary782.J} (sp : Bool)
    (h : Auxiliary896.Controls (wavesW i) (ENNReal.ofReal (freqC L * rad i ^ 4))) :
    |(pick sp (wavesW i)).re| ≤ 6 * (freqC L * rad i ^ 4) := by
  have hp : 0 ≤ freqC L * rad i ^ 4 := by unfold freqC; positivity
  cases sp
  · have hh := h.val 0
    rw [← ofReal_norm, ENNReal.ofReal_le_ofReal_iff hp] at hh
    exact ((Complex.abs_re_le_norm _).trans hh).trans (by linarith)
  simpa only [pick,ite_true,lap,ENNReal.toReal_ofReal hp] using h.curvature ENNReal.ofReal_ne_top

private lemma side_var (sp : Bool) (hL : 1 ≤ L) (ha : 0 < a)
    (ht : (t : ℝ≥0∞) < criticalIntensity L) (U : Auxiliary782.Id × Block → Block)
    (hb : (β : ℝ) ∈ Ioo a (t : ℝ)) :
    ∃ C > (0 : ℝ), ∀ x ∈ Ioo a (t : ℝ), ∀ w ∈ Icc (0:ℝ) (1/2),
      let F := side sp L U
      |(F x w - F x 0) - (F β w - F β 0)| ≤ C * w * |x-β| := by
  obtain ⟨h,hg⟩ := side_data hL ha ht U
  let g := sidesW L (fun _ => 1) U
  obtain ⟨B,hB,hB'⟩ := envelope hL ha (hb.1.trans hb.2).le h 6
  let D := 6 * score L a * freqC L
  have hD : 0 ≤ D := by have := score_nn hL ha; unfold D freqC; positivity
  refine ⟨|(∑' i, B i) * D| + 1, by positivity, ?_⟩
  intro x hx w hw F
  have h0 : (0:ℝ) ∈ Icc (0:ℝ) (1/2) := ⟨le_rfl, by norm_num⟩
  have hs {x w : ℝ} := side_sum sp hL ha ht U (x := x) (w := w)
  have hh := ((hs hx hw).sub (hs hx h0)).sub ((hs hb hw).sub (hs hb h0))
  rw [← Real.norm_eq_abs]
  refine le_trans (hh.norm_le_of_bounded (((hB.hasSum.mul_right D).mul_right w).mul_right |x-β|) ?_)
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      ((le_abs_self _).trans (le_add_of_nonneg_right zero_le_one)) hw.1) (abs_nonneg _))
  intro i
  let n := Auxiliary782.count i.1.1
  let c := (clockTest 1 w n - 1) * (pick sp (wavesW i)).re
  have hd y (hy : y ∈ Ioo a (t : ℝ)) := (h.diff i y hy.1.le).1
  have he (y : ℝ) : g i y * clockTest 1 w n * (pick sp (wavesW i)).re -
      g i y * clockTest 1 (0:ℝ) n * (pick sp (wavesW i)).re = g i y * c := by
    rw [show clockTest 1 (0:ℝ) n = 1 by simp [clockTest]]
    unfold c; ring
  rw [he,he,← Real.norm_eq_abs (x-β)]
  refine (convex_Ioo a (t:ℝ)).norm_image_sub_le_of_norm_deriv_le
    (f := fun y => g i y * c) (fun y hy => (hd y hy).mul_const _) ?_ hb hx
  intro y hy
  rw [deriv_mul_const (hd y hy),Real.norm_eq_abs,abs_mul]
  have ht' := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (hB' i y (Ioo_subset_Icc_self hy)) hD) hw.1
  refine le_trans ?_ ht'
  by_cases hz : g i y = 0
  · have hd' := (h.diff i y hy.1.le).2
    change |deriv (g i) y| ≤ _ * g i y at hd'
    rw [hz,mul_zero] at hd'
    unfold g at hd'
    simp [abs_nonpos_iff.mp hd',show sidesW L (fun _ => 1) U i y = 0 from hz]
  obtain ⟨hc,hn⟩ := hg i y hz
  have hgap := (test_gap hw n).trans (mul_le_mul_of_nonneg_left hn hw.1)
  unfold c
  rw [abs_mul]
  refine (mul_le_mul (h.diff i y hy.1.le).2
    (mul_le_mul hgap (pick_bound sp hc) (abs_nonneg _) (mul_nonneg hw.1 (h.nn i)))
    (by positivity) (mul_nonneg (mul_nonneg (score_nn hL ha) (h.nn i)) (h.pos i y))).trans_eq ?_
  unfold D; ring

private def raw (sp : Bool) (L : ℕ) (x w : ℝ) :=
  if sp then clockLabelledH L x.toNNReal Auxiliary783.f (clockTest 1 w)
  else ∫ N, clockTest 1 w N ∂clockMuH L x.toNNReal

private lemma raw_eq (sp : Bool) (hL : 1 ≤ L) (ha : 0 < a) (ht : (t : ℝ≥0∞) < criticalIntensity L)
    {x w : ℝ} (hx : x ∈ Ioo a (t : ℝ)) (hw : w ∈ Icc (0:ℝ) (1/2)) :
    raw sp L x w = side sp L (if sp then u₂ else u₁) x w -
      side sp L (if sp then u₁ else u₂) x w := by
  have hb := Auxiliary545.subcrit (show x.toNNReal ≤ t by simpa using Real.toNNReal_mono hx.2.le) ht
  let G U := total (sidesW L (clockTest 1 w) U) wavesW x
  have hc U : ContDiff ℝ 2 (G U) := (smoothW hL ha ht (test_mem hw) U hx).2.choose_spec.1
  have he : wave (clockLabelledMeasure L x.toNNReal) displacement
      (fun p => clockTest 1 w p.2.1) = G u₁ - G u₂ := funext fun k =>
    (tested_wave hb (test_mem hw) k).symm.trans (expansion hL ha ht (test_mem hw) hx k)
  cases sp
  · change (∫ N, clockTest 1 w N ∂clockMuH L x.toNNReal) = (G u₁ 0).re - (G u₂ 0).re
    have hh := congrArg (fun f : Space → ℂ => (f 0).re) he
    simp only [wave,inner_zero_left,Complex.ofReal_zero,mul_zero,Complex.exp_zero,one_mul,
      integral_complex_ofReal,Complex.ofReal_re,Pi.sub_apply,Complex.sub_re] at hh
    rw [← clockLabelledMeasure_map_clock hb,integral_map (measurable_of_countable _).aemeasurable
      (measurable_of_countable _).aestronglyMeasurable]
    exact hh
  have hp : 0 < (x.toNNReal : ℝ) := by rw [Real.coe_toNNReal _ (ha.trans hx.1).le]; exact ha.trans hx.1
  have := label_finite hb
  have hi : Integrable (fun p : Label => clockTest 1 w p.2.1) (clockLabelledMeasure L x.toNNReal) :=
    Integrable.of_bound (measurable_of_countable _).aestronglyMeasurable 1 (ae_of_all _ fun p => by
      rw [Real.norm_of_nonneg (test_mem hw _).1]; exact (test_mem hw _).2)
  have hl := (curvature (v := displacement) hi (fun p => (test_mem hw _).1)
    (raw_int hL hb hp (test_mem hw))).2
  rw [he,(hc u₁).contDiffAt.laplacian_sub (hc u₂).contDiffAt,Complex.sub_re] at hl
  exact (neg_eq_iff_eq_neg.mpr hl).symm.trans (neg_sub ..)

private lemma raw_var (sp : Bool) (hL : 1 ≤ L) (hp : 0 < β) (hb : (β : ℝ≥0∞) < criticalIntensity L) :
    ∃ C > (0 : ℝ), ∀ᶠ x in 𝓝 (β : ℝ), ∀ w ∈ Icc (0:ℝ) (1/2),
      |(raw sp L x w - raw sp L x 0) - (raw sp L β w - raw sp L β 0)| ≤ C * w * |x-β| := by
  obtain ⟨t,hbt,ht⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp hb
  obtain ⟨a,ha,ha'⟩ := exists_between (NNReal.coe_pos.mpr hp)
  have hβ : (β : ℝ) ∈ Ioo a (t : ℝ) := ⟨ha',by exact_mod_cast hbt⟩
  obtain ⟨C,hC,h⟩ := side_var sp hL ha ht (if sp then u₂ else u₁) hβ
  obtain ⟨D,hD,k⟩ := side_var sp hL ha ht (if sp then u₁ else u₂) hβ
  refine ⟨C+D,add_pos hC hD,?_⟩
  filter_upwards [isOpen_Ioo.mem_nhds hβ] with x hx w hw
  have h0 : (0:ℝ) ∈ Icc (0:ℝ) (1/2) := ⟨le_rfl,by norm_num⟩
  have eq {x w : ℝ} := raw_eq sp hL ha ht (x := x) (w := w)
  rw [eq hx hw,eq hx h0,eq hβ hw,eq hβ h0]
  specialize h x hx w hw
  specialize k x hx w hw
  rw [abs_le] at h k ⊢
  constructor <;> linarith only [h,k]
end

-- The two tests use the same change of clock scale.
theorem spatial_time_endpoint (hL : 1 ≤ L) (hp : 0 < β)
    (hb : (β : ℝ≥0∞) < criticalIntensity L) (hn : 1 ≤ clockScale L β)
    (hu : 0 < cycleUnitU L β 2) (hξ : 0 < xiSqReal L β) :
    let X (a z : ℝ) := clockX L a.toNNReal z
    (∀ z ∈ Ioc (0 : ℝ) (1/2),
      DifferentiableWithinAt ℝ (fun a => X a z) (Ici 0) β) →
    DifferentiableWithinAt ℝ (fun a => X a 0) (Ici 0) β ∧
    ContinuousWithinAt (fun z => timeDeriv L (fun a => X a z) β) (Ioi 0) 0 := by
  intro X hd
  let u (a : ℝ) := (clockScale L a.toNNReal)⁻¹
  let v (a : ℝ) := (cycleUnitU L a.toNNReal 2 * xiSqReal L a.toNNReal)⁻¹
  have hp' := NNReal.coe_pos.mpr hp
  have hb' : ENNReal.ofReal (β : ℝ) < criticalIntensity L := by simpa using hb
  have hξd : DifferentiableAt ℝ (fun a : ℝ => xiSqReal L a.toNNReal) (β : ℝ) := by
    have dx : DifferentiableAt ℝ (xiSqReal L) (β : ℝ) :=
      (Auxiliary645.diff_s2 hp' hb').div (Auxiliary645.diff_chi hp' hb') (chiReal_pos hb').ne'
    refine dx.congr_of_eventuallyEq ?_
    filter_upwards [Ici_mem_nhds hp'] with a ha
    rw [Real.coe_toNNReal _ ha]
  have hn' := zero_lt_one.trans_le hn
  have hdU : DifferentiableAt ℝ u (β : ℝ) := (scales_diff hL hp hb).1.inv (by
    simpa only [Real.toNNReal_coe] using hn'.ne')
  have hdV : DifferentiableAt ℝ v (β : ℝ) := ((scales_diff hL hp hb).2.mul hξd).inv (by
    simpa only [Pi.mul_apply, Real.toNNReal_coe] using (mul_pos hu hξ).ne')
  let vH (a : ℝ) := (ENNReal.ofReal (cycleUnitU L a.toNNReal 2)⁻¹).toReal
  have hu' : 0 < cycleUnitU L (β : ℝ).toNNReal 2 := by simpa using hu
  have hdH : DifferentiableAt ℝ vH (β : ℝ) := by
    have hd' := (scales_diff hL hp hb).2
    refine (hd'.inv hu'.ne').congr_of_eventuallyEq ?_
    filter_upwards [hd'.continuousAt.eventually (lt_mem_nhds hu')] with a ha
    exact ENNReal.toReal_ofReal (inv_nonneg.mpr (le_of_lt ha))
  obtain ⟨r, hr, hs, hh⟩ := exp_moments hL hb
  have hF : ContDiffAt ℝ 1 (raw true L β) 0 := by
    change ContDiffAt ℝ 1 (fun w : ℝ => clockLabelledH L (β : ℝ).toNNReal Auxiliary783.f (clockTest 1 w)) 0
    rw [Real.toNNReal_coe]
    exact weighted_c1 zero_lt_one hr distSq (fun p => p.2.1) (fun _ => sq_nonneg _) hs
  have hH : ContDiffAt ℝ 1 (raw false L β) 0 := by
    change ContDiffAt ℝ 1 (fun w : ℝ => ∫ N, clockTest 1 w N ∂clockMuH L (β : ℝ).toNNReal) 0
    rw [Real.toNNReal_coe]
    simpa only [one_mul] using
      weighted_c1 zero_lt_one hr (fun _ => 1) (fun N : ℕ => N) (fun _ => zero_le_one) hh
  have huv : 0 < u β := by simpa [u] using hn'
  have he (a z : ℝ) : X a z = v a * raw true L a (u a * z) -
      2 * (vH a * raw false L a (u a * z)) := by
    simp only [X,clockX,clockSigma,clockHTransform,clockH,integral_smul_measure,smul_eq_mul,
      raw,ite_true,Bool.false_eq_true,ite_false,v,vH,u,Auxiliary783.f,clockLabelledH,clockTest,
      RCLike.ofReal_real_eq_id,id_eq,inv_one,one_mul,div_eq_mul_inv,mul_comm]
  apply time_endpoint β.coe_nonneg hd _ L
  intro ε hε
  filter_upwards [scaled_variation hF hdU hdV huv (raw_var true hL hp hb) (ε/2) (by positivity),
    scaled_variation hH hdU hdH huv (raw_var false hL hp hb) (ε/4) (by positivity)] with z hσ hH'
  apply Eventually.filter_mono nhdsWithin_le_nhds
  filter_upwards [hσ, hH'] with a hσa hha
  rw [he, he, he, he]
  rw [abs_le] at hσa hha ⊢
  constructor <;> linarith only [hσa, hha]

theorem zero_limit {f t s : ℝ → ℝ} {R : ℝ}
    (hf : ContDiffAt ℝ 1 f 0) (ht : ContinuousWithinAt t (Set.Ioi 0) 0)
    (hs : ContinuousWithinAt s (Set.Ioi 0) 0)
    (he : ∀ z ∈ Set.Ioc (0 : ℝ) (1 / 2),
      |t z + (1 + z) * deriv f z + 2 * f z - 2 * ((f 0 - f z) / z) - s z| ≤ R) :
    |t 0 + (1 + (0 : ℝ)) * deriv f 0 + 2 * f 0 - 2 * (-deriv f 0) - s 0| ≤ R := by
  have hD : ContinuousAt (deriv f) 0 := (hf.derivWithin (m := 0) (by simp)).continuousAt
  have hq : Tendsto (fun z : ℝ => (f 0 - f z) / z) (𝓝[>] (0 : ℝ)) (𝓝 (-deriv f 0)) := by
    have h := ((hf.differentiableAt one_ne_zero).hasDerivAt.tendsto_slope_zero.mono_left
      (nhdsGT_le_nhdsNE _)).neg
    simpa only [zero_add, smul_eq_mul, div_eq_mul_inv, mul_comm, ← mul_neg, neg_sub] using h
  have h₁ : Tendsto (fun z : ℝ => 1 + z) (𝓝[>] (0 : ℝ)) (𝓝 (1 + 0)) :=
    tendsto_const_nhds.add nhdsWithin_le_nhds
  have h₂ := ((ht.tendsto.add (h₁.mul (hD.tendsto.mono_left nhdsWithin_le_nhds))).add
    ((hf.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).const_mul 2)).sub (hq.const_mul 2)
  refine le_of_tendsto (h₂.sub hs.tendsto).abs ?_
  filter_upwards [Ioc_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2)] with z hz
  exact he z hz

end Auxiliary1059
end Z6
