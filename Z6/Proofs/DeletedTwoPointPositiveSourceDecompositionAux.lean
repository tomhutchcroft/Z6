module

public import Mathlib
public import Z6.Defs.EntryStanding
public import Z6.Defs.Sec3
import Z6.Assembly.LambdaFlow
import Z6.Evolution.StoppedScalarRatios
import Z6.Evolution.StoppedReciprocalCoupling
import Z6.Evolution.StoppedHistoryComparisons
import Z6.Proofs.CriticalDistanceIntegralInLogTime
import Z6.Proofs.SmoothedPivotalGoodPartBoundAux2
import Z6.Proofs.LargeContactLowFrequencyCap
import all Z6.Proofs.ClockCorrectedBDerivativeAndError

/-!
# Combining exceptional kernels on a susceptibility interval

Use a stronger exponent for the block estimate so its error can be added to the incoming witness
after changing scale.
-/

public section

open MeasureTheory UnitAddTorus Filter Set
open scoped NNReal ENNReal Topology ComplexConjugate

namespace Z6.Auxiliary351

abbrev Site := Fin 6 → ℤ

private theorem norm_sq (f : Site → ℝ) :
    eLpNorm f 2 Measure.count ^ 2 = ∑' z, ‖f z‖ₑ ^ 2 := by
  have h := eLpNorm_nnreal_pow_eq_lintegral (μ := Measure.count) (p := (2 : ℝ≥0))
    (by norm_num) (measurable_of_countable f).aestronglyMeasurable
  simpa only [ENNReal.coe_ofNat, NNReal.coe_ofNat, ENNReal.rpow_two, lintegral_count] using h

private theorem norm_integral {μ : Measure ℝ} {f : ℝ → Site → ℝ} {R : ℝ≥0∞}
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

private theorem scaled_two (L : ℕ) (β : ℝ≥0) (f : Site → ℝ) :
    scaledNorm L β 2 f = ENNReal.ofReal (corrLength L β ^ 3) * eLpNorm f 2 Measure.count := by
  unfold scaledNorm
  rw [show (6 * (1 - (2 : ℝ≥0∞).toReal⁻¹)) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]

private theorem scaled_integral {L : ℕ} {β : ℝ≥0} {a x : ℝ} (ha : 0 ≤ a) (hx : 0 < x) (hax : a ≤ x)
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

private theorem scaled_mono {L : ℕ} {β : ℝ≥0} {g f : Site → ℝ}
    (hf : ∀ z, 0 ≤ f z) (hle : ∀ z, f z ≤ g z) :
    scaledNorm L β 2 f ≤ scaledNorm L β 2 g := by
  apply mul_le_mul_right
  apply eLpNorm_mono_real (measurable_of_countable f).aestronglyMeasurable
  exact fun z => (Real.norm_of_nonneg (hf z)).le.trans (hle z)

private theorem transfer {L : ℕ} {β γ : ℝ≥0} {d s A P W C : ℝ}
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

private theorem small (Cw : ℝ) {c : ℝ} (hc : 0 < c) :
    ∃ N : ℕ, ∀ L : ℕ, N ≤ L → 1 ≤ L → ∀ d : ℝ, 0 < d → d ≤ c⁻¹ * entryJ L →
      d ≤ 1 / 4 ∧ Cw * d * Real.log (1 / d) ≤ 1 / 2 := by
  have hlog : Tendsto (fun d : ℝ => Cw * d * Real.log (1 / d)) (𝓝[>] 0) (𝓝 0) := by
    simpa only [Real.rpow_one, one_div, Real.log_inv, mul_neg, mul_zero, neg_zero,
      mul_comm, mul_left_comm, mul_assoc] using
      ((tendsto_log_mul_rpow_nhdsGT_zero (r := 1) zero_lt_one).const_mul Cw).neg
  obtain ⟨η, hη, hs⟩ := mem_nhdsGT_iff_exists_Ioc_subset.mp
    (hlog.eventually_le_const (by norm_num : (0 : ℝ) < 1 / 2))
  obtain ⟨N, hN⟩ := Auxiliary269.exists_entryJ_small hc
    (show 0 < min (1 / 4) η from lt_min (by norm_num) hη)
  refine ⟨N, fun L hNL hL d hd hdj => ?_⟩
  obtain ⟨h1, h2⟩ := le_min_iff.mp (hdj.trans (hN L hNL hL))
  exact ⟨h1, hs ⟨hd, h2⟩⟩

private theorem window {L : ℕ} {W Cw : ℝ} {β : ℝ≥0}
    {d x : ℝ} (hx : 0 < x) (ht : flowTime L β = Real.log x)
    (hd : 0 < d) (hd4 : d ≤ 1 / 4)
    (he : Cw * d * Real.log (1 / d) ≤ 1 / 2)
    (hW : 0 < W)
    (hw : ∀ γ : ℝ≥0, γ ≤ β → flowTime L β - flowTime L γ ≤ W * Real.log (1 / d) →
      flowLambda L γ ≤ 2 * d ∧
      |xiSqReal L γ / (xiSqReal L β * Real.exp (-(flowTime L β - flowTime L γ))) - 1| ≤
        Cw * d * Real.log (1 / d))
    {γ : ℝ≥0} (hγβ : γ ≤ β)
    (hy : d ^ W * x ≤ chiReal L γ) :
    flowLambda L γ ≤ 2 * d ∧ d ^ W * corrLength L β ≤ 2 * corrLength L γ := by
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
  refine ⟨hs, ?_⟩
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

theorem scales {δ M c W P : ℝ} {K K' : ℕ → ℝ}
    (hc : 0 < c) (hc1 : c ≤ 1) (hW : 0 < W) :
    ∃ N : ℕ, ∀ L ≥ N, 1 ≤ L ∧ ∀ T : ℝ, EntryHistory L δ M c K K' T →
      ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
        entryS0 L ≤ flowTime L β → flowTime L β ≤ T →
        let d := flowLambda L β
        let x := chiReal L β
        0 < d ∧ d ≤ 1 / 4 ∧ 32 * 2 ^ (P + 1 + W * 3) * d ≤ 1 ∧
        0 < x ∧ 0 < corrLength L β ∧
        ∀ γ : ℝ≥0, γ ≤ β → entryS0 L / 2 ≤ flowTime L γ → d ^ W * x ≤ chiReal L γ →
          0 < flowLambda L γ ∧ flowLambda L γ ≤ 2 * d ∧
          d ^ W * corrLength L β ≤ 2 * corrLength L γ := by
  have scalar := stopped_scalar_ratios_of_inputs (fun _ hL _ hb h => lambda_flow hL hb h)
  obtain ⟨Cw, -, Nw, hw⟩ := stopped_history_comparisons_of_inputs
    stopped_reciprocal_coupling scalar W hW.le δ M c K K' hc hc1
  obtain ⟨N, hn⟩ := small Cw hc
  obtain ⟨Np, hp⟩ := Auxiliary269.exists_entryJ_small hc
    (show 0 < 1 / (32 * 2 ^ (P + 1 + W * 3)) by positivity)
  refine ⟨max (max N Np) (max 1 Nw), ?_⟩
  intro L h
  have hL : 1 ≤ L := by omega
  refine ⟨hL, ?_⟩
  intro T hist β hβ ht hT d x
  obtain ⟨hb, hdj⟩ := Auxiliary269.lambda_le_of_stopped hL hist hβ ht hT
  have hb' : ENNReal.ofReal (β : ℝ) < criticalIntensity L := by simpa using hβ
  have hd : 0 < d := flowLambda_pos hL (by linarith only [hb]) hb'
  have hx : 0 < x := chiReal_pos hb'
  obtain ⟨hd4, he⟩ := hn L (by omega) hL d hd hdj
  refine ⟨hd, hd4, ?_, hx, ?_, ?_⟩
  · rw [mul_comm]
    exact (le_div_iff₀ (by positivity)).mp (hdj.trans (hp L (by omega) hL))
  · exact Real.sqrt_pos.2 ((div_pos_iff_of_pos_right hx).mp (flowS_pos hL (by linarith only [hb]) hb'))
  · intro γ hγβ hentry hy
    have hγ := (ENNReal.coe_le_coe.mpr hγβ).trans_lt hβ
    have hγ0 : 0 < (γ : ℝ) := by
      by_contra! hn
      rw [hn.antisymm γ.coe_nonneg, Auxiliary745.flowTime_zero] at hentry
      linarith only [hentry, Auxiliary269.one_le_entryS0 hL]
    have hw' := hw L (by omega) T hist β hβ ht hT
    exact ⟨flowLambda_pos hL hγ0 (by simpa using hγ), window hx rfl hd hd4 he hW
      (fun b h₁ h₂ => ⟨(hw' b h₁ h₂).1, (hw' b h₁ h₂).2.2.1⟩) hγβ hy⟩

theorem inverse_eq {L : ℕ} (hL : 1 ≤ L) {β b c : ℝ≥0}
    (hβ : (β : ℝ≥0∞) < criticalIntensity L) (hb : b ≤ β) (hc : c ≤ β)
    (he : chiReal L b = chiReal L c) : b = c :=
  NNReal.coe_injective ((Auxiliary745.chi_strictMonoOn hL).1.injOn
    (Auxiliary745.coe_mem hL ((ENNReal.coe_le_coe.mpr hb).trans_lt hβ))
    (Auxiliary745.coe_mem hL ((ENNReal.coe_le_coe.mpr hc).trans_lt hβ)) he)

theorem major_meas {a x : ℝ} {B : ℝ → ℝ≥0} (hc : ContinuousOn B (Icc a x))
    (L : ℕ) (A : ℝ) (z : Site) :
    AEMeasurable (fun y => A * Real.log (1 / flowLambda L (B y)) ^ 4 *
      markedKernel L (B y) z) (volume.restrict (Ioc a x)) := by
  have hm : Measurable fun b => volumeMarkedTwoPoint L b z := by
    simp only [volumeMarkedTwoPoint, ← lintegral_indicator (measurableSet_mem_cluster z)]
    exact Auxiliary733.meas_lintegral L (measurable_encard_cluster.indicator (measurableSet_mem_cluster z))
  have hn : Measurable fun b => volumeMoment L b 2 :=
    Auxiliary733.meas_lintegral L (measurable_encard_cluster.pow_const 2)
  have hl := (Auxiliary733.meas_lambda L).comp NNReal.continuous_coe.measurable
  exact (measurable_const.mul (((measurable_const.div hl).log).pow_const 4) |>.mul
    (hm.ennreal_toReal.div hn.ennreal_toReal)).comp_aemeasurable
      ((hc.mono Ioc_subset_Icc_self).aemeasurable measurableSet_Ioc)

theorem stitch {a x : ℝ} (ha : 0 < a) (hax : a ≤ x) {f : ℝ → ℝ}
    (h : ∀ z ∈ Icc a x, ∀ l ∈ Icc (max a (z / 2)) z,
      IntervalIntegrable f volume l z) : IntervalIntegrable f volume a x := by
  suffices aux : ∀ n : ℕ, ∀ z ∈ Icc a x, z ≤ (n + 1 : ℝ) * a →
      IntervalIntegrable f volume a z by
    obtain ⟨n, hn⟩ := exists_nat_gt (x / a)
    exact aux n x ⟨hax, le_rfl⟩ (by linarith [(div_lt_iff₀ ha).mp hn])
  intro n
  induction n with
  | zero =>
    intro z hz hle
    norm_num at hle
    rw [hle.antisymm hz.1]
  | succ n ih =>
    intro z hz hle
    push_cast at hle
    have hz' := hz.1
    have hu : max a (z / 2) ≤ z := max_le hz' (by linarith)
    exact (ih _ ⟨le_max_left _ _, hu.trans hz.2⟩ (max_le
      (by nlinarith [Nat.cast_nonneg (α := ℝ) n])
      (by nlinarith [Nat.cast_nonneg (α := ℝ) n]))).trans (h z hz _ ⟨le_rfl, hu⟩)

-- Only the values where both the source and the majorant are positive
-- influence the proportional split.
private noncomputable def extra (b m d r : ℝ) : ℝ :=
  if b = 0 ∨ m = 0 then 0 else r * d

private theorem recover {b m d r E : ℝ} (hm : 0 ≤ m) (hd : 0 ≤ d) (hE : 0 < E) :
    let F := E * b
    let G := E * (b * (m / (m + d)))
    E * extra b m d r = ((F - G) / G) * (E * (r * m)) := by
  dsimp only [extra]
  split
  · next h => rcases h with h | h <;> simp [h]
  · next h =>
      obtain ⟨hb, hm'⟩ := not_or.mp h
      have hmd := add_pos_of_pos_of_nonneg (hm.lt_of_ne (Ne.symm hm')) hd
      field_simp
      ring

private theorem extra_bounds {b m d r : ℝ} (hd : 0 ≤ d) (hr : 0 < r) :
    0 ≤ extra b m d r ∧ extra b m d r ≤ r * d := by
  unfold extra
  split <;> simp [mul_nonneg hr.le hd]

private theorem good_le {E b m i d r : ℝ} (hE : 0 < E) (hb : 0 ≤ b)
    (hm : 0 ≤ m) (hi : 0 ≤ i) (hd : 0 ≤ d) (hr : 0 < r) :
    let n := r * m
    let e := i + extra b m d r
    0 ≤ E * (b * (n / (n + e))) ∧
      E * (b * (n / (n + e))) ≤ E * (b * (m / (m + d))) := by
  have := (extra_bounds (b := b) (m := m) hd hr).1
  dsimp only
  refine ⟨by positivity, ?_⟩
  by_cases h : b = 0 ∨ m = 0
  · rcases h with h | h <;> simp [h]
  have hm' := hm.lt_of_ne (Ne.symm (not_or.mp h).2)
  simp only [extra, h, ↓reduceIte]
  apply mul_le_mul_of_nonneg_left _ hE.le
  apply mul_le_mul_of_nonneg_left _ hb
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith only [mul_nonneg hm hi]

private theorem scaled_add {L : ℕ} {β : ℝ≥0} {f g : Site → ℝ} {C I t : ℝ}
    (hI : 0 < I) (hC : 2 * I ≤ C) (ht : 0 ≤ t)
    (hf : scaledNorm L β 2 f ≤ ENNReal.ofReal (I * t))
    (hg : scaledNorm L β 2 g ≤ ENNReal.ofReal (C / 2 * t)) :
    scaledNorm L β 2 (fun v => f v + g v) ≤ ENNReal.ofReal (C * t) := by
  have hc : 0 < C := by linarith
  have hadd : scaledNorm L β 2 (f + g) ≤ scaledNorm L β 2 f + scaledNorm L β 2 g := by
    unfold scaledNorm
    rw [← mul_add]
    exact mul_le_mul_right (eLpNorm_add_le (by norm_num)) _
  refine (hadd.trans (add_le_add hf hg)).trans ?_
  rw [← ENNReal.ofReal_add (by positivity) (by positivity), ← add_mul]
  exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (by linarith) ht)

private theorem bounded_integrable {L : ℕ} {β : ℝ≥0} {a x R : ℝ} (hax : a ≤ x)
    (hξ : 0 < corrLength L β) (hR : 0 ≤ R) {f : ℝ → Site → ℝ}
    (hb : ∀ y ∈ Icc a x, scaledNorm L β 2 (f y) ≤ ENNReal.ofReal R)
    (v : Site) (hm : AEMeasurable (fun y => f y v) (volume.restrict (Ioc a x))) :
    IntervalIntegrable (fun y => f y v) volume a x := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hax]
  have hc : 0 < corrLength L β ^ 3 := by positivity
  refine (integrable_const (R / corrLength L β ^ 3)).mono' hm.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with y hy
  have h := hb y (Ioc_subset_Icc_self hy)
  rw [scaled_two] at h
  have hv : ‖f y v‖ₑ ≤ eLpNorm (f y) 2 Measure.count := by
    apply (ENNReal.rpow_le_rpow_iff (by norm_num : (0 : ℝ) < 2)).mp
    rw [ENNReal.rpow_two, ENNReal.rpow_two, norm_sq]
    exact le_tsum ( fun z => ‖f y z‖ₑ ^ 2) v
  have hh := (mul_le_mul_right hv _).trans h
  rw [← ofReal_norm, ← ENNReal.ofReal_mul hc.le, ENNReal.ofReal_le_ofReal_iff hR] at hh
  rw [le_div_iff₀ hc, mul_comm]
  exact hh

private theorem meas_extra {a x r : ℝ} {E b m d : ℝ → ℝ} (hax : a ≤ x)
    (hE : ContinuousOn E (Icc a x)) (hm : AEMeasurable m (volume.restrict (Ioc a x)))
    (hn : ∀ y ∈ Icc a x, 0 < E y ∧ 0 ≤ m y ∧ 0 ≤ d y)
    (hf : IntervalIntegrable (fun y => E y * b y) volume a x)
    (hg : IntervalIntegrable (fun y => E y * (b y * (m y / (m y + d y)))) volume a x) :
    AEMeasurable (fun y => E y * extra (b y) (m y) (d y) r) (volume.restrict (Ioc a x)) := by
  have hF := ((intervalIntegrable_iff_integrableOn_Ioc_of_le hax).mp hf).aemeasurable
  have hG := ((intervalIntegrable_iff_integrableOn_Ioc_of_le hax).mp hg).aemeasurable
  have he := (hE.mono Ioc_subset_Icc_self).aemeasurable (μ := volume) measurableSet_Ioc
  refine (((hF.sub hG).div hG).mul (he.mul ((aemeasurable_const (b := r)).mul hm))).congr ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with y hy
  obtain ⟨he, hm, hd⟩ := hn y (Ioc_subset_Icc_self hy)
  exact (recover hm hd he).symm

private theorem good_int {a x : ℝ} {E b n e g : ℝ → ℝ} (hax : a ≤ x)
    (hE : ContinuousOn E (Icc a x)) (hm : AEMeasurable n (volume.restrict (Ioc a x)))
    (hn : ∀ y ∈ Icc a x, 0 < E y ∧ 0 ≤ E y * (b y * (n y / (n y + e y))) ∧
      E y * (b y * (n y / (n y + e y))) ≤ g y)
    (hf : IntervalIntegrable (fun y => E y * b y) volume a x)
    (hi : IntervalIntegrable (fun y => E y * e y) volume a x)
    (hg : IntervalIntegrable g volume a x) :
    IntervalIntegrable (fun y => E y * (b y * (n y / (n y + e y)))) volume a x := by
  have hF := ((intervalIntegrable_iff_integrableOn_Ioc_of_le hax).mp hf).aemeasurable
  have hI := ((intervalIntegrable_iff_integrableOn_Ioc_of_le hax).mp hi).aemeasurable
  have he := (hE.mono Ioc_subset_Icc_self).aemeasurable (μ := volume) measurableSet_Ioc
  apply hg.mono_fun
  · rw [uIoc_of_le hax]
    refine (hF.mul (hm.div (hm.add (hI.div he)))).aestronglyMeasurable.congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with y hy
    simp only [Pi.mul_apply, Pi.div_apply, Pi.add_apply]
    rw [mul_div_cancel_left₀ _ (hn y (Ioc_subset_Icc_self hy)).1.ne', mul_assoc]
  · rw [uIoc_of_le hax]
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with y hy
    obtain ⟨-, hp, hl⟩ := hn y (Ioc_subset_Icc_self hy)
    exact (Real.norm_of_nonneg hp).le.trans (hl.trans (le_abs_self _))

private theorem extra_norm {L : ℕ} {β γ : ℝ≥0} {C A s d P W : ℝ}
    (hC : 0 < C) (hA : 0 < A) (hP : 0 < P) (hW : 0 < W)
    (hd : 0 < d) (hd4 : d ≤ 1 / 4) (hsmall : 32 * 2 ^ (P + 1 + W * 3) * d ≤ 1)
    (hs : 0 < s) (hsd : s ≤ 2 * d) (hξ : d ^ W * corrLength L β ≤ 2 * corrLength L γ)
    {g f E : Site → ℝ} (hf : ∀ v, 0 ≤ f v ∧ f v ≤ C / A * g v)
    (hE : ∀ v, 0 < E v ∧ E v ≤ 2)
    (hg : scaledNorm L γ 2 g ≤ ENNReal.ofReal (A * s ^ (P + 1 + W * 3))) :
    scaledNorm L γ 2 f ≤ ENNReal.ofReal (C / 2 * s ^ P) ∧
    scaledNorm L β 2 (fun v => E v * f v) ≤ ENNReal.ofReal (C / 2 * d ^ (P - W / 2)) := by
  have hfg : scaledNorm L γ 2 f ≤ ENNReal.ofReal (C * s ^ (P + 1 + W * 3)) := by
    refine (scaled_mono (g := (C / A) • g) (fun v => (hf v).1) (fun v => (hf v).2)).trans ?_
    have hr := div_pos hC hA
    rw [scaledNorm, eLpNorm_const_smul, Real.eNorm_eq_ofReal hr.le, mul_left_comm]
    refine (mul_le_mul_right hg _).trans_eq ?_
    rw [← ENNReal.ofReal_mul hr.le, ← mul_assoc, div_mul_cancel₀ _ hA.ne']
  constructor
  · refine hfg.trans (ENNReal.ofReal_le_ofReal ?_)
    have hs' : s ≤ 1 / 2 := by linarith
    have hh := Real.rpow_le_rpow_of_exponent_ge hs (show s ≤ 1 by linarith)
      (show P + 1 ≤ P + 1 + W * 3 by linarith)
    rw [Real.rpow_add hs P 1, Real.rpow_one] at hh
    calc
      _ ≤ C * (s ^ P * (1 / 2)) := mul_le_mul_of_nonneg_left (hh.trans (by gcongr)) hC.le
      _ = _ := by ring
  · refine (transfer hd (by linarith) hs hsd hξ hC (by positivity : 0 < P + 1) hW le_rfl
      (fun v => mul_nonneg (hE v).1.le (hf v).1)
      (fun v => mul_le_mul_of_nonneg_right (hE v).2 (hf v).1) hfg).trans ?_
    apply ENNReal.ofReal_le_ofReal
    rw [show P + 1 - W / 2 = 1 + (P - W / 2) by ring, Real.rpow_add hd, Real.rpow_one]
    calc
      _ = C / 2 * d ^ (P - W / 2) * (32 * 2 ^ (P + 1 + W * 3) * d) := by ring
      _ ≤ _ := mul_le_of_le_one_right (by positivity) hsmall

/-- Merge the two errors in a single row. The stronger block exponent pays for
the change of scale, including the propagation factor. -/
theorem merge {L : ℕ} {β : ℝ≥0} {B : ℝ → ℝ≥0} {a x d C A I P W : ℝ}
    (ha : 0 < a) (hax : a ≤ x) (hξ : 0 < corrLength L β)
    (hA : 0 < A) (hI : 0 < I) (hC : 2 * I ≤ C) (hP : 0 < P) (hW : 0 < W)
    (hd : 0 < d) (hd4 : d ≤ 1 / 4) (hsmall : 32 * 2 ^ (P + 1 + W * 3) * d ≤ 1)
    (hw : ∀ y ∈ Icc a x, 0 < flowLambda L (B y) ∧ flowLambda L (B y) ≤ 2 * d ∧
        d ^ W * corrLength L β ≤ 2 * corrLength L (B y))
    (E b m : Site → ℝ → ℝ) (i g : ℝ → Site → ℝ)
    (hm : ∀ v, AEMeasurable (m v) (volume.restrict (Ioc a x)))
    (hE : ∀ v, ContinuousOn (E v) (Icc a x))
    (hF : ∀ v, IntervalIntegrable (fun y => E v y * b v y) volume a x)
    (hG : ∀ v, IntervalIntegrable
      (fun y => E v y * (b v y * (m v y / (m v y + g y v)))) volume a x)
    (hn : ∀ v, ∀ y ∈ Icc a x, (0 < E v y ∧ E v y ≤ 2) ∧ 0 ≤ b v y ∧ 0 ≤ m v y)
    (hi : ∀ y ∈ Icc a x, (∀ v, 0 ≤ i y v) ∧ scaledNorm L (B y) 2 (i y) ≤
      ENNReal.ofReal (I * flowLambda L (B y) ^ P))
    (hg : ∀ y ∈ Icc a x, (∀ v, 0 ≤ g y v) ∧ scaledNorm L (B y) 2 (g y) ≤
      ENNReal.ofReal (A * flowLambda L (B y) ^ (P + 1 + W * 3)))
    (hi' : (∀ v, IntervalIntegrable (fun y => E v y * i y v) volume a x) ∧
      scaledNorm L β 2 (fun v => x⁻¹ * ∫ y in a..x, E v y * i y v) ≤
        ENNReal.ofReal (I * d ^ (P - W / 2))) :
    ∃ e : ℝ → Site → ℝ,
      (∀ y ∈ Icc a x, (∀ v, i y v ≤ e y v) ∧ scaledNorm L (B y) 2 (e y) ≤
        ENNReal.ofReal (C * flowLambda L (B y) ^ P)) ∧
      ((∀ v, IntervalIntegrable (fun y => E v y * e y v) volume a x) ∧
        scaledNorm L β 2 (fun v => x⁻¹ * ∫ y in a..x, E v y * e y v) ≤
          ENNReal.ofReal (C * d ^ (P - W / 2))) ∧
      (∀ v, x⁻¹ * (∫ y in a..x, E v y * i y v) ≤ x⁻¹ * ∫ y in a..x, E v y * e y v) ∧
      ∀ v, let n := fun y => C / A * m v y
           let F := fun y => E v y * (b v y * (n y / (n y + e y v)))
           IntervalIntegrable F volume a x ∧
           ∀ y ∈ Icc a x, F y ≤ E v y * (b v y * (m v y / (m v y + g y v))) := by
  have hx := ha.trans_le hax
  have hc : 0 < C := by linarith only [hI, hC]
  have hr := div_pos hc hA
  let f := fun y v => extra (b v y) (m v y) (g y v) (C / A)
  let e := fun y v => i y v + f y v
  have hf (y) (hy : y ∈ Icc a x) (v) : 0 ≤ f y v ∧ f y v ≤ C / A * g y v :=
    extra_bounds ((hg y hy).1 v) hr
  have hnorm (y) (hy : y ∈ Icc a x) := extra_norm hc hA hP hW hd hd4 hsmall
    (hw y hy).1 (hw y hy).2.1 (hw y hy).2.2 (hf y hy) (fun v => (hn v y hy).1) (hg y hy).2
  have hfi (v) : IntervalIntegrable (fun y => E v y * f y v) volume a x :=
    bounded_integrable hax hξ (by positivity : 0 ≤ C / 2 * d ^ (P - W / 2))
      (f := fun y v => E v y * f y v) (fun y hy => (hnorm y hy).2) v
      (meas_extra hax (hE v) (hm v) (fun y hy =>
        ⟨(hn v y hy).1.1, (hn v y hy).2.2, (hg y hy).1 v⟩) (hF v) (hG v))
  have hei (v) : IntervalIntegrable (fun y => E v y * e y v) volume a x := by
    simp only [e, mul_add]
    exact (hi'.1 v).add (hfi v)
  have hle (y) (hy : y ∈ Icc a x) (v) : i y v ≤ e y v := le_add_of_nonneg_right (hf y hy v).1
  refine ⟨e, fun y hy => ⟨hle y hy, scaled_add hI hC (Real.rpow_pos_of_pos (hw y hy).1 P).le
    (hi y hy).2 (hnorm y hy).1⟩, ⟨hei, ?_⟩, ?_, ?_⟩
  · have htot := scaled_integral ha.le hx hax (f := fun y v => E v y * f y v)
      hfi (fun y hy => (hnorm y hy).2)
    refine le_trans (le_of_eq ?_) (scaled_add hI hC (Real.rpow_pos_of_pos hd _).le hi'.2 htot)
    congr 1
    funext v
    simp only [e, mul_add, intervalIntegral.integral_add (hi'.1 v) (hfi v)]
  · intro v
    exact mul_le_mul_of_nonneg_left (intervalIntegral.integral_mono_on hax (hi'.1 v) (hei v)
      (fun y hy => mul_le_mul_of_nonneg_left (hle y hy v) (hn v y hy).1.1.le)) (by positivity)
  · intro v
    have hh (y) (hy : y ∈ Icc a x) := good_le (hn v y hy).1.1 (hn v y hy).2.1
      (hn v y hy).2.2 ((hi y hy).1 v) ((hg y hy).1 v) hr
    exact ⟨good_int hax (hE v) (aemeasurable_const.mul (hm v))
      (fun y hy => ⟨(hn v y hy).1.1, hh y hy⟩) (hF v) (hei v) (hG v),
      fun y hy => (hh y hy).2⟩

end Z6.Auxiliary351
