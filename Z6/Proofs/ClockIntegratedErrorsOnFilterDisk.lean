module

public import Mathlib
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.Defs.EntryStanding
public import Z6.Defs.Sec9
import Z6.Foundations.FlowVariables
import Z6.Assembly.StoppedPositiveLossBounds
import Z6.Assembly.ClockStoppedGrowthLowerBound
import Z6.Assembly.VolumeForcingIdentity
import Z6.Assembly.GForcingIdentity
import Z6.Proofs.SecondTwoEndDeficitPairMeanAux
import Z6.Proofs.SeparatedTripleContactInitialValue
import all Z6.Proofs.UniformDeficitPathErrorReduction
import all Z6.Proofs.ClockScalarForcingExpansions
import all Z6.Proofs.RankOnePathDeficitLossIdentities
import Z6.Proofs.ClockIntegratedErrorsOnFilterDiskAux
import Z6.Proofs.LargeContactLowFrequencyCap
import Z6.Proofs.ClockTransportIntegralsContDiffNearZero

/-! # Integrated clock errors on the filter disk -/

public section

open MeasureTheory Filter Set
open Z6.TreeWitnesses (Site)
open scoped NNReal ENNReal BigOperators ContDiff Topology

namespace Z6
namespace ClockIntegratedErrorsOnFilterDisk

noncomputable section

/-- Compact subcritical windows have bounded untested M mass by joint continuity at the zero test.
This bound depends on the window. -/
theorem compact_M_mass {L : ℕ} (hL : 1 ≤ L) {βs βt : ℝ≥0}
    (hs : 0 < βs) (hst : βs ≤ βt) (ht : (βt : ℝ≥0∞) < criticalIntensity L) :
    ∃ b ∈ Icc βs βt, ∀ x ∈ Icc βs βt,
      clockMTransform L x (0 : ℝ) ≤ clockMTransform L b (0 : ℝ) := by
  obtain ⟨ε, hε, _, _, hm, _⟩ :=
    clock_transport_integrals_contDiff_near_zero L hL βs βt hs hst ht
  have hmap : MapsTo (fun b : ℝ≥0 => (b, (0 : ℝ))) (Icc βs βt)
      (Icc βs βt ×ˢ Ioo (-ε) ε) := fun _ hx => ⟨hx, neg_neg_of_pos hε, hε⟩
  have hcont := hm.fst.comp (continuous_id.prodMk continuous_const).continuousOn hmap
  obtain ⟨b, hb, hmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hst) hcont
  exact ⟨b, hb, fun _ hx => hmax hx⟩

/-- Compactness suffices for both holomorphic extensions. The H estimate is uniform. Only the M
estimate uses the size of the maximum. -/
theorem disk_estimates {L : ℕ} {δ M_B c₀ : ℝ} {K K' : ℕ → ℝ} {T : ℝ}
    (hL : 1 ≤ L) (hl : c₀⁻¹ * entryJ L ≤ 1 / 8)
    (hE : EntryHistory L δ (max 2 M_B) c₀ K K' T)
    (hstop : ClockStoppedBounds L δ M_B (entryS0 L) T)
    {ℓ₀ : ℝ} {βs βt : ℝ≥0} (hst : βs ≤ βt)
    (ht : (βt : ℝ≥0∞) < criticalIntensity L)
    (hs : entryS0 L ≤ flowTime L βs) (hT : flowTime L βt ≤ T - 1) :
    let s := flowTime L βs
    let t := flowTime L βt
    F18.weightedTimeIntegral L s t (fun _ => 1) ≤ ℓ₀ →
    let h (z : ℂ) (b : ℝ≥0) := clockHTransform L b z - clockHProfile z
    let m (z : ℂ) (b : ℝ≥0) := clockMCirc L b z - clockMCircProfile z
    let integrate (f : ℝ≥0 → ℂ) :=
      Complex.mk (F18.weightedTimeIntegral L s t (fun b => (f b).re))
        (F18.weightedTimeIntegral L s t (fun b => (f b).im))
    let JH (z : ℂ) := integrate (h z)
    let JM (z : ℂ) := integrate (m z)
    let K₁ (z : ℂ) := 2 * ∫ r in (0 : ℝ)..1, (1 - (r : ℂ)) * clockRadialKernel z r
    let K₂ (z : ℂ) := 2 * ∫ r in (0 : ℝ)..1, (r : ℂ) * clockRadialKernel z r
    let EH (z : ℂ) := JH z - K₁ z * JH 0
    let EM (z : ℂ) := JM z - K₂ z * JM 0
    let D := Metric.closedBall (1 / 4 : ℂ) (1 / 8)
    let weight (b : ℝ) := flowLambda L b * (flowG L b * chiReal L b)
    IntervalIntegrable weight volume (βs : ℝ) (βt : ℝ) ∧
    (∀ z ∈ insert 0 D,
      (∀ b ∈ Set.Icc βs βt,
        Integrable (clockTest (clockScale L b) z) (clockH L b) ∧
        Integrable (clockTest (clockScale L b) z) (clockM L b)) ∧
      IntervalIntegrable (fun b => (weight b : ℂ) * h z b.toNNReal) volume (βs : ℝ) (βt : ℝ) ∧
      IntervalIntegrable (fun b => (weight b : ℂ) * m z b.toNNReal) volume (βs : ℝ) (βt : ℝ) ∧
      IntervalIntegrable (fun r => (1 - (r : ℂ)) * clockRadialKernel z r) volume 0 1 ∧
      IntervalIntegrable (fun r => (r : ℂ) * clockRadialKernel z r) volume 0 1) ∧
    AnalyticOnNhd ℂ EH D ∧ AnalyticOnNhd ℂ EM D ∧
    0 ≤ ℓ₀ ∧ (∀ z ∈ D, ‖EH z‖ ≤ 25 * ℓ₀) ∧
    ∃ b ∈ Icc βs βt, ∀ z ∈ D,
      ‖EM z‖ ≤ (5 * (clockMTransform L b (0 : ℝ) + 11)) * ℓ₀ := by
  intro s t hℓ h m integrate JH JM K₁ K₂ EH EM disk w
  let a : ℝ := βs
  let b : ℝ := βt
  let ν := volume.restrict (Ioc a b)
  have hab : a ≤ b := NNReal.coe_le_coe.mpr hst
  have hbc : ENNReal.ofReal b < criticalIntensity L := by simpa [b] using ht
  obtain ⟨_, ha', has, _⟩ := Auxiliary269.exists_entry_time hL
    ((ENNReal.coe_le_coe.mpr hst).trans_lt ht) hs
  have ha : 0 < a := by dsimp [a]; linarith
  obtain ⟨x₀, hx₀, hvolume⟩ := compact_M_mass hL (NNReal.coe_pos.mp ha) hst ht
  let A := clockMTransform L x₀ (0 : ℝ)
  have hA : 0 ≤ A := by
    simp only [A, clockMTransform, clockTest, zero_div, sub_zero, one_pow, integral_const,
      smul_eq_mul, mul_one]
    exact measureReal_nonneg
  have hwindow (x : ℝ≥0) (hx : x ∈ Icc βs βt) :
      (x : ℝ≥0∞) < criticalIntensity L ∧ entryS0 L ≤ flowTime L x ∧ flowTime L x ≤ T := by
    have hc := (ENNReal.coe_le_coe.mpr hx.2).trans_lt ht
    have hxs := Auxiliary269.time_mono hx.1 (susceptibility_lt_top hc).ne
    have hxt := Auxiliary269.time_mono hx.2 (susceptibility_lt_top ht).ne
    exact ⟨hc, hs.trans hxs, by linarith⟩
  have hscale (x : ℝ≥0) (hx : x ∈ Icc βs βt) : 1 / 4 ≤ clockScale L x :=
    let ⟨hc, hxleft, hxright⟩ := hwindow x hx
    scale_at hL hE hl hc hxleft hxright
  have hmass (x : ℝ≥0) (hx : x ∈ Icc βs βt) :
      clockH L x univ < ⊤ ∧ clockHTransform L x (0 : ℝ) ≤ 3 :=
    let ⟨hc, hl, hr⟩ := hwindow x hx
    stopped_H_mass hL hstop hc hl hr
  have hfinite (x : ℝ≥0) (hx : x ∈ Icc βs βt) : clockM L x univ < ⊤ :=
    finite_M_mass hL ((NNReal.coe_pos.mp ha).trans_le hx.1) (hwindow x hx).1
  obtain ⟨hw, hw₀⟩ := weight_int hL ha hab hbc
  have hw' : Integrable w ν := (intervalIntegrable_iff_integrableOn_Ioc_of_le hab).1 hw
  have hae : ∀ᵐ x ∂ν, x ∈ Ioc a b := ae_restrict_mem measurableSet_Ioc
  have hae' : ∀ᵐ x ∂ν, x.toNNReal ∈ Icc βs βt := by
    filter_upwards [hae] with x hx
    have hx₀ := Real.coe_toNNReal x (ha.le.trans hx.1.le)
    exact ⟨NNReal.coe_le_coe.mp (by rw [hx₀]; exact hx.1.le),
      NNReal.coe_le_coe.mp (by rw [hx₀]; exact hx.2)⟩
  have hwn : ∀ᵐ x ∂ν, 0 ≤ w x := hae.mono fun x hx => hw₀ x (Ioc_subset_Icc_self hx)
  let W := ∫ x, w x ∂ν
  have hW : 0 ≤ W := integral_nonneg_of_ae hwn
  have hWℓ : W ≤ ℓ₀ := by
    have he := weighted_interval hL ha hab hbc (fun _ => 1)
    rw [intervalIntegral.integral_of_le hab] at he
    simp only [mul_one] at he
    change (∫ x in Ioc a b, flowLambda L x * (flowG L x * chiReal L x)) ≤ _
    rw [← he]
    exact hℓ
  have hmassH (x : ℝ≥0) :
      clockHTransform L x (0 : ℝ) = (clockH L x).real univ := by simp [clockHTransform, clockTest]
  have hmassM (x : ℝ≥0) :
      clockMTransform L x (0 : ℝ) = (clockM L x).real univ := by simp [clockMTransform, clockTest]
  obtain ⟨hiH, haH⟩ := clock_weighted hw' hwn (μ := clockH L)
    (hae'.mono fun x hx => ⟨hscale _ hx, (hmass _ hx).1, hmassH _ ▸ (hmass _ hx).2⟩)
    (measurable_clock_measures L).1
  obtain ⟨hiM, haM⟩ := clock_weighted hw' hwn (μ := clockM L)
    (hae'.mono fun x hx => ⟨hscale _ hx, hfinite _ hx, hmassM _ ▸ hvolume _ hx⟩)
    (measurable_clock_measures L).2
  obtain ⟨hp, haHp, haMp⟩ := radial_profiles
  obtain ⟨hk₁, ha₁⟩ := radial_boundary (p := fun r => 1 - (r : ℂ)) (by fun_prop)
    (fun r hr => by
      rw [← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real,
        Real.norm_of_nonneg (sub_nonneg.mpr hr.2)]
      linarith [hr.1])
  obtain ⟨hk₂, ha₂⟩ := radial_boundary Complex.continuous_ofReal.measurable
    (fun r hr => by simpa [Complex.norm_real, Real.norm_of_nonneg hr.1] using hr.2)
  have hwc : Integrable (fun x => (w x : ℂ)) ν :=
    Complex.ofRealCLM.integrable_comp hw'
  let H (z : ℂ) := ∫ x, (w x : ℂ) * clockHTransform L x.toNNReal z ∂ν
  let M (z : ℂ) := ∫ x, (w x : ℂ) * clockMTransform L x.toNNReal z ∂ν
  have Hdata (z : ℂ) (hz : z ∈ insert 0 U) :
      Integrable (fun x => (w x : ℂ) * h z x.toNNReal) ν ∧
      JH z = H z - (W : ℂ) * clockHProfile z := by
    have hiHz : Integrable (fun x => (w x : ℂ) * clockHTransform L x.toNNReal z) ν :=
      (hiH z hz).1
    have ih := (hiHz.sub (hwc.mul_const (clockHProfile z))).congr
      (ae_of_all ν fun x => (mul_sub (w x : ℂ) (clockHTransform L x.toNNReal z)
        (clockHProfile z)).symm)
    refine ⟨ih, ?_⟩
    rw [show JH z = ∫ x in Ioc a b, (w x : ℂ) * h z x.toNNReal from
      integrate_parts hL ha hab hbc (f := h z) ih]
    simp only [h, mul_sub, H, W]
    rw [integral_sub hiHz (hwc.mul_const (clockHProfile z)), integral_mul_const,
      integral_complex_ofReal]
  have Mdata (z : ℂ) (hz : z ∈ insert 0 U) :
      Integrable (fun x => (w x : ℂ) * m z x.toNNReal) ν ∧
      JM z = M z - H z - (W : ℂ) * clockMCircProfile z := by
    have hiHz : Integrable (fun x => (w x : ℂ) * clockHTransform L x.toNNReal z) ν :=
      (hiH z hz).1
    have hiMz : Integrable (fun x => (w x : ℂ) * clockMTransform L x.toNNReal z) ν :=
      (hiM z hz).1
    have imh : Integrable (fun x => (w x : ℂ) * clockMTransform L x.toNNReal z -
        (w x : ℂ) * clockHTransform L x.toNNReal z) ν := hiMz.sub hiHz
    have im : Integrable (fun x => (w x : ℂ) * m z x.toNNReal) ν :=
      (imh.sub (hwc.mul_const (clockMCircProfile z))).congr (ae_of_all _ fun x => by
        simp only [m, clockMCirc, mul_sub, Pi.sub_apply])
    refine ⟨im, ?_⟩
    rw [show JM z = ∫ x in Ioc a b, (w x : ℂ) * m z x.toNNReal from
      integrate_parts hL ha hab hbc (f := m z) im]
    simp only [m, clockMCirc, mul_sub, M, H, W]
    rw [integral_sub imh (hwc.mul_const (clockMCircProfile z)), integral_sub hiMz hiHz,
      integral_mul_const, integral_complex_ofReal]
  have hJa : AnalyticOnNhd ℂ JH U :=
    (haH.sub (analyticOnNhd_const.mul haHp)).congr Metric.isOpen_ball
      (fun z hz => ((Hdata z (mem_insert_of_mem _ hz)).2).symm)
  have mJa : AnalyticOnNhd ℂ JM U :=
    ((haM.sub haH).sub (analyticOnNhd_const.mul haMp)).congr Metric.isOpen_ball
      (fun z hz => ((Mdata z (mem_insert_of_mem _ hz)).2).symm)
  have hjb (z : ℂ) (hz : z ∈ insert 0 U) :
      ‖JH z‖ ≤ 5 * W ∧ ‖JM z‖ ≤ (A + 11) * W := by
    have h₁ : ‖H z‖ ≤ 3 * W := (hiH z hz).2
    have h₂ : ‖M z‖ ≤ A * W := (hiM z hz).2
    have hp₁ := (hp z hz).1
    have hp₂ := (hp z hz).2
    have hnorm : ‖(W : ℂ)‖ = W := by simp [Complex.norm_real, Real.norm_of_nonneg hW]
    constructor
    · rw [(Hdata z hz).2]
      refine (norm_sub_le _ _).trans ?_
      rw [norm_mul, hnorm]
      nlinarith [mul_le_mul_of_nonneg_left hp₁ hW]
    · rw [(Mdata z hz).2]
      refine ((norm_sub_le (M z - H z) ((W : ℂ) * clockMCircProfile z)).trans
        (add_le_add_left (norm_sub_le (M z) (H z)) ‖(W : ℂ) * clockMCircProfile z‖)).trans ?_
      rw [norm_mul, hnorm]
      nlinarith [mul_le_mul_of_nonneg_left hp₂ hW]
  have hdisk : disk ⊆ U := disk_subset
  have hinsert : insert 0 disk ⊆ insert 0 U := insert_subset_insert hdisk
  have hbound {F B : ℂ → ℂ} {z : ℂ} {R : ℝ} (hR : 0 ≤ R)
      (hFz : ‖F z‖ ≤ R * W) (hF₀ : ‖F 0‖ ≤ R * W)
      (hBz : ‖B z‖ ≤ 4) : ‖F z - B z * F 0‖ ≤ (5 * R) * ℓ₀ := by
    calc
      _ ≤ ‖F z‖ + ‖B z‖ * ‖F 0‖ := by simpa only [norm_mul] using norm_sub_le (F z) (B z * F 0)
      _ ≤ R * W + 4 * (R * W) := add_le_add hFz
        (mul_le_mul hBz hF₀ (norm_nonneg _) (by norm_num))
      _ = (5 * R) * W := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hWℓ (by positivity)
  refine ⟨hw, fun z hz => ?_, (hJa.sub (ha₁.mul analyticOnNhd_const)).mono hdisk,
    (mJa.sub (ha₂.mul analyticOnNhd_const)).mono hdisk, hW.trans hWℓ, fun z hz => ?_,
    x₀, hx₀, fun z hz => ?_⟩
  · have hz' := hinsert hz
    refine ⟨fun x hx => ?_, (intervalIntegrable_iff_integrableOn_Ioc_of_le hab).2 (Hdata z hz').1,
      (intervalIntegrable_iff_integrableOn_Ioc_of_le hab).2 (Mdata z hz').1,
      (hk₁ z hz').1, (hk₂ z hz').1⟩
    constructor
    · let : IsFiniteMeasure (clockH L x) := ⟨(hmass x hx).1⟩
      exact clock_test_integrable (hscale x hx) hz'
    · let : IsFiniteMeasure (clockM L x) := ⟨hfinite x hx⟩
      exact clock_test_integrable (hscale x hx) hz'
  · have hz' := mem_insert_of_mem (0 : ℂ) (hdisk hz)
    have hz₀ : (0 : ℂ) ∈ insert 0 U := mem_insert _ _
    rw [show (25 : ℝ) = 5 * 5 by norm_num]
    exact hbound (by norm_num : (0 : ℝ) ≤ 5) (hjb z hz').1 (hjb 0 hz₀).1 (hk₁ z hz').2
  · have hz' := mem_insert_of_mem (0 : ℂ) (hdisk hz)
    have hz₀ : (0 : ℂ) ∈ insert 0 U := mem_insert _ _
    exact hbound (by positivity : 0 ≤ A + 11) (hjb z hz').2 (hjb 0 hz₀).2 (hk₂ z hz').2

/-- A bound for the untested M mass suffices uniformly in the endpoints, including intervals of zero
length. -/
theorem disk_bound_from_window_volume_mass {L : ℕ} {δ M_B c₀ : ℝ} {K K' : ℕ → ℝ} {T : ℝ}
    (hL : 1 ≤ L) (hl : c₀⁻¹ * entryJ L ≤ 1 / 8)
    (hE : EntryHistory L δ (max 2 M_B) c₀ K K' T)
    (hstop : ClockStoppedBounds L δ M_B (entryS0 L) T)
    {A ℓ₀ : ℝ} (hA : 0 < A) {βs βt : ℝ≥0} (hst : βs ≤ βt)
    (ht : (βt : ℝ≥0∞) < criticalIntensity L)
    (hs : entryS0 L ≤ flowTime L βs) (hT : flowTime L βt ≤ T - 1)
    (hvolume : ∀ b ∈ Icc βs βt, clockMTransform L b (0 : ℝ) ≤ A) :
    let s := flowTime L βs
    let t := flowTime L βt
    F18.weightedTimeIntegral L s t (fun _ => 1) ≤ ℓ₀ →
    let h (z : ℂ) (b : ℝ≥0) := clockHTransform L b z - clockHProfile z
    let m (z : ℂ) (b : ℝ≥0) := clockMCirc L b z - clockMCircProfile z
    let integrate (f : ℝ≥0 → ℂ) :=
      Complex.mk (F18.weightedTimeIntegral L s t (fun b => (f b).re))
        (F18.weightedTimeIntegral L s t (fun b => (f b).im))
    let JH (z : ℂ) := integrate (h z)
    let JM (z : ℂ) := integrate (m z)
    let K₁ (z : ℂ) := 2 * ∫ r in (0 : ℝ)..1, (1 - (r : ℂ)) * clockRadialKernel z r
    let K₂ (z : ℂ) := 2 * ∫ r in (0 : ℝ)..1, (r : ℂ) * clockRadialKernel z r
    let EH (z : ℂ) := JH z - K₁ z * JH 0
    let EM (z : ℂ) := JM z - K₂ z * JM 0
    let D := Metric.closedBall (1 / 4 : ℂ) (1 / 8)
    let weight (b : ℝ) := flowLambda L b * (flowG L b * chiReal L b)
    IntervalIntegrable weight volume (βs : ℝ) (βt : ℝ) ∧
    (∀ z ∈ insert 0 D,
      (∀ b ∈ Set.Icc βs βt,
        Integrable (clockTest (clockScale L b) z) (clockH L b) ∧
        Integrable (clockTest (clockScale L b) z) (clockM L b)) ∧
      IntervalIntegrable (fun b => (weight b : ℂ) * h z b.toNNReal) volume (βs : ℝ) (βt : ℝ) ∧
      IntervalIntegrable (fun b => (weight b : ℂ) * m z b.toNNReal) volume (βs : ℝ) (βt : ℝ) ∧
      IntervalIntegrable (fun r => (1 - (r : ℂ)) * clockRadialKernel z r) volume 0 1 ∧
      IntervalIntegrable (fun r => (r : ℂ) * clockRadialKernel z r) volume 0 1) ∧
    AnalyticOnNhd ℂ EH D ∧ AnalyticOnNhd ℂ EM D ∧
    (∀ z ∈ D, ‖EH z‖ ≤ (5 * (A + 11)) * ℓ₀ ∧ ‖EM z‖ ≤ (5 * (A + 11)) * ℓ₀) := by
  intro s t hℓ
  obtain ⟨hw, hi, hH, hM, hℓ₀, hEH, b, hb, hEM⟩ :=
    disk_estimates hL hl hE hstop hst ht hs hT hℓ
  refine ⟨hw, hi, hH, hM, fun z hz => ⟨(hEH z hz).trans ?_, (hEM z hz).trans ?_⟩⟩
  · exact mul_le_mul_of_nonneg_right (by linarith) hℓ₀
  · exact mul_le_mul_of_nonneg_right (by linarith only [hvolume b hb]) hℓ₀

end
end ClockIntegratedErrorsOnFilterDisk

set_option linter.unusedVariables false in
/-- For complex tests the same weighted integral is applied to the real and imaginary parts. The graph
records that holomorphy of the integrated errors is implicit. -/
theorem clock_integrated_errors_on_filter_disk_of_inputs
    (h_clock_stopped_masses_and_transport_errors :
      ∀ (Cb CopAbs : ℝ) (δ M_B c₀ Ce : ℝ) (K K' : ℕ → ℝ) (hδ : δ ≤ 1e-8) (hc₀ : 0 < c₀) (hc₀₁ : c₀ ≤ 1)
    (rowLoss rowDecay rowWindow rowPower rowWidth : ℝ),
    ∃ c > (0 : ℝ),
    ∃ τe₀ > (0 : ℝ), ∀ τe : ℝ, 0 < τe → τe ≤ τe₀ →
    ∀ (Klook : ℝ) (profileOrder rowContactOrder rowMomentOrder rowTailOrder : ℕ)
      (Re ae rowRadius rowThreshold rowCut CI Cweak Cop Cprofile Cmark : ℝ) (Cform : ℕ → ℝ)
      (rowCutConst rowPairConst rowTailConst rowPivotalConst rowSourceConst rowTraceConst
        rowSplitConst rowEnvelopeConst : ℝ),
    ∃ C > (0 : ℝ), ∃ L₀ : ℕ, ∀ L ≥ L₀, ∀ T : ℝ,
      EntryStanding L δ (max 2 M_B) c₀ K K' T
          Cb CopAbs Klook profileOrder Cop Cprofile Cmark Cform CI Cweak τe Re ae
          rowLoss rowDecay rowWindow rowPower rowWidth rowContactOrder rowMomentOrder rowTailOrder
          rowRadius rowThreshold rowCut rowCutConst rowPairConst rowTailConst rowPivotalConst
          rowSourceConst rowTraceConst rowSplitConst rowEnvelopeConst →
      ClockStoppedBounds L δ M_B (entryS0 L) T → EntryStrictVariance Ce L →
      ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
        entryS0 L ≤ flowTime L β → flowTime L β ≤ T →
        clockH L β Set.univ < ⊤ ∧ clockHTransform L β (0 : ℝ) ≤ 3 ∧
        (flowTime L β ≤ T - 1 →
          clockM L β Set.univ < ⊤ ∧ clockMTransform L β (0 : ℝ) ≤ C ∧
          ∀ z : ℝ, 0 < z → z ≤ 1 / 2 →
            let H (b : ℝ) (w : ℝ) := clockHTransform L b.toNNReal w
            let M (b : ℝ) (w : ℝ) := clockMTransform L b.toNNReal w
            let ez := clockTest (clockScale L β) z
            let lam := flowLambda L β
            DifferentiableAt ℝ (fun b => H b z) (β : ℝ) ∧
            DifferentiableAt ℝ (fun b => M b z) (β : ℝ) ∧
            DifferentiableAt ℝ (H β) z ∧ DifferentiableAt ℝ (M β) z ∧
            Integrable ez (clockH L β) ∧ Integrable ez (clockM L β) ∧
            Integrable (fun _ : ℕ => (1 : ℝ)) (clockH L β) ∧
            Integrable (fun _ : ℕ => (1 : ℝ)) (clockM L β) ∧
            Integrable (fun p : ℕ × ℕ × Site => ez p.1) (F18.sourceLaw L β) ∧
            Integrable (fun p : ℕ × ℕ × Site => (p.2.1 : ℝ) / zetaReal L β * ez p.1) (F18.sourceLaw L β) ∧
            ∃ ρ₁ ρ₂ : ℝ,
              timeDeriv L (fun b => H b z) β + (1 + z) * deriv (H β) z + H β z =
                2 * (H β 0 - H β z) / z + clockCycleSource L β ez + ρ₁ ∧
              timeDeriv L (fun b => M b z) β + (1 + z) * deriv (M β) z + 2 * M β z =
                2 * (M β 0 - M β z) / z + H β z + clockVolumeSource L β ez + ρ₂ ∧
              |ρ₁| ≤ C * lam ^ c ∧ |ρ₂| ≤ C * lam ^ c))
    (h_clock_integrated_scalar_transport :
      ∀ (Cb CopAbs : ℝ) (δ M_B c₀ : ℝ) (K K' : ℕ → ℝ) (hδ : δ ≤ 1e-8) (hc₀ : 0 < c₀) (hc₀₁ : c₀ ≤ 1) (q : ℕ)
    (hq : IsClockCutOrder q) (Ce : ℝ) (Cboundary : ℝ) (rowLoss rowDecay rowWindow rowPower rowWidth : ℝ),
    ∃ τe₀ > (0 : ℝ), ∀ τe : ℝ, 0 < τe → τe ≤ τe₀ →
    ∀ (earlyCut : ℝ) (earlyErr : ℝ) (Cfixed : ℝ),
    ∃ c > (0 : ℝ),
    ∀ (Klook : ℝ) (rowContactOrder rowMomentOrder rowTailOrder : ℕ)
      (Re ae rowRadius rowThreshold rowCut CI Cweak Cop Cprofile Cmark : ℝ) (Cform : ℕ → ℝ)
      (rowCutConst rowPairConst rowTailConst rowPivotalConst rowSourceConst rowTraceConst
        rowSplitConst rowEnvelopeConst : ℝ),
    ∀ profileOrder : ℕ, 1 ≤ profileOrder → ∃ C > (0 : ℝ), ∃ L₀ : ℕ, ∀ L ≥ L₀, ∀ T : ℝ,
      EntryStanding L δ (max 2 M_B) c₀ K K' T
          Cb CopAbs Klook profileOrder Cop Cprofile Cmark Cform CI Cweak τe Re ae
          rowLoss rowDecay rowWindow rowPower rowWidth rowContactOrder rowMomentOrder rowTailOrder
          rowRadius rowThreshold rowCut rowCutConst rowPairConst rowTailConst rowPivotalConst
          rowSourceConst rowTraceConst rowSplitConst rowEnvelopeConst →
      ClockStoppedBounds L δ M_B (entryS0 L) T →
      EntryStrictVariance Ce L →
      EntryPositiveLosses L →
      EntryFixedRank Cboundary (clockMaxRank q) (1 / 2) earlyCut earlyErr 1 Cfixed L →
      ∀ βs βt : ℝ≥0, βs ≤ βt → (βt : ℝ≥0∞) < criticalIntensity L →
        entryS0 L ≤ flowTime L βs → flowTime L βt ≤ T - 1 →
        let s := flowTime L βs
        let t := flowTime L βt
        let h (z : ℝ) (b : ℝ≥0) := clockHTransform L b z - clockHProfile z
        let m (z : ℝ) (b : ℝ≥0) := clockMCirc L b z - clockMCircProfile z
        let JH (z : ℝ) := F18.weightedTimeIntegral L s t (h z)
        let JM (z : ℝ) := F18.weightedTimeIntegral L s t (m z)
        let weight (b : ℝ) := flowLambda L b * (flowG L b * chiReal L b)
        let K₁ (z : ℝ) := 2 * ∫ r in (0 : ℝ)..1, (1 - r) * clockRadialKernel z r
        let K₂ (z : ℝ) := 2 * ∫ r in (0 : ℝ)..1, r * clockRadialKernel z r
        ∀ z ∈ Set.Icc (0 : ℝ) (1 / 2),
          IntervalIntegrable (fun b => weight b * h z b.toNNReal) volume (βs : ℝ) (βt : ℝ) ∧
          IntervalIntegrable (fun b => weight b * m z b.toNNReal) volume (βs : ℝ) (βt : ℝ) ∧
          DifferentiableAt ℝ JH z ∧ DifferentiableAt ℝ K₁ z ∧
          |JH z - K₁ z * JH 0| ≤ C * z * flowLambda L βs ^ c ∧
          |JM z - K₂ z * JM 0| ≤ C * z * flowLambda L βs ^ c ∧
          |deriv JH z - deriv K₁ z * JH 0| ≤ C * flowLambda L βs ^ c)
    (δ M_B c₀ Ce : ℝ) (K K' : ℕ → ℝ) (hδ : δ ≤ 1e-8)
    (hc₀ : 0 < c₀) (hc₀₁ : c₀ ≤ 1)
    (Cb CopAbs rowLoss rowDecay rowWindow rowPower rowWidth : ℝ) :
    ∃ τe₀ > (0 : ℝ), ∀ τe : ℝ, 0 < τe → τe ≤ τe₀ →
    ∀ (Klook : ℝ) (profileOrder rowContactOrder rowMomentOrder rowTailOrder : ℕ)
      (Re ae rowRadius rowThreshold rowCut CI Cweak Cop Cprofile Cmark : ℝ) (Cform : ℕ → ℝ)
      (rowCutConst rowPairConst rowTailConst rowPivotalConst rowSourceConst rowTraceConst
        rowSplitConst rowEnvelopeConst : ℝ),
    ∃ C > (0 : ℝ), ∃ L₀ : ℕ, ∀ L ≥ L₀, ∀ T : ℝ,
      EntryStanding L δ (max 2 M_B) c₀ K K' T
          Cb CopAbs Klook profileOrder Cop Cprofile Cmark Cform CI Cweak τe Re ae
          rowLoss rowDecay rowWindow rowPower rowWidth rowContactOrder rowMomentOrder rowTailOrder
          rowRadius rowThreshold rowCut rowCutConst rowPairConst rowTailConst rowPivotalConst
          rowSourceConst rowTraceConst rowSplitConst rowEnvelopeConst →
      ClockStoppedBounds L δ M_B (entryS0 L) T →
      EntryStrictVariance Ce L →
      ∀ (ℓ₀ : ℝ) (βs βt : ℝ≥0), βs ≤ βt → (βt : ℝ≥0∞) < criticalIntensity L →
        entryS0 L ≤ flowTime L βs → flowTime L βt ≤ T - 1 →
        let s := flowTime L βs
        let t := flowTime L βt
        F18.weightedTimeIntegral L s t (fun _ => 1) ≤ ℓ₀ →
        let h (z : ℂ) (b : ℝ≥0) := clockHTransform L b z - clockHProfile z
        let m (z : ℂ) (b : ℝ≥0) := clockMCirc L b z - clockMCircProfile z
        let integrate (f : ℝ≥0 → ℂ) :=
          Complex.mk (F18.weightedTimeIntegral L s t (fun b => (f b).re))
            (F18.weightedTimeIntegral L s t (fun b => (f b).im))
        let JH (z : ℂ) := integrate (h z)
        let JM (z : ℂ) := integrate (m z)
        let K₁ (z : ℂ) := 2 * ∫ r in (0 : ℝ)..1, (1 - (r : ℂ)) * clockRadialKernel z r
        let K₂ (z : ℂ) := 2 * ∫ r in (0 : ℝ)..1, (r : ℂ) * clockRadialKernel z r
        let EH (z : ℂ) := JH z - K₁ z * JH 0
        let EM (z : ℂ) := JM z - K₂ z * JM 0
        let D := Metric.closedBall (1 / 4 : ℂ) (1 / 8)
        let weight (b : ℝ) := flowLambda L b * (flowG L b * chiReal L b)
        IntervalIntegrable weight volume (βs : ℝ) (βt : ℝ) ∧
        (∀ z ∈ insert 0 D,
          (∀ b ∈ Set.Icc βs βt,
            Integrable (clockTest (clockScale L b) z) (clockH L b) ∧
            Integrable (clockTest (clockScale L b) z) (clockM L b)) ∧
          IntervalIntegrable (fun b => (weight b : ℂ) * h z b.toNNReal) volume (βs : ℝ) (βt : ℝ) ∧
          IntervalIntegrable (fun b => (weight b : ℂ) * m z b.toNNReal) volume (βs : ℝ) (βt : ℝ) ∧
          IntervalIntegrable (fun r => (1 - (r : ℂ)) * clockRadialKernel z r) volume 0 1 ∧
          IntervalIntegrable (fun r => (r : ℂ) * clockRadialKernel z r) volume 0 1) ∧
        AnalyticOnNhd ℂ EH D ∧ AnalyticOnNhd ℂ EM D ∧
        (∀ z ∈ D, ‖EH z‖ ≤ C * ℓ₀ ∧ ‖EM z‖ ≤ C * ℓ₀) := by
  have _ := h_clock_integrated_scalar_transport
  obtain ⟨_, _, τ₀, hτ₀, hm⟩ :=
    h_clock_stopped_masses_and_transport_errors Cb CopAbs δ M_B c₀ Ce K K' hδ hc₀ hc₀₁
      rowLoss rowDecay rowWindow rowPower rowWidth
  refine ⟨τ₀, hτ₀, ?_⟩
  intro τ hτ htau k o u v w R a S b d I W O P M F J D Y V A H X E
  obtain ⟨B, hB, N, hM⟩ :=
    hm τ hτ htau k o u v w R a S b d I W O P M F J D Y V A H X E
  obtain ⟨N', hsmall⟩ := Auxiliary269.exists_entryJ_small hc₀ (show (0 : ℝ) < 1 / 8 by norm_num)
  refine ⟨5 * (B + 11), by positivity, N + N' + 1, ?_⟩
  intro L hL T hE hstop hvar ℓ₀ βs βt hst ht hs hT
  have hL₁ : 1 ≤ L := by omega
  refine ClockIntegratedErrorsOnFilterDisk.disk_bound_from_window_volume_mass hL₁ (hsmall L (by omega) hL₁)
    hE.1 hstop hB hst ht hs hT ?_
  intro x hx
  have hc := (ENNReal.coe_le_coe.mpr hx.2).trans_lt ht
  have hxT := (Auxiliary269.time_mono hx.2 (susceptibility_lt_top ht).ne).trans hT
  exact ((hM L (by omega) T hE hstop hvar x hc
    (hs.trans (Auxiliary269.time_mono hx.1 (susceptibility_lt_top hc).ne))
    (by linarith only [hxT])).2.2 hxT).2.1

end Z6
