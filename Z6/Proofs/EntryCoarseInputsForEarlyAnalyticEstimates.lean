module

public import Mathlib
public import Z6.Combinatorics.PivotalMonotone
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.Defs.Frontier
public import Z6.Defs.Sec2
public import Z6.Defs.Sec7
public import Z6.Defs.Sec8
public import Z6.External.Russo
public import Z6.Foundations.EntryParameters
import Z6.Assembly.BetaLeFlowB
import Z6.Assembly.DeficitPositivity
import Z6.Assembly.EntryWalkInitialBounds
import Z6.Assembly.FlowGFlowVBounds
import Z6.Model.CriticalFinite
import all Z6.Proofs.EntryCoarseBootstrapSetup
import Z6.Proofs.ContinuationFiniteCatalogueChoiceOrderAux
import Z6.Proofs.ContinuationSuppliesSpatialTransportWindowsAux
import Z6.Proofs.CriticalDistanceIntegralInLogTime
import Z6.Proofs.EntryDyadicPositivePiecesAux4
import Z6.Proofs.EntryStoppedFourierEnvelopeFromLogisticAux2
import Z6.Proofs.EntryWalkInitialScalarLimits

/-! # Coarse inputs for early analytic estimates -/

public section

open Classical
open Filter MeasureTheory UnitAddTorus
open MeasureTheory Filter Set UnitAddTorus
open MeasureTheory UnitAddTorus Filter Set
open scoped DiscreteConvolution NNReal ENNReal Topology
open scoped NNReal ENNReal DiscreteConvolution Topology ComplexConjugate
open scoped NNReal ENNReal Topology ComplexConjugate

namespace Z6

private theorem margin {B K : ℝ} (hK : 0 ≤ K) :
    ∀ᶠ L : ℕ in atTop,
      B * entryR L ≤ entryS0 L / 32 - K * Real.log (1 / entryJ L) := by
  filter_upwards [eventually_ge_atTop 1,
    tendsto_log_rangeCount.eventually_ge_atTop (32 * (B + K))]
    with L hL hlarge
  have hR : 32 * (B + K) ≤ entryR L := by rw [entryR_eq]; linarith
  have hH : Real.log (1 / entryJ L) ≤ entryR L := by rw [entryR, one_div]; linarith
  rw [entryS0]
  linarith [mul_le_mul_of_nonneg_left hH hK,
    mul_le_mul_of_nonneg_right hR (zero_le_one.trans (one_le_entryR hL))]

private theorem small_parameters (W : ℝ) (hW : 0 < W) :
    ∀ᶠ L : ℕ in atTop, entryJ L * entryR L ^ 2 ≤ 1 ∧
      W * entryJ L * Real.log (1 / entryJ L) ≤ 1 / 2 := by
  filter_upwards [eventually_ge_atTop 1,
    (Auxiliary616.tendsto_mul_entryJ_entryR_pow_four 1).eventually (gt_mem_nhds zero_lt_one),
    (Auxiliary616.tendsto_mul_entryJ_entryR_pow_four W).eventually
      (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))] with L hL h₁ h₂
  have hR := one_le_entryR hL
  have hR₂ : entryR L ^ 2 ≤ entryR L ^ 4 := by
    calc
      _ ≤ entryR L ^ 2 * entryR L ^ 2 :=
        le_mul_of_one_le_right (sq_nonneg _) (one_le_pow₀ hR)
      _ = _ := by ring
  have hH : Real.log (1 / entryJ L) ≤ entryR L ^ 4 := by
    have h : Real.log (1 / entryJ L) ≤ entryR L := by rw [entryR, one_div]; linarith
    exact h.trans ((le_self_pow₀ hR (by decide : 4 ≠ 0)))
  constructor
  · have := mul_le_mul_of_nonneg_left hR₂ (entryJ_pos hL).le
    linarith only [this, h₁]
  · calc
      _ ≤ W * entryJ L * entryR L ^ 4 :=
        mul_le_mul_of_nonneg_left hH (mul_nonneg hW.le (entryJ_pos hL).le)
      _ = W * (entryJ L * entryR L ^ 4) := by ring
      _ ≤ _ := h₂.le

private theorem susceptibility_growth {D p : ℝ} (hD : 1 ≤ D) (hp : 0 ≤ p) :
    ∀ᶠ L : ℕ in atTop, ∀ b : ℝ≥0, (b : ℝ≥0∞) < criticalIntensity L →
      entryS0 L / 32 ≤ flowTime L b → D * entryJ L ^ (-p) ≤ chiReal L b := by
  filter_upwards [eventually_ge_atTop 1,
    tendsto_log_rangeCount.eventually_ge_atTop (32 * (p + Real.log D))]
    with L hL hlarge b hb ht
  have hR := one_le_entryR hL
  have hD₀ := zero_lt_one.trans_le hD
  have hlog := Real.log_nonneg hD
  have hH : Real.log (1 / entryJ L) ≤ entryR L := by rw [entryR, one_div]; linarith
  have hR' : 32 * (p + Real.log D) ≤ entryR L := by rw [entryR_eq]; linarith
  have ht' : Real.log D + p * Real.log (1 / entryJ L) ≤ flowTime L b := by
    rw [entryS0] at ht
    linarith only [ht, mul_le_mul_of_nonneg_right hR' (zero_le_one.trans hR),
      mul_le_mul_of_nonneg_left hH hp, mul_le_mul_of_nonneg_left hR hlog]
  rw [← exp_flowTime (show ENNReal.ofReal (b : ℝ) < criticalIntensity L by simpa using hb)]
  rw [Real.rpow_def_of_pos (entryJ_pos hL), ← Real.exp_log hD₀,
    ← Real.exp_add]
  apply Real.exp_le_exp.mpr
  rw [one_div, Real.log_inv] at ht'
  linarith only [ht', show Real.log (entryJ L) * -p = p * -Real.log (entryJ L) by ring]

private theorem cutoff_switching {L : ℕ} (hL : 1 ≤ L) {b : ℝ≥0}
    (hb : (1 / 2 : ℝ) ≤ b) : 0 < switchingFactor L b ∧ switchingFactor L b ≤ 2 := by
  have hj := entryJ_pos hL
  have hx : 0 < (b : ℝ) * entryJ L := mul_pos (by linarith) hj
  have hgap : (b : ℝ) * entryJ L ≤ Real.exp ((b : ℝ) * entryJ L) - 1 := by
    linarith [Real.add_one_le_exp ((b : ℝ) * entryJ L)]
  have hden := hx.trans_le hgap
  unfold switchingFactor
  refine ⟨div_pos hj hden, (div_le_iff₀ hden).mpr ?_⟩
  linarith [mul_le_mul_of_nonneg_right hb hj.le]

private theorem clock_bounds {L : ℕ} (hL : 1 ≤ L) {b : ℝ≥0} {D p : ℝ}
    (hb : (b : ℝ≥0∞) < criticalIntensity L) (hbhalf : (1 / 2 : ℝ) ≤ b)
    (hG : 1 / 2 ≤ flowG L b) (hD : 6 ≤ D) (hχ : D * entryJ L ^ (-p) ≤ chiReal L b) :
    entryJ L ^ (-p) ≤ chiReal L b ∧ 0 < clockScale L b ∧
      (clockScale L b)⁻¹ + ((entryJ L)⁻¹ * flowG L b * chiReal L b)⁻¹ ≤ entryJ L ^ p := by
  have hj := entryJ_pos hL
  have hg : 0 < flowG L b := by linarith
  have hχ₀ := chiReal_pos (show ENNReal.ofReal (b : ℝ) < criticalIntensity L by simpa using hb)
  obtain ⟨ha, ha₂⟩ := cutoff_switching hL hbhalf
  have hp := Real.rpow_pos_of_pos hj p
  have hz : 6 ≤ entryJ L ^ p * chiReal L b := by
    rw [Real.rpow_neg hj.le] at hχ
    have he : D * (entryJ L ^ p)⁻¹ = D / entryJ L ^ p := by rw [div_eq_mul_inv]
    rw [he, div_le_iff₀ hp, mul_comm] at hχ
    exact hD.trans hχ
  refine ⟨(le_mul_of_one_le_left (Real.rpow_nonneg hj.le _) (by linarith)).trans hχ,
    div_pos (mul_pos hg hχ₀) ha, ?_⟩
  calc
    _ = (switchingFactor L b + entryJ L) / (flowG L b * chiReal L b) := by
      unfold clockScale
      field_simp
    _ ≤ 3 / (flowG L b * chiReal L b) :=
      div_le_div_of_nonneg_right (by linarith [Auxiliary521.entryJ_lt_one hL]) (by positivity)
    _ ≤ 6 / chiReal L b := by
      rw [← div_div]
      apply div_le_div_of_nonneg_right _ hχ₀.le
      exact (div_le_iff₀ hg).mpr (by linarith)
    _ ≤ _ := (div_le_iff₀ hχ₀).mpr hz

private theorem sigma_estimate {L : ℕ} (hL : 1 ≤ L) {b : ℝ≥0}
    (hb : (b : ℝ≥0∞) < criticalIntensity L) (hG : 1 / 2 ≤ flowG L b)
    (hstep : ∀ z, 0 < interaction L z → ‖latticeEuclid z‖ ≤ corrLength L b)
    {k : ℕ} (hk : 1 ≤ k) {M : ℝ} (hM : 0 < M)
    (hm : twoPointMoment L b (2 * k) ≤ M * corrLength L b ^ (2 * k)) :
    let d := (2 : ℝ) ^ (2 * k) / 2
    Summable (fun z => ‖latticeEuclid z‖ ^ (2 * k) * sigmaLaw L b z) ∧
      sigmaMoment L b (2 * k) ≤ (2 * d * (d * (1 + 1) + 1) * M) * corrLength L b ^ (2 * k) := by
  intro d
  refine ⟨(Auxiliary1098.spatialSeries hL hb _).2.1, (Auxiliary1098.sigmaBound hL hb hstep _ (by omega)).trans ?_⟩
  have hd : 0 ≤ d := by dsimp [d]; positivity
  have hξ : 0 ≤ corrLength L b := Real.sqrt_nonneg _
  have hX : 0 ≤ M * corrLength L b ^ (2 * k) := by positivity
  apply (div_le_iff₀ (show 0 < flowG L b by linarith)).mpr
  calc
    d * (d * (1 + 1) + 1) * twoPointMoment L b (2 * k) ≤
        d * (d * (1 + 1) + 1) * (M * corrLength L b ^ (2 * k)) :=
      mul_le_mul_of_nonneg_left hm (by positivity)
    _ = (2 * d * (d * (1 + 1) + 1) * M * corrLength L b ^ (2 * k)) * (1 / 2) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hG (by positivity)

private theorem range_below_length {L : ℕ} (hL : 1 ≤ L) {b : ℝ≥0}
    (hχ : 12 ≤ chiReal L b) (hS : 1 / 2 * entryQJ L ≤ flowS L b) :
    0 < corrLength L b ∧ ∀ z, 0 < interaction L z → ‖latticeEuclid z‖ ≤ corrLength L b := by
  have hL₀ : (1 : ℝ) ≤ L := by exact_mod_cast hL
  have hq := Auxiliary523.sq_le_entryQJ hL
  have hq₀ : 0 ≤ entryQJ L := (sq_nonneg _).trans hq
  have hξ : 6 * (L : ℝ) ^ 2 ≤ xiSqReal L b := calc
    _ ≤ 6 * entryQJ L := by gcongr
    _ = 1 / 2 * entryQJ L * 12 := by ring
    _ ≤ flowS L b * chiReal L b :=
      (mul_le_mul_of_nonneg_right hS (by norm_num)).trans
        (mul_le_mul_of_nonneg_left hχ (flowS_nonneg L b))
    _ = _ := by
      unfold flowS
      exact div_mul_cancel₀ _ (by linarith)
  have hLpos := zero_lt_one.trans_le hL₀
  have hpos : 0 < xiSqReal L b := (by positivity : 0 < 6 * (L : ℝ) ^ 2).trans_le hξ
  refine ⟨Real.sqrt_pos.2 hpos, fun z hz => ?_⟩
  have hbox : ∀ i, |z i| ≤ (L : ℤ) := by
    rw [interaction_eq_ite] at hz
    split_ifs at hz with h
    · exact h.2
    · exact (lt_irrefl _ hz).elim
  have hs : ‖latticeEuclid z‖ ^ 2 ≤ xiSqReal L b := by
    rw [Auxiliary523.norm_sq_latticeEuclid]
    calc
      _ ≤ ∑ _i : Fin 6, (L : ℝ) ^ 2 := by
        refine Finset.sum_le_sum fun i _ => ?_
        have hi : |((z i : ℤ) : ℝ)| ≤ (L : ℝ) := by exact_mod_cast hbox i
        simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hi 2
      _ = 6 * (L : ℝ) ^ 2 := by simp
      _ ≤ _ := hξ
  rw [← corrLength_sq L b] at hs
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (Real.sqrt_nonneg _) (by decide : 2 ≠ 0)).mp hs

private theorem coarse_variances {L : ℕ} {b : ℝ≥0} {C : ℝ} (hC : 0 < C)
    (hj : 0 < entryJ L) (hj₁ : entryJ L ≤ 1) (hR : entryJ L * entryR L ^ 2 ≤ 1)
    (h₁ : eta1 L b + (⨆ θ, markVariance L b θ) ≤ ENNReal.ofReal (C * entryJ L ^ 2))
    (h₂ : eta2 L b ≤ ENNReal.ofReal (C * entryJ L ^ 2 * entryR L ^ 2)) :
    eta1 L b + eta2 L b + (⨆ θ, markVariance L b θ) ≤ ENNReal.ofReal (2 * C * entryJ L) := by
  have h₁' : eta1 L b + (⨆ θ, markVariance L b θ) ≤ ENNReal.ofReal (C * entryJ L) := by
    refine h₁.trans (ENNReal.ofReal_le_ofReal ?_)
    have := mul_le_mul_of_nonneg_left hj₁ (mul_nonneg hC.le hj.le)
    simpa only [mul_one, pow_two, mul_assoc] using this
  have h₂' : eta2 L b ≤ ENNReal.ofReal (C * entryJ L) := by
    refine h₂.trans (ENNReal.ofReal_le_ofReal ?_)
    calc
      _ = (C * entryJ L) * (entryJ L * entryR L ^ 2) := by ring
      _ ≤ _ := mul_le_of_le_one_right (by positivity) hR
  calc
    _ = (eta1 L b + (⨆ θ, markVariance L b θ)) + eta2 L b := by ac_rfl
    _ ≤ ENNReal.ofReal (C * entryJ L) + ENNReal.ofReal (C * entryJ L) := add_le_add h₁' h₂'
    _ = _ := by rw [← ENNReal.ofReal_add (by positivity) (by positivity)]; ring_nf

private theorem intensity_difference {L : ℕ} (hL : 1 ≤ L) {B K C : ℝ}
    (hsmall : C * entryJ L * Real.log (1 / entryJ L) ≤ 1 / 2)
    (hcompare : ∀ a : ℝ≥0, (a : ℝ≥0∞) < criticalIntensity L →
      B * entryR L ≤ flowTime L a → flowTime L a ≤ entryS0 L →
      ∀ b : ℝ≥0, (b : ℝ≥0∞) < criticalIntensity L →
        B * entryR L ≤ flowTime L b → flowTime L b ≤ entryS0 L →
        |flowTime L a - flowTime L b| ≤ K * Real.log (1 / entryJ L) →
        0 < flowG L a ∧ |flowG L b / flowG L a - 1| ≤ C * entryJ L * Real.log (1 / entryJ L))
    {b : ℝ≥0} (hb : (b : ℝ≥0∞) < criticalIntensity L)
    (hb₀ : B * entryR L ≤ flowTime L b - K * Real.log (1 / entryJ L))
    (hbcoarse : B * entryR L ≤ flowTime L b) (hb₁ : flowTime L b ≤ entryS0 L)
    {a : ℝ≥0} (hab : a ≤ b)
    (ha : flowTime L b - K * Real.log (1 / entryJ L) ≤ flowTime L a) :
    let r := chiReal L a / chiReal L b
    let scale := (1 - r) / (flowG L b * r * chiReal L b)
    0 < r ∧ scale / 2 ≤ (b : ℝ) - a ∧ (b : ℝ) - a ≤ 2 * scale ∧
      |((b : ℝ) - a) - scale| ≤ C * entryJ L * Real.log (1 / entryJ L) * scale := by
  intro r scale
  have ha' : (a : ℝ≥0∞) < criticalIntensity L := (ENNReal.coe_le_coe.mpr hab).trans_lt hb
  have haχ := chiReal_pos (show ENNReal.ofReal (a : ℝ) < criticalIntensity L by simpa using ha')
  have hbχ := chiReal_pos (show ENNReal.ofReal (b : ℝ) < criticalIntensity L by simpa using hb)
  refine ⟨div_pos haχ hbχ, ?_⟩
  rcases hab.eq_or_lt with rfl | hab
  · simp [scale, r, hbχ.ne']
  have hab' : (a : ℝ) < b := hab
  have hfin := (criticalIntensity_lt_top L hL).ne
  have hm := (Auxiliary745.flowTime_strictMonoOn hL).1
  have hcar : ∀ x ∈ Icc (a : ℝ) (b : ℝ), x ∈ Ico 0 (criticalIntensity L).toReal := by
    intro x hx
    exact ⟨a.coe_nonneg.trans hx.1, hx.2.trans_lt (Auxiliary745.coe_mem hL hb).2⟩
  have hder (x : ℝ) (hx : x ∈ Icc (a : ℝ) (b : ℝ)) :
      HasDerivWithinAt (fun y => (chiReal L y)⁻¹) (-flowG L x) (Ici 0) x := by
    have ⟨hx₀, hxc⟩ := (Auxiliary745.mem_iff hfin).1 (hcar x hx)
    have hd := (Auxiliary745.chi_deriv hL hx₀ hxc).2.inv (chiReal_pos hxc).ne'
    simpa only [Pi.inv_def, neg_div, mul_div_cancel_right₀ _ (pow_ne_zero _ (chiReal_pos hxc).ne')] using hd
  obtain ⟨x, hx, hd⟩ := exists_hasDerivAt_eq_slope (fun y => (chiReal L y)⁻¹)
    (fun x => -flowG L x) hab'
    (fun x hx => (hder x hx).continuousWithinAt.mono (fun y hy => a.coe_nonneg.trans hy.1))
    (fun x hx => (hder x (Ioo_subset_Icc_self hx)).hasDerivAt
      (Ici_mem_nhds (a.coe_nonneg.trans_lt hx.1)))
  have hxI := hcar x (Ioo_subset_Icc_self hx)
  have hx₀ := hxI.1
  have hxcoe := Real.coe_toNNReal x hx₀
  have hxc : (x.toNNReal : ℝ≥0∞) < criticalIntensity L := (Auxiliary745.mem_iff hfin).1 hxI |>.2
  have ht₁ := hm.monotoneOn (Auxiliary745.coe_mem hL ha') hxI hx.1.le
  have ht₂ := hm.monotoneOn hxI (Auxiliary745.coe_mem hL hb) hx.2.le
  obtain ⟨hg, herr⟩ := hcompare x.toNNReal hxc
    (by rw [hxcoe]; exact hb₀.trans (ha.trans ht₁))
    (by rw [hxcoe]; exact ht₂.trans hb₁) b hb hbcoarse hb₁
    (by rw [hxcoe, abs_of_nonpos (sub_nonpos.mpr ht₂)]; linarith only [ht₁, ha])
  rw [hxcoe] at hg herr
  have hd' := (eq_div_iff (sub_ne_zero.mpr hab'.ne')).1 hd
  have hgap : (chiReal L a)⁻¹ - (chiReal L b)⁻¹ =
      flowG L x * ((b : ℝ) - a) := by linarith only [hd']
  have hGb := (flowG_flowV_bounds hL hb).1.ne'
  have he : (flowG L b / flowG L x) * scale = (b : ℝ) - a := by
    calc
      _ = ((chiReal L a)⁻¹ - (chiReal L b)⁻¹) / flowG L x := by
        dsimp [scale, r]
        field_simp
      _ = _ := by rw [hgap, mul_div_cancel_left₀ _ hg.ne']
  have hratio := abs_le.mp (herr.trans hsmall)
  have hratio₀ : 0 < flowG L b / flowG L x := by linarith only [hratio.1]
  have hs : 0 ≤ scale := by
    apply (nonneg_of_mul_nonneg_right ?_ hratio₀)
    rw [he]
    exact sub_nonneg.mpr hab'.le
  rw [← he]
  refine ⟨?_, ?_, ?_⟩
  · simpa only [div_eq_mul_inv, one_mul, mul_comm (scale)] using
      mul_le_mul_of_nonneg_right (show 1 / 2 ≤ flowG L b / flowG L x by linarith) hs
  · exact mul_le_mul_of_nonneg_right (by linarith only [hratio.2]) hs
  · have he' : flowG L b / flowG L x * scale - scale =
        (flowG L b / flowG L x - 1) * scale := by ring
    rw [he', abs_mul, abs_of_nonneg hs]
    exact mul_le_mul_of_nonneg_right herr hs

-- The two stopped-history hypotheses are not used in the proof.
-- The scalar contraction and the exploration bound on B suffice here.
set_option linter.unusedVariables false in
/-- The coarse regime and the fixed logarithmic history comparison supply the bounds used to
initialize the early analytic estimates. -/
theorem entry_coarse_inputs_for_early_analytic_estimates_of_inputs
    (h_entry_coarse_early_regime : ∃ Cb C c : ℝ, 0 < Cb ∧ 0 < C ∧ 0 < c ∧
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
        twoPointMoment L β (2 * m) ≤ Cm * corrLength L β ^ (2 * m)))
    (h_entry_logarithmic_history_scale_comparisons : ∃ Cb c : ℝ, 0 < Cb ∧ 0 < c ∧
    ∀ Klook ≥ (0 : ℝ), ∃ C > (0 : ℝ), ∃ L₀ : ℕ, 1 ≤ L₀ ∧ ∀ L : ℕ, L₀ ≤ L →
      ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
        Cb * entryR L ≤ flowTime L β → flowTime L β ≤ entryS0 L →
      let H := Real.log (1 / entryJ L)
      ∀ γ : ℝ≥0, (γ : ℝ≥0∞) < criticalIntensity L →
        Cb * entryR L ≤ flowTime L γ → flowTime L γ ≤ entryS0 L →
        |flowTime L β - flowTime L γ| ≤ Klook * H →
        let r := chiReal L γ / chiReal L β
        0 < flowG L β ∧ 0 < chiReal L β ∧ 0 < chiReal L γ ∧ 0 < xiSqReal L β ∧
        c * entryJ L ≤ flowLambda L γ ∧ flowLambda L γ ≤ C * entryJ L ∧
        |(xiSqReal L γ / xiSqReal L β) / r - 1| ≤ C * entryJ L * H ∧
        |flowG L γ / flowG L β - 1| ≤ C * entryJ L * H)
    (h_entry_positive_tree_contractions : ∀ (c₀ C₀ : ℝ) (hc₀ : 0 < c₀) (hC₀ : 0 < C₀),
    ∃ C : ℝ, 0 < C ∧ ∀ L : ℕ, 1 ≤ L → ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
      let J := fun z => ENNReal.ofReal (interaction L z)
      let τ := twoPoint L β
      let τ2 := τ ⋆ᵣ₊ τ
      let τ3 := τ ⋆ᵣ₊ τ2
      let K2 := J ⋆ᵣ₊ τ2
      let K4 := J ⋆ᵣ₊ (τ2 ⋆ᵣ₊ τ2)
      let χ := chiReal L β
      let G := flowG L β
      let ξ2 := xiSqReal L β
      let D₂ := finLift fun A => (A.card : ℝ) * boundaryDeficit L β A 1 1 +
        boundaryDeficit L β A 1 2
      let q₂ := clusterAverageReal L β D₂
      let scalarLoss := (lossP L β).toReal + 2 * lossQ L β
      let volumeLoss := 3 * (lossP2 L β).toReal + 6 * q₂
      let wR := fun z => ‖latticeEuclid z‖ ^ 2 * lossRDisp L β z
      lossP L β < ⊤ ∧ lossP2 L β < ⊤ ∧
      Integrable (fun ω => finLift (fun A => boundaryDeficit L β A 1 1) (cluster ω 0) /
        ((cluster ω 0).encard : ℝ≥0∞).toReal) (percolationMeasure L β) ∧
      Integrable (fun ω => D₂ (cluster ω 0) / ((cluster ω 0).encard : ℝ≥0∞).toReal)
        (percolationMeasure L β) ∧
      interactionSquareDiagram L β < ⊤ ∧ ((J ⋆ᵣ₊ J) ⋆ᵣ₊ (τ2 ⋆ᵣ₊ τ3)) 0 < ⊤ ∧
      scalarLoss ≤ (3 * susceptibility L β ^ 2 * interactionSquareDiagram L β).toReal ∧
      volumeLoss ≤ (9 * susceptibility L β ^ 4 * interactionSquareDiagram L β +
        24 * susceptibility L β ^ 3 * ((J ⋆ᵣ₊ J) ⋆ᵣ₊ (τ2 ⋆ᵣ₊ τ3)) 0).toReal ∧
      (let upper := τ2 ⋆ᵣ₊ (fun z => K2 z ^ 2 + 2 * τ z * ((J ⋆ᵣ₊ J) ⋆ᵣ₊ τ3) z)
      ∀ z, upper z < ⊤ ∧ lossPDisp L β z < ⊤ ∧
        0 ≤ lossRDisp L β z ∧ lossRDisp L β z ≤ (upper z).toReal) ∧
      (
      c₀ ≤ G → c₀ ≤ flowV L β →
      c₀ * entryQJ L * χ ≤ ξ2 → ξ2 ≤ C₀ * entryQJ L * χ →
      (⨆ z, K4 z) ≤ ENNReal.ofReal (C₀ * entryJ L * χ) →
      (∑' z, ENNReal.ofReal (‖latticeEuclid z‖ ^ 2) * K2 z ^ 2) ≤
        ENNReal.ofReal (C₀ * entryJ L * entryQJ L * χ ^ 2) →
      (∑' z, ENNReal.ofReal (‖latticeEuclid z‖ ^ 2) * τ z * ((J ⋆ᵣ₊ J) ⋆ᵣ₊ τ3) z) ≤
        ENNReal.ofReal (C₀ * entryJ L * entryQJ L * χ ^ 2) →
      0 < ξ2 ∧ Summable wR ∧
      scalarLoss / (G ^ 2 * χ ^ 3) +
        volumeLoss / (G ^ 2 * χ ^ 3 * zetaReal L β) +
        (∑' z, wR z) / (G ^ 2 * χ ^ 3 * ξ2) ≤ C * entryJ L))
    (h_entry_stopped_dyadic_history_and_kernel_bounds : ∃ εmax C₀ : ℝ, 0 < εmax ∧ εmax ≤ 1 / 10 ∧ 0 < C₀ ∧
    ∀ a b r s m : ℕ, 1 ≤ r → r ≤ 3 → 1 ≤ s → s ≤ 3 → 1 ≤ m → m ≤ 2 →
    ∃ C > (0 : ℝ),
    ∀ ε₀ Cstar : ℝ, 0 < ε₀ → ε₀ ≤ εmax → 1 ≤ Cstar →
    ∃ L₀ : ℕ, 1 ≤ L₀ ∧ ∀ L : ℕ, L₀ ≤ L →
      let βe := (1 - entryJ L ^ (1 / 100 : ℝ)).toNNReal
      let te := flowTime L βe
      let J := fun z => ENNReal.ofReal (interaction L z)
      let K4 := fun β : ℝ≥0 =>
        let τ := twoPoint L β
        let τ2 := τ ⋆ᵣ₊ τ
        J ⋆ᵣ₊ (τ2 ⋆ᵣ₊ τ2)
      let stop₁ := fun β : ℝ≥0 =>
        |flowG L β - 1| + |flowV L β - 1| + |flowS L β / entryQJ L - 1|
      let stop₂ := fun β : ℝ≥0 => |gRate L β| + |vRate L β| + |uRate L β|
      let stop₃ := fun β : ℝ≥0 => ⨆ z, K4 β z
      let good := fun β : ℝ≥0 => stop₁ β ≤ ε₀ ∧ stop₂ β ≤ ε₀ ∧
        stop₃ β ≤ ENNReal.ofReal (Cstar * entryJ L * chiReal L β)
      ∀ T : ℝ, te ≤ T → T ≤ entryS0 L →
      (∀ b : ℝ≥0, (b : ℝ≥0∞) < criticalIntensity L →
        te ≤ flowTime L b → flowTime L b ≤ T → good b) →
      ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L → 1 ≤ chiReal L β → flowTime L β ≤ T →
      let τ := twoPoint L β
      let χ := chiReal L β
      let j := entryJ L
      let qJ := entryQJ L
      let atom : (Fin 6 → ℤ) → ℝ≥0∞ := fun z => if z = 0 then 1 else 0
      let convPow (K : (Fin 6 → ℤ) → ℝ≥0∞) : ℕ → (Fin 6 → ℤ) → ℝ≥0∞
        | 0 => atom
        | n + 1 => ((fun f => K ⋆ᵣ₊ f)^[n]) K
      (∀ γ : ℝ≥0, (γ : ℝ≥0∞) < criticalIntensity L →
        1 ≤ chiReal L γ → chiReal L γ ≤ χ →
        1 / 2 ≤ flowG L γ ∧
        Summable (fun z => ‖latticeEuclid z‖ ^ 4 * normalizedTwoPoint L γ z) ∧
        twoPointMoment L γ 4 ≤ C₀ * (qJ * chiReal L γ) ^ 2 ∧
        stop₃ γ ≤ ENNReal.ofReal (C₀ * Cstar * j * chiReal L γ)) ∧
      (∃ pieces : ℕ → (Fin 6 → ℤ) → ℝ≥0∞,
        (∀ z, (convPow J a ⋆ᵣ₊ convPow τ r) z ≤
          (if a = 0 then atom z else 0) + ∑' n : {n : ℕ // (2 : ℝ) ^ n ≤ χ}, pieces n z) ∧
        ∀ n : ℕ, (2 : ℝ) ^ n ≤ χ →
          let Y := (2 : ℝ) ^ n
          (∑' z, pieces n z) ≤ ENNReal.ofReal (C * Cstar * Y ^ r) ∧
          (⨆ z, pieces n z) ≤ ENNReal.ofReal (C * Cstar * j * Y ^ r / Y ^ 3) ∧
          ∀ m' : ℕ, 1 ≤ m' → m' ≤ 2 →
            (∑' z, ENNReal.ofReal (‖latticeEuclid z‖ ^ (2 * m')) * pieces n z) ≤
              ENNReal.ofReal (C * Cstar * Y ^ r * (qJ * Y) ^ m')) ∧
      (3 < r + s + m →
        (∑' z, ENNReal.ofReal (‖latticeEuclid z‖ ^ (2 * m)) *
          (convPow J a ⋆ᵣ₊ convPow τ r) z * (convPow J b ⋆ᵣ₊ convPow τ s) z) ≤
            ENNReal.ofReal (C * Cstar ^ 2 * j * qJ ^ m * χ ^ (r + s + m - 3))) ∧
      (let K1 := J ⋆ᵣ₊ τ
       let K2 := J ⋆ᵣ₊ (τ ⋆ᵣ₊ τ)
       let K3 := J ⋆ᵣ₊ (τ ⋆ᵣ₊ (τ ⋆ᵣ₊ τ))
       (⨆ z, K1 z) + (⨆ z, K2 z) ≤ ENNReal.ofReal (C₀ * Cstar * j) ∧
       (⨆ z, K3 z) ≤ ENNReal.ofReal (C₀ * Cstar * j * (1 + flowTime L β)) ∧
       (∑' z, K3 z ^ 4) ^ (1 / 4 : ℝ) ≤ ENNReal.ofReal (C₀ * Cstar * (j * χ) ^ (3 / 4 : ℝ)) ∧
       (∑' z, K1 z * K3 z ^ 2) ≤ ENNReal.ofReal (C₀ * Cstar ^ 3 * j ^ 2 * χ) ∧
       (∑' z, K2 z * K3 z ^ 2) ≤ ENNReal.ofReal (C₀ * Cstar ^ 3 * j ^ 2 * χ ^ 2) ∧
       0 ≤ 1 - flowG L β ∧ ENNReal.ofReal (1 - flowG L β) ≤ K3 0))
    (h_lambda_flow : ∀ (L : ℕ) (hL : 1 ≤ L) (β : ℝ≥0) (hβ0 : 0 < β)
    (hβ : (β : ℝ≥0∞) < criticalIntensity L),
    DifferentiableWithinAt ℝ (flowLambda L) (Set.Ici 0) β ∧
    timeDeriv L (flowLambda L) β = (2 * vRate L β - 3 * uRate L β) * flowLambda L β)
    (h_entry_coarse_stopped_intensity_range : ∃ L₀ : ℕ, 1 ≤ L₀ ∧ ∀ L : ℕ, L₀ ≤ L →
    ∀ ε₀ Cstar T : ℝ, 0 < ε₀ → ε₀ ≤ 1 / 2 → 0 < Cstar →
      let βe := (1 - entryJ L ^ (1 / 100 : ℝ)).toNNReal
      let te := flowTime L βe
      let J := fun z => ENNReal.ofReal (interaction L z)
      let K4 := fun β : ℝ≥0 =>
        let τ := twoPoint L β
        let τ2 := τ ⋆ᵣ₊ τ
        J ⋆ᵣ₊ (τ2 ⋆ᵣ₊ τ2)
      let stop₁ := fun β : ℝ≥0 =>
        |flowG L β - 1| + |flowV L β - 1| + |flowS L β / entryQJ L - 1|
      let stop₂ := fun β : ℝ≥0 => |gRate L β| + |vRate L β| + |uRate L β|
      let stop₃ := fun β : ℝ≥0 => ⨆ z, K4 β z
      let good := fun β : ℝ≥0 => stop₁ β ≤ ε₀ ∧ stop₂ β ≤ ε₀ ∧
        stop₃ β ≤ ENNReal.ofReal (Cstar * entryJ L * chiReal L β)
      te ≤ T → T ≤ entryS0 L →
      (∀ γ : ℝ≥0, (γ : ℝ≥0∞) < criticalIntensity L →
        te ≤ flowTime L γ → flowTime L γ ≤ T → good γ) →
      ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L → te ≤ flowTime L β → flowTime L β ≤ T →
        βe ≤ β ∧ (β : ℝ) - βe ≤ 2 * Real.exp (-te) ∧ (β : ℝ) ≤ 2 ∧
        1 / 2 ≤ (β : ℝ) ∧ (β : ℝ) ≤ 3 / 2) :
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
        |((β : ℝ) - γ) - scale| ≤ C * j * H * scale := by
  classical
  obtain ⟨Bc, Cc, cLam, hBc, hCc, hcLam, Lc, hLc₁, coarse, close, volume, spatial⟩ :=
    h_entry_coarse_early_regime
  obtain ⟨Bh, cH, hBh, hcH, history⟩ := h_entry_logarithmic_history_scale_comparisons
  obtain ⟨_, _, scalar⟩ := h_entry_positive_tree_contractions (1 / 2) Cc (by norm_num) hCc
  obtain ⟨Cw, hCw, walk⟩ := entry_walk_initial_bounds
  obtain ⟨Lclose, _, close⟩ := close (1 / 10) (by norm_num)
  let B := max Bc Bh
  let c := min (1 / 2) cH
  let Cabs := max 2 (12 * Cc)
  have hB : 0 < B := hBc.trans_le (le_max_left _ _)
  have hCabs : 0 < Cabs := (by norm_num : (0 : ℝ) < 2).trans_le (le_max_left _ _)
  have hCcAbs : Cc ≤ Cabs :=
    (by linarith only [hCc] : Cc ≤ 12 * Cc).trans (le_max_right _ _)
  have hBmono {L : ℕ} (hL : 1 ≤ L) : Bc * entryR L ≤ B * entryR L ∧
      Bh * entryR L ≤ B * entryR L :=
    ⟨mul_le_mul_of_nonneg_right (le_max_left _ _) (zero_le_one.trans (one_le_entryR hL)),
      mul_le_mul_of_nonneg_right (le_max_right _ _) (zero_le_one.trans (one_le_entryR hL))⟩
  refine ⟨B, c, Cabs, hB, lt_min (by norm_num) hcH, hCabs, ?_⟩
  intro K A order hK hA
  obtain ⟨C, hC, Lhist, _, history⟩ := history K hK
  let orders := Finset.Icc 1 order
  choose Cv hCv Lv _ volume using fun k : orders => volume k
    ((Finset.mem_Icc.mp k.property).1)
  choose Cp hCp Lp _ spatial using spatial
  let S (k : ℕ) := 2 * ((2 : ℝ) ^ (2 * k) / 2) *
    (((2 : ℝ) ^ (2 * k) / 2) * (1 + 1) + 1) * Cp k
  have hS (k : ℕ) : 0 < S k := by
    have hk := hCp k
    dsimp [S]
    positivity
  let Cmom (k : ℕ) := if hk : k ∈ orders then max (Cv ⟨k, hk⟩) (Cp k + S k) else 1
  let P := max A 20
  have hP : 0 ≤ P := hA.le.trans (le_max_left _ _)
  let D := max 12 (4 * Cw)
  have hD : 1 ≤ D := (by norm_num : (1 : ℝ) ≤ 12).trans (le_max_left _ _)
  have ev : ∀ᶠ L : ℕ in atTop, 1 ≤ L ∧ Lc ≤ L ∧ Lclose ≤ L ∧ Lhist ≤ L ∧
      (Finset.univ : Finset orders).sup Lv ≤ L ∧ (Finset.range (max order 2 + 1)).sup Lp ≤ L ∧
      (B * entryR L ≤ entryS0 L / 32 - K * Real.log (1 / entryJ L)) ∧
      (entryJ L * entryR L ^ 2 ≤ 1 ∧ C * entryJ L * Real.log (1 / entryJ L) ≤ 1 / 2) ∧
      entryJ L ^ (1 / 100 : ℝ) ≤ 1 / 2 ∧
      (∀ b : ℝ≥0, (b : ℝ≥0∞) < criticalIntensity L →
        entryS0 L / 32 ≤ flowTime L b → D * entryJ L ^ (-P) ≤ chiReal L b) := by
    filter_upwards [eventually_ge_atTop 1, eventually_ge_atTop Lc, eventually_ge_atTop Lclose,
      eventually_ge_atTop Lhist, eventually_ge_atTop ((Finset.univ : Finset orders).sup Lv),
      eventually_ge_atTop ((Finset.range (max order 2 + 1)).sup Lp),
      margin (B := B) hK, small_parameters C hC,
      Auxiliary521.tendsto_entryJ_rpow.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2)),
      susceptibility_growth hD hP] with L hL hLc hLclose hLhist hLv hLp hmargin hsmall he hg
    exact ⟨hL, hLc, hLclose, hLhist, hLv, hLp, hmargin, hsmall, he.le, hg⟩
  obtain ⟨L₀, hthreshold⟩ := eventually_atTop.1 ev
  refine ⟨Cmom, C, S 2, hC, hS 2, L₀, (hthreshold L₀ le_rfl).1, ?_⟩
  intro L hL₀
  obtain ⟨hL, hLc, hLclose, hLhist, hLv, hLp, hmargin, ⟨hjR, hsmall⟩, he, hgrowth⟩ :=
    hthreshold L hL₀
  have hj := entryJ_pos hL
  have hj₁ := (Auxiliary521.entryJ_lt_one hL).le
  have hH : 0 ≤ Real.log (1 / entryJ L) :=
    Real.log_nonneg ((le_div_iff₀ hj).mpr (by simpa using hj₁))
  have hKH := mul_nonneg hK hH
  obtain ⟨hBcL, hBhL⟩ := hBmono hL
  obtain ⟨earlyG, energy, weak, point⟩ := coarse L hLc
  have hin {b : ℝ≥0} (ht : entryS0 L / 32 ≤ flowTime L b) :
      B * entryR L ≤ flowTime L b - K * Real.log (1 / entryJ L) ∧
      B * entryR L ≤ flowTime L b := by
    have h := hmargin.trans (sub_le_sub_right ht _)
    exact ⟨h, h.trans (sub_le_self _ hKH)⟩
  have hgrowth' (b : ℝ≥0) (hb : (b : ℝ≥0∞) < criticalIntensity L)
      (ht : entryS0 L / 32 ≤ flowTime L b) : D ≤ chiReal L b := by
    have hpow := Real.one_le_rpow_of_pos_of_le_one_of_nonpos hj hj₁ (neg_nonpos.mpr hP)
    exact (le_mul_of_one_le_right (zero_le_one.trans hD) hpow).trans (hgrowth b hb ht)
  have hdeviation (b : ℝ≥0) (hb : (b : ℝ≥0∞) < criticalIntensity L)
      (ht : B * entryR L ≤ flowTime L b) (hs : flowTime L b ≤ entryS0 L) :
      9 / 10 ≤ flowG L b ∧ 9 / 10 ≤ flowV L b ∧ 1 / 2 * entryQJ L ≤ flowS L b := by
    have h := close L hLclose b hb (hBcL.trans ht) hs
    have hG := neg_abs_le (flowG L b - 1)
    have hV := neg_abs_le (flowV L b - 1)
    have hS := neg_abs_le (flowS L b / entryQJ L - 1)
    have hq : 0 < entryQJ L :=
      (pow_pos (show (0 : ℝ) < L by exact_mod_cast (Nat.lt_of_lt_of_le Nat.zero_lt_one hL)) 2).trans_le
        (Auxiliary523.sq_le_entryQJ hL)
    have hSq : 1 / 2 ≤ flowS L b / entryQJ L := by
      linarith only [h, hS, abs_nonneg (flowG L b - 1), abs_nonneg (flowV L b - 1)]
    exact ⟨by linarith only [h, hG, abs_nonneg (flowV L b - 1), abs_nonneg (flowS L b / entryQJ L - 1)],
      by linarith only [h, hV, abs_nonneg (flowG L b - 1), abs_nonneg (flowS L b / entryQJ L - 1)],
      (le_div_iff₀ hq).mp hSq⟩
  have hgeom (b : ℝ≥0) (hb : (b : ℝ≥0∞) < criticalIntensity L)
      (ht : entryS0 L / 32 ≤ flowTime L b) (hs : flowTime L b ≤ entryS0 L) :
      0 < corrLength L b ∧ ∀ z, 0 < interaction L z → ‖latticeEuclid z‖ ≤ corrLength L b :=
    range_below_length hL ((le_max_left _ _).trans (hgrowth' b hb ht))
      (hdeviation b hb (hin ht).2 hs).2.2
  have hspatial (k : ℕ) (hk : k ≤ max order 2) (b : ℝ≥0)
      (hb : (b : ℝ≥0∞) < criticalIntensity L)
      (ht : B * entryR L ≤ flowTime L b) (hs : flowTime L b ≤ entryS0 L) :=
    spatial k L ((Finset.le_sup (f := Lp) (Finset.mem_range.mpr (Nat.lt_succ_of_le hk))).trans hLp)
      b hb (hBcL.trans ht) hs
  have hhistory (a : ℝ≥0) (ha : (a : ℝ≥0∞) < criticalIntensity L)
      (ht : B * entryR L ≤ flowTime L a) (hs : flowTime L a ≤ entryS0 L)
      (b : ℝ≥0) (hb : (b : ℝ≥0∞) < criticalIntensity L)
      (ht' : B * entryR L ≤ flowTime L b) (hs' : flowTime L b ≤ entryS0 L)
      (hgap : |flowTime L a - flowTime L b| ≤ K * Real.log (1 / entryJ L)) :=
    history L hLhist a ha (hBhL.trans ht) hs b hb (hBhL.trans ht') hs' hgap
  refine ⟨fun b hb ht hs => earlyG b hb (hBcL.trans ht) hs, ?_, ?_, ?_, ?_, ?_⟩
  · intro b hb ht hs
    obtain ⟨hi, hi'⟩ := energy b hb (hBcL.trans ht) hs
    exact ⟨hi, hi'.trans hCcAbs⟩
  · intro b hb ht hs
    exact (weak b hb (hBcL.trans ht) hs).trans (ENNReal.ofReal_le_ofReal hCcAbs)
  · intro b hb ht hs
    have ht' : entryS0 L / 32 ≤ flowTime L b :=
      (by unfold entryS0; linarith only [sq_nonneg (entryR L)] : entryS0 L / 32 ≤ entryS0 L / 2).trans ht
    have ht'' := (hin ht').2
    obtain ⟨_, hm⟩ := hspatial 2 (le_max_right _ _) b hb ht'' hs
    have hσσ := sigma_estimate hL hb (earlyG b hb (hBcL.trans ht'') hs) (hgeom b hb ht' hs).2
      (by norm_num : 1 ≤ 2) (hCp 2) hm
    norm_num [S] at hσσ ⊢
    exact hσσ
  · dsimp only
    intro a ha ht hs b hb ht' hs' hgap
    obtain ⟨hG, hχa, hχb, hξ, hlo, hhi, hξr, hGr⟩ := hhistory a ha ht hs b hb ht' hs' hgap
    exact ⟨hG, hχa, hχb, hξ,
      (mul_le_mul_of_nonneg_right (min_le_right _ _) hj.le).trans hlo,
      hhi, hξr, hGr⟩
  intro b hb ht hs
  dsimp only
  obtain ⟨hlook, hstart⟩ := hin ht
  have hG := earlyG b hb (hBcL.trans hstart) hs
  have hχ := chiReal_pos (show ENNReal.ofReal (b : ℝ) < criticalIntensity L by simpa using hb)
  obtain ⟨hG', hV, _⟩ := hdeviation b hb hstart hs
  have hB' : flowB L b ≤ 3 / 2 := by
    rw [flowB, div_le_iff₀ (show 0 < flowG L b by linarith)]
    have hr := Real.sqrt_le_sqrt (flowG_flowV_bounds hL hb).2.2.2
    rw [Real.sqrt_one] at hr
    linarith
  have hbhalf : (1 / 2 : ℝ) ≤ b := by
    by_contra! hbsmall
    have he' : (b : ℝ) ≤ (((1 - entryJ L ^ (1 / 100 : ℝ)).toNNReal : ℝ≥0) : ℝ) := by
      rw [Real.coe_toNNReal _ (by linarith)]
      linarith
    obtain ⟨_, _, _, _, _, _, hupper, _⟩ := walk L hL b (NNReal.coe_le_coe.mp he')
    have hgap : (1 / 2 : ℝ) ≤ 1 - (b : ℝ) := by linarith
    have hinv : (1 - (b : ℝ))⁻¹ ≤ 2 := by
      simpa using (inv_le_inv₀ (by linarith : (0 : ℝ) < 1 - (b : ℝ)) (by norm_num)).mpr hgap
    have hbounded : chiReal L b ≤ Cw * 2 := hupper.trans (mul_le_mul_of_nonneg_left hinv (by linarith))
    have hlarge := (show 4 * Cw ≤ D from le_max_right _ _).trans (hgrowth' b hb ht)
    linarith only [hbounded, hlarge, hCw]
  have hbpos : 0 < b := NNReal.coe_pos.mp (by linarith)
  obtain ⟨_, _, _, hdt, hdg, hdv, hds, hlo, _, hrates, he1, he2, _, hK4⟩ :=
    point b hb (hBcL.trans hstart) hs
  have hLam := (mul_pos hcLam hj).trans_le hlo
  obtain ⟨hdLam, hderLam⟩ := h_lambda_flow L hL b hbpos hb
  have hrateLam : |timeDeriv L (flowLambda L) b / flowLambda L b| ≤
      2 * |vRate L b| + 3 * |uRate L b| := by
    rw [hderLam, mul_div_cancel_right₀ _ hLam.ne']
    exact (abs_sub _ _).trans_eq (by rw [abs_mul, abs_mul]; norm_num)
  have hsmallRates : |gRate L b| + |vRate L b| + |uRate L b| +
      |timeDeriv L (flowLambda L) b / flowLambda L b| ≤ Cabs * entryJ L := by
    apply le_trans ?_ (mul_le_mul_of_nonneg_right (show 4 * Cc ≤ Cabs from
      (by linarith : 4 * Cc ≤ 12 * Cc).trans (le_max_right _ _)) hj.le)
    linarith only [hrateLam, hrates, abs_nonneg (gRate L b), abs_nonneg (vRate L b)]
  have hvariance := (coarse_variances hCc hj hj₁ hjR he1 he2).trans <|
    ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right
      (show 2 * Cc ≤ Cabs from (by linarith : 2 * Cc ≤ 12 * Cc).trans (le_max_right _ _)) hj.le)
  obtain ⟨hp, _, _, _, _, _, hscalar, _⟩ := scalar L hL b hb
  have hscalar' := Auxiliary513.normalized_scalar hL hb hCc hG hK4 hscalar
  have hloss : ((lossP L b).toReal + lossQ L b) / (flowG L b ^ 2 * chiReal L b ^ 3) ≤
      Cabs * entryJ L := by
    refine (div_le_div_of_nonneg_right ?_ (by positivity)).trans
      (hscalar'.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hj.le))
    obtain ⟨_, _, _, _, _, _, _, _, hq⟩ := deficit_positivity hL hb
    linarith only [hq]
  obtain ⟨hξ, hstep⟩ := hgeom b hb ht hs
  have hz := (zero_lt_one.trans_le (one_le_zetaReal (show
    ENNReal.ofReal (b : ℝ) < criticalIntensity L by simpa using hb)))
  obtain ⟨hχP, hclock, hlattice⟩ := clock_bounds hL hb hbhalf hG
    ((by norm_num : (6 : ℝ) ≤ 12).trans (le_max_left _ _)) (hgrowth b hb ht)
  have hχA : entryJ L ^ (-A) ≤ chiReal L b :=
    (Real.rpow_le_rpow_of_exponent_ge hj hj₁ (neg_le_neg (le_max_left _ _))).trans hχP
  have hlattice' : (clockScale L b)⁻¹ + ((entryJ L)⁻¹ * flowG L b * chiReal L b)⁻¹ ≤
      min (entryJ L ^ A) (entryJ L ^ (20 : ℕ)) := by
    apply hlattice.trans (le_min (Real.rpow_le_rpow_of_exponent_ge hj hj₁ (le_max_left _ _)) _)
    rw [← Real.rpow_natCast (entryJ L) 20]
    exact Real.rpow_le_rpow_of_exponent_ge hj hj₁ (le_max_right A 20)
  refine ⟨hlook, (min_le_left _ _).trans hG, (min_le_left _ _).trans (by linarith),
    hB'.trans ((by norm_num : (3 / 2 : ℝ) ≤ 2).trans (le_max_left _ _)),
    hξ, hz, hLam, hbhalf, (beta_le_flowB hL hb).trans hB', hdt, hdg, hdv, hds, hdLam,
    hsmallRates, hvariance, hp, hloss, ?_, hχA, hclock, hlattice', ?_⟩
  · intro k hk hk'
    have hko : k ∈ orders := Finset.mem_Icc.mpr ⟨hk, hk'⟩
    let i : orders := ⟨k, hko⟩
    have hLi : Lv i ≤ L :=
      (Finset.le_sup (f := Lv) (Finset.mem_univ i)).trans hLv
    obtain ⟨hfinite, hvol⟩ := volume i L hLi b hb (hBcL.trans hstart) hs
    obtain ⟨hsum, hm⟩ := hspatial k (hk'.trans (le_max_left _ _)) b hb hstart hs
    obtain ⟨hsig, hsig'⟩ := sigma_estimate hL hb hG hstep hk (hCp k) hm
    have hCv' : Cv i ≤ Cmom k := by simp only [Cmom, dite_eq_left hko, i, le_max_left]
    have hCm : Cp k + S k ≤ Cmom k := by simp only [Cmom, dite_eq_left hko, le_max_right]
    have hsum' : twoPointMoment L b (2 * k) + sigmaMoment L b (2 * k) ≤
        Cmom k * corrLength L b ^ (2 * k) := calc
      _ ≤ Cp k * corrLength L b ^ (2 * k) + S k * corrLength L b ^ (2 * k) :=
        add_le_add hm hsig'
      _ = (Cp k + S k) * corrLength L b ^ (2 * k) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hCm (pow_nonneg hξ.le _)
    have hshape := Auxiliary1097.shape_moment hb hk hξ hsum hm
    refine ⟨hfinite, hvol.trans hCv', hsum, hsig, hsum', hshape.trans (ENNReal.ofReal_le_ofReal ?_)⟩
    exact (le_add_of_nonneg_right (hS k).le).trans hCm
  intro a hab ha
  exact intensity_difference hL hsmall (fun a ha ht hs b hb ht' hs' hgap => by
    obtain ⟨hG, _, _, _, _, _, _, hdiff⟩ := hhistory a ha ht hs b hb ht' hs' hgap
    exact ⟨hG, hdiff⟩) hb hlook hstart hs hab ha

end Z6
