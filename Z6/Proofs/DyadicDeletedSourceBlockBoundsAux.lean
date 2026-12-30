module

public import Mathlib
public import Z6.Defs.Sec3
public import Z6.Foundations.EntryParameters
import Z6.Common.FlowRatesContinuous
import Z6.Evolution.MarkResidualAndKernelIdentities
import Z6.Proofs.CommonBoundaryWeightForm
import Z6.Proofs.CriticalDistanceIntegralInLogTime
import Z6.Proofs.EntryCalibratedScalarSlopesAux2
import Z6.Proofs.SmoothedPivotalGoodPartBoundAux2

/-! # Analytic estimates for dyadic deleted-source blocks -/

public section

open MeasureTheory UnitAddTorus Filter Set
open scoped NNReal ENNReal Topology ComplexConjugate

namespace Z6.Auxiliary349

abbrev Site := Fin 6 → ℤ

-- From Z6.Proofs.VolumeMarkedTwoPointRatioFlowAux.monotone_percolation_integral.
private theorem increasing_expectation {L : ℕ} {β γ : ℝ≥0} (hle : β ≤ γ)
    {F : (Bond → Bool) → ℝ≥0∞} (hm : Measurable F) (hF : Monotone F) :
    (∫⁻ ω, F ω ∂percolationMeasure L β) ≤ ∫⁻ ω, F ω ∂percolationMeasure L γ := by
  simp only [Bridge.percolationMeasure_eq_map, lintegral_map hm Bridge.measurable_toBondConfig]
  apply PercLib.Probability.lintegral_prodBernoulli_mono _ _
    (fun e => PercLib.Percolation.Bond.intensityProfile_mono _ hle e)
    (hm.comp Bridge.measurable_toBondConfig)
  intro ω η h
  apply hF
  intro e
  exact Bool.le_iff_imp.2 fun he => (Bridge.toBondConfig_apply _ _).2
    (h ((Bridge.toBondConfig_apply _ _).1 he))

private theorem deleted_mono (L : ℕ) (U : Finset Site) (u v : Site) :
    Monotone (fun β : ℝ≥0 => (twoPointOff L β U u v).toReal) := by
  intro β γ hβγ
  let S := {ω | v ∈ clusterOff U ω u}
  have hS : MeasurableSet S := Auxiliary257.measurableSet_mem_clusterOff U u v
  apply ENNReal.toReal_mono (measure_ne_top _ _)
  change percolationMeasure L β S ≤ percolationMeasure L γ S
  simp_rw [← lintegral_indicator_one hS]
  apply increasing_expectation hβγ (measurable_const.indicator hS)
  intro ω η hωη
  by_cases hω : ω ∈ S
  · have hη : η ∈ S := by
      have hclose : closeAt U ω ≤ closeAt U η := by
        intro e
        simp only [closeAt]
        split <;> first | rfl | exact hωη e
      exact ⟨hω.1, cluster_mono hclose u hω.2⟩
    simp [hω, hη]
  · simp [hω]

private theorem marked_num_mono (L : ℕ) (w : Site) :
    Monotone (fun β : ℝ≥0 => volumeMarkedTwoPoint L β w) := by
  intro β γ hβγ
  let S := {ω | w ∈ cluster ω 0}
  have hS : MeasurableSet S := measurableSet_mem_cluster w
  change (∫⁻ ω in S, ((cluster ω 0).encard : ℝ≥0∞) ∂percolationMeasure L β) ≤
    ∫⁻ ω in S, ((cluster ω 0).encard : ℝ≥0∞) ∂percolationMeasure L γ
  rw [← lintegral_indicator hS, ← lintegral_indicator hS]
  apply increasing_expectation hβγ (measurable_encard_cluster.indicator hS)
  intro ω η hωη
  have hcl := cluster_mono hωη (0 : Site)
  by_cases hw : ω ∈ S
  · have hw' : η ∈ S := hcl hw
    simpa [hw, hw'] using (show ((cluster ω 0).encard : ℝ≥0∞) ≤ (cluster η 0).encard by gcongr)
  · simp [hw]

private theorem marked_nonneg (L : ℕ) (β : ℝ≥0) (w : Site) :
    0 ≤ markedKernel L β w :=
  div_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg

private theorem marked_domination {L : ℕ} {β γ : ℝ≥0} (hle : β ≤ γ)
    (hβ : (β : ℝ≥0∞) < criticalIntensity L) (hγ : (γ : ℝ≥0∞) < criticalIntensity L)
    {A : ℝ} (hm : (volumeMoment L γ 2).toReal ≤ A * (volumeMoment L β 2).toReal)
    (w : Site) : markedKernel L β w ≤ A * markedKernel L γ w := by
  have hβm : 0 < (volumeMoment L β 2).toReal := by
    rw [volumeMoment_two, volumeSecondMoment_toReal_eq hβ]
    exact mul_pos (chiReal_pos (by simpa using hβ))
      (zero_lt_one.trans_le (one_le_zetaReal (by simpa using hβ)))
  have hγm : 0 < (volumeMoment L γ 2).toReal := by
    rw [volumeMoment_two, volumeSecondMoment_toReal_eq hγ]
    exact mul_pos (chiReal_pos (by simpa using hγ))
      (zero_lt_one.trans_le (one_le_zetaReal (by simpa using hγ)))
  have hnum := ENNReal.toReal_mono (ne_top_of_le_ne_top (volumeMoment_lt_top hγ 2).ne
    (by rw [← Auxiliary75.volumeMarked_sum]; exact le_tsum _ w)) (marked_num_mono L w hle)
  rw [markedKernel, markedKernel, ← mul_div_assoc]
  apply (div_le_div_iff₀ hβm hγm).2
  exact (mul_le_mul_of_nonneg_right hnum hγm.le).trans
    (by simpa [mul_left_comm, mul_comm, mul_assoc] using
      mul_le_mul_of_nonneg_left hm (ENNReal.toReal_nonneg (a := volumeMarkedTwoPoint L γ w)))

private theorem marked_measurable (L : ℕ) (w : Site) :
    Measurable (fun β : ℝ≥0 => markedKernel L β w) := by
  have hm : Monotone (fun β : ℝ≥0 => volumeMoment L β 2) :=
    fun _ _ h => increasing_expectation h (measurable_encard_cluster.pow_const 2)
      (fun _ _ hω => pow_le_pow_left' (by exact_mod_cast Set.encard_mono (cluster_mono hω 0)) 2)
  exact (ENNReal.measurable_toReal.comp (marked_num_mono L w).measurable).div
    (ENNReal.measurable_toReal.comp hm.measurable)

private theorem on_history_deriv {L : ℕ} (hL : 1 ≤ L) {l x : ℝ} {B : ℝ → ℝ≥0}
    (hB : ContinuousOn B (Icc l x))
    (hsub : ∀ y ∈ Icc l x, (B y : ℝ≥0∞) < criticalIntensity L)
    (hpos : ∀ y ∈ Icc l x, 0 < (B y : ℝ))
    (hinv : ∀ y ∈ Icc l x, chiReal L (B y) = y)
    (U : Finset Site) (u v : Site) {y : ℝ} (hy : y ∈ Ioo l x) :
    deriv (fun z => (twoPointOff L (B z) U u v).toReal) y = sigmaOff L (B y) U u v := by
  let f := fun t : ℝ => (twoPointOff L t.toNNReal U u v).toReal
  let g := fun z : ℝ => (B z : ℝ)
  let τ := fun z => (twoPointOff L (B z) U u v).toReal
  let c := flowG L (B y) * chiReal L (B y) ^ 2
  have hcy : ENNReal.ofReal (g y) < criticalIntensity L := by
    simpa [g] using hsub y (Ioo_subset_Icc_self hy)
  have hgy := hpos y (Ioo_subset_Icc_self hy)
  have ⟨hG, hc⟩ := Auxiliary745.chi_deriv hL hgy.le hcy
  have hc' : HasDerivAt (chiReal L) c (g y) := hc.hasDerivAt (Ici_mem_nhds hgy)
  have hc₀ : c ≠ 0 := (mul_pos hG (sq_pos_of_pos (chiReal_pos hcy))).ne'
  have hloc : ∀ᶠ z in 𝓝 y, chiReal L (g z) = z :=
    (show ∀ᶠ z in 𝓝 y, z ∈ Icc l x from Icc_mem_nhds hy.1 hy.2).mono hinv
  have hg : HasDerivAt g c⁻¹ y :=
    hc'.of_local_left_inverse
      ((NNReal.continuous_coe.comp_continuousOn hB).continuousAt (Icc_mem_nhds hy.1 hy.2))
      hc₀ hloc
  change deriv τ y = derivWithin f (Ici 0) (g y) / c
  rw [derivWithin_of_mem_nhds (Ici_mem_nhds hgy)]
  by_cases hf : DifferentiableAt ℝ f (g y)
  · have hcomp : f ∘ g = τ := by
      funext z
      simp only [f, g, τ, Function.comp_apply, Real.toNNReal_coe]
    rw [div_eq_mul_inv, ← hcomp]
    exact (hf.hasDerivAt.comp y hg).deriv
  · have hne : ¬ DifferentiableAt ℝ τ y := by
      intro ht
      apply hf
      have hlocal : (τ ∘ chiReal L) =ᶠ[𝓝 (g y)] f := by
        have htI := hc'.continuousAt.eventually (show Icc l x ∈ 𝓝 (chiReal L (g y)) by
          rw [hinv y (Ioo_subset_Icc_self hy)]
          exact Icc_mem_nhds hy.1 hy.2)
        have htSub : Ico 0 (criticalIntensity L).toReal ∈ 𝓝 (g y) := by
          have h := Auxiliary745.coe_mem hL (hsub y (Ioo_subset_Icc_self hy))
          exact mem_of_superset (Ioo_mem_nhds hgy h.2) Ioo_subset_Ico_self
        filter_upwards [htI, htSub] with t ht ht'
        have htEq := (Auxiliary745.chi_strictMonoOn hL).1.injOn
          (Auxiliary745.coe_mem hL (hsub _ ht)) ht' (hinv _ ht)
        change (twoPointOff L (B (chiReal L t)) U u v).toReal =
          (twoPointOff L t.toNNReal U u v).toReal
        have he : B (chiReal L t) = t.toNNReal :=
          NNReal.coe_injective (htEq.trans (Real.coe_toNNReal t ht'.1).symm)
        rw [he]
      have hEq := hinv y (Ioo_subset_Icc_self hy)
      exact ((ht.hasDerivAt.comp_of_eq (g y) hc' hEq.symm).congr_of_eventuallyEq hlocal.symm).differentiableAt
    change deriv τ y = deriv f (g y) / c
    rw [deriv_zero_of_not_differentiableAt hne, deriv_zero_of_not_differentiableAt hf, zero_div]

private theorem marked_norm {L : ℕ} {β : ℝ≥0} (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    {A : ℝ} (hA : 0 < A) (hI : markedSquareIntegral L β ≤ A) :
    eLpNorm (markedKernel L β) 1 Measure.count = 1 ∧
    scaledNorm L β 2 (markedKernel L β) ≤ ENNReal.ofReal (Real.sqrt A) := by
  have hm := Auxiliary75.marked_mass hβ
  have hq := marked_nonneg L β
  refine ⟨?_, ?_⟩
  · rw [eLpNorm_one_eq_lintegral_eNorm (measurable_of_countable _).aestronglyMeasurable,
      lintegral_count, ← ENNReal.ofReal_one]
    simp_rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (hq _)]
    rw [← ENNReal.ofReal_tsum_of_nonneg hq hm.1, hm.2]
  · have he : eLpNorm (markedKernel L β) 2 Measure.count ^ 2 =
        ∑' w, ENNReal.ofReal (markedKernel L β w ^ 2) := by
      rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top
        (measurable_of_countable _).aestronglyMeasurable, ← ENNReal.rpow_natCast,
        ← ENNReal.rpow_mul, lintegral_count]
      norm_num
      exact tsum_congr fun w => by
        rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (hq w),
          ENNReal.ofReal_pow (hq w)]
    have h := (Auxiliary426.parseval_marked hβ).trans (ENNReal.ofReal_le_ofReal hI)
    apply (ENNReal.rpow_le_rpow_iff (by norm_num : (0 : ℝ) < 2)).1
    simp only [ENNReal.rpow_two]
    rw [scaledNorm, mul_pow, he, ← ENNReal.ofReal_pow (Real.sqrt_nonneg A), Real.sq_sqrt hA.le]
    convert h using 2
    rw [← ENNReal.ofReal_pow (Real.rpow_nonneg (corrLength_nonneg ..) _)]
    congr 1
    norm_num [ENNReal.toReal_ofNat]
    ring

theorem small_coupling (c₀ Cw : ℝ) (hc₀ : 0 < c₀) :
    ∃ N : ℕ, ∀ L ≥ N, ∀ d : ℝ, 0 < d → d ≤ c₀⁻¹ * entryJ L →
      d ≤ 1 / 2 ∧ d ≤ c₀ ^ 2 ∧ Cw * d * Real.log (1 / d) ≤ 1 / 2 := by
  have hf : Continuous (fun d : ℝ => Cw * -(d * Real.log d)) :=
    Real.continuous_mul_log.neg.const_mul Cw
  have hs : {d : ℝ | Cw * -(d * Real.log d) < 1 / 2} ∈ 𝓝 0 :=
    hf.continuousAt.preimage_mem_nhds (Iio_mem_nhds (by norm_num))
  obtain ⟨e, he, hball⟩ := Metric.mem_nhds_iff.mp hs
  have ht : Tendsto (fun L : ℕ => c₀⁻¹ * entryJ L) atTop (𝓝 0) := by
    simpa using Auxiliary603.tendsto_entryJ.const_mul c₀⁻¹
  obtain ⟨N, hN⟩ := eventually_atTop.1 (ht.eventually
    (Iio_mem_nhds (show 0 < min e (min (1 / 2) (c₀ ^ 2)) by positivity)))
  refine ⟨N, ?_⟩
  intro L hL d hd hle
  have hb := hle.trans_lt (hN L hL)
  have hd₁ := lt_min_iff.mp hb
  have hd₂ := lt_min_iff.mp hd₁.2
  have he' : d ∈ Metric.ball (0 : ℝ) e := by
    simpa [Metric.mem_ball, Real.dist_eq, abs_of_pos hd] using hd₁.1
  have h := hball he'
  change Cw * -(d * Real.log d) < 1 / 2 at h
  refine ⟨hd₂.1.le, hd₂.2.le, ?_⟩
  simpa only [one_div, Real.log_inv, mul_neg, mul_assoc] using h.le

theorem history_time {W d x y : ℝ} (hd : 0 < d) (hx : 0 < x)
    (h : d ^ W * x ≤ y) :
    Real.log x - Real.log y ≤ W * Real.log (1 / d) := by
  have hlog := Real.log_le_log (mul_pos (Real.rpow_pos_of_pos hd _) hx) h
  rw [Real.log_mul (Real.rpow_pos_of_pos hd _).ne' hx.ne', Real.log_rpow hd] at hlog
  rw [one_div, Real.log_inv]
  linarith

private theorem mark_ratio {x y z Z Y1 Z1 : ℝ} (hx : 0 < x) (hy : 0 < y)
    (hz : 0 ≤ z) (hzy : z / 2 ≤ y) (hZ : 0 ≤ Z)
    (hy1 : 1 / 2 * (Z * (y / x) ^ 2) ≤ Y1)
    (hz1 : Z1 ≤ 3 / 2 * (Z * (z / x) ^ 2)) :
    z * Z1 ≤ 24 * (y * Y1) := by
  have hquot : z / x ≤ 2 * (y / x) := by
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right (by linarith) hx.le
  have hsq := pow_le_pow_left₀ (div_nonneg hz hx.le) hquot 2
  have hZ1 : Z1 ≤ 12 * Y1 := by
    have h := mul_le_mul_of_nonneg_left hsq hZ
    linarith
  have hY : 0 ≤ Y1 := (by positivity : 0 ≤ 1 / 2 * (Z * (y / x) ^ 2)).trans hy1
  calc
    z * Z1 ≤ z * (12 * Y1) := mul_le_mul_of_nonneg_left hZ1 hz
    _ ≤ (2 * y) * (12 * Y1) := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    _ = 24 * (y * Y1) := by ring

private theorem norm_mul {c : ℝ} (hc : 0 ≤ c) (f : Site → ℝ) (p : ℝ≥0∞) :
    eLpNorm (c • f) p Measure.count = ENNReal.ofReal c * eLpNorm f p Measure.count := by
  rw [eLpNorm_const_smul, Real.eNorm_eq_ofReal_abs, abs_of_nonneg hc]

private theorem scaled_mul (L : ℕ) (β : ℝ≥0) {c : ℝ} (hc : 0 ≤ c) (f : Site → ℝ) :
    scaledNorm L β 2 (c • f) = ENNReal.ofReal c * scaledNorm L β 2 f := by
  simp only [scaledNorm, norm_mul hc, mul_left_comm]

private theorem good_le_major {b m e : ℝ} (hb : 0 ≤ b) (hm : 0 ≤ m) (he : 0 ≤ e)
    (h : b ≤ m + e) :
    0 ≤ b * (m / (m + e)) ∧ b * (m / (m + e)) ≤ m ∧ m / (m + e) ≤ 1 := by
  have hnon := add_nonneg hm he
  obtain hzero | hpos := hnon.eq_or_lt
  · simp [← hzero, hm]
  have hdiv := div_nonneg hm hnon
  exact ⟨mul_nonneg hb hdiv,
    (mul_le_mul_of_nonneg_right h hdiv).trans_eq (by field_simp),
    (div_le_iff₀ hpos).2 (by linarith)⟩

theorem assemble_blocks {L : ℕ} (hL : 1 ≤ L) {x₀ x : ℝ} (hx : 0 < x)
    (hx₀ : 0 < x₀) (hx₀x : x₀ ≤ x) {B : ℝ → ℝ≥0}
    (hBc : ContinuousOn B (Icc x₀ x))
    (hsub : ∀ y ∈ Icc x₀ x, (B y : ℝ≥0∞) < criticalIntensity L)
    (hpos : ∀ y ∈ Icc x₀ x, 0 < (B y : ℝ))
    (hχinv : ∀ y ∈ Icc x₀ x, chiReal L (B y) = y)
    (hBmono : MonotoneOn B (Icc x₀ x)) {Cs C A : ℝ}
    (hCs : 0 < Cs) (hC : 0 < C) (hA : 0 < A)
    {Z : ℝ} (hZ : 0 ≤ Z) {P : ℝ}
    {err₀ : Finset Site → Site → ℝ → Site → ℝ} :
    let τ := fun (U : Finset Site) (u v : Site) y => (twoPointOff L (B y) U u v).toReal
    let σ := fun (U : Finset Site) (u v : Site) y => sigmaOff L (B y) U u v
    let H := fun y => Real.log (1 / flowLambda L (B y))
    ∀ (g b E : Finset Site → Site → Site → ℝ → ℝ),
    (∀ U u v, IntervalIntegrable (g U u v) volume x₀ x ∧
      IntervalIntegrable (fun y => E U u v y * b U u v y) volume x₀ x) →
    (∀ U u v y, b U u v y = σ U u v y - g U u v y * τ U u v y) →
    (∀ U u v y, y ∈ Icc x₀ x → 1 ≤ E U u v y ∧ E U u v y ≤ 2) →
    (∀ y ∈ Icc x₀ x, 0 ≤ H y ∧ H y ≤ 2 * H x ∧
      1 / 2 * (Z * (y / x) ^ 2) ≤ zetaReal L (B y) ∧
      zetaReal L (B y) ≤ 3 / 2 * (Z * (y / x) ^ 2)) →
    (∀ z ∈ Icc x₀ x, markedSquareIntegral L (B z) ≤ A) →
    (∀ U u y, y ∈ Icc x₀ x → (∀ v, 0 ≤ err₀ U u y v) ∧
      scaledNorm L (B y) 2 (err₀ U u y) ≤ ENNReal.ofReal (Cs * flowLambda L (B y) ^ P)) →
    (∀ U u v y, y ∈ Icc x₀ x →
      let m := Cs * H y ^ 4 * markedKernel L (B y) (v - u)
      0 ≤ b U u v y ∧ b U u v y ≤ σ U u v y ∧ b U u v y ≤ m + err₀ U u y v ∧
      σ U u v y ≤ τ U u v y / (y * H y ^ 2) + m + err₀ U u y v) →
    C = 768 * Cs * (1 + Real.sqrt A) →
    ∃ err : Finset Site → Site → ℝ → Site → ℝ,
    let major := fun u v y => C * H y ^ 4 * markedKernel L (B y) (v - u)
    (∀ U u y, y ∈ Icc x₀ x → (∀ v, 0 ≤ err U u y v) ∧
      scaledNorm L (B y) 2 (err U u y) ≤ ENNReal.ofReal (C * flowLambda L (B y) ^ P)) ∧
    (∀ U u v y, y ∈ Icc x₀ x →
      0 ≤ b U u v y ∧ b U u v y ≤ σ U u v y ∧ b U u v y ≤ major u v y + err U u y v ∧
      σ U u v y ≤ τ U u v y / (y * H y ^ 2) + major u v y + err U u y v) ∧
    ∀ z ∈ Icc x₀ x, ∃ k : Site → ℝ, (∀ v, 0 ≤ k v) ∧
      eLpNorm k 1 Measure.count + scaledNorm L (B z) 2 k ≤ ENNReal.ofReal (C * H x ^ 4 * z) ∧
      ∀ l ∈ Icc (max x₀ (z / 2)) z, ∀ U u v,
        let good := fun y => b U u v y * (major u v y / (major u v y + err U u y v))
        let block := ∫ y in l..z, E U u v y * b U u v y
        IntervalIntegrable (fun y => E U u v y * b U u v y) volume l z ∧
        IntervalIntegrable (fun y => E U u v y * good y) volume l z ∧
        0 ≤ block ∧ block ≤ 2 * (τ U u v z - τ U u v l) ∧
        2 * (τ U u v z - τ U u v l) ≤ 2 * τ U u v z ∧
        (∫ y in l..z, E U u v y * good y) ≤ k (v - u) := by
  classical
  intro τ σ H g b E hvInt hb_eq hE hH henergy herr₀ hsrc₀ hCeq
  have hCsC : Cs ≤ C := by
    rw [hCeq]
    nlinarith [mul_nonneg hCs.le (Real.sqrt_nonneg A)]
  have hHc : ContinuousOn H (Icc x₀ x) := by
    have hdC := (Common.ParametricScore.flowLambda_continuousOn hL).comp
      (NNReal.continuous_coe.comp_continuousOn hBc)
      (fun y hy => ⟨hpos y hy, by simpa using hsub y hy⟩)
    have hp (y : ℝ) (hy : y ∈ Icc x₀ x) :=
      flowLambda_pos hL (hpos y hy) (by simpa using hsub y hy)
    exact (continuousOn_const.div hdC (fun y hy => (hp y hy).ne')).log
      (fun y hy => (one_div_pos.mpr (hp y hy)).ne')
  let μ := volume.restrict (Icc x₀ x)
  have hHm : AEMeasurable H μ := hHc.aemeasurable measurableSet_Icc
  have hBm : AEMeasurable B μ := hBc.aemeasurable measurableSet_Icc
  let m := fun (u v : Site) (y : ℝ) => Cs * H y ^ 4 * markedKernel L (B y) (v - u)
  let r := C / Cs
  have hr : 0 < r := div_pos hC hCs
  have hr₁ : 1 ≤ r := (le_div_iff₀ hCs).mpr (by simpa using hCsC)
  have hrC : r * Cs = C := div_mul_cancel₀ _ hCs.ne'
  let e := fun U u y v => max 0 (max (b U u v y - m u v y)
    (σ U u v y - (τ U u v y / (y * H y ^ 2) + m u v y)))
  have he0 (U : Finset Site) (u : Site) (y : ℝ) (v : Site) : 0 ≤ e U u y v :=
    le_max_left ..
  have hσd (U : Finset Site) (u v : Site) :
      EqOn (deriv (τ U u v)) (σ U u v) (Ioo x₀ x) :=
    fun _ hy => on_history_deriv hL hBc hsub hpos hχinv U u v hy
  have hσae (U : Finset Site) (u v : Site) : deriv (τ U u v) =ᵐ[μ] σ U u v := by
    change _ =ᵐ[volume.restrict (Icc x₀ x)] _
    rw [← restrict_Ioo_eq_restrict_Icc]
    exact ae_restrict_of_forall_mem measurableSet_Ioo (hσd U u v)
  have hmeas (U : Finset Site) (u v : Site) :
      AEMeasurable (fun y => m u v y / (m u v y + e U u y v)) μ := by
    have hτm := (deleted_mono L U u v).measurable.comp_aemeasurable hBm
    have hσm := (measurable_deriv (τ U u v)).aemeasurable.congr (hσae U u v)
    have hcoef : AEMeasurable (g U u v) μ :=
      ((intervalIntegrable_iff_integrableOn_Icc_of_le hx₀x).mp (hvInt U u v).1).aemeasurable
    have hbm : AEMeasurable (b U u v) μ :=
      (hσm.sub (hcoef.mul hτm)).congr (Eventually.of_forall fun y => (hb_eq U u v y).symm)
    have hmm : AEMeasurable (m u v) μ :=
      (aemeasurable_const.mul (hHm.pow_const 4)).mul
        ((marked_measurable L (v - u)).comp_aemeasurable hBm)
    have hcap := hτm.div (measurable_id.aemeasurable.mul (hHm.pow_const 2))
    exact hmm.div (hmm.add (aemeasurable_const.max ((hbm.sub hmm).max (hσm.sub (hcap.add hmm)))))
  have hm0 (u v : Site) (y : ℝ) : 0 ≤ m u v y :=
    mul_nonneg (mul_nonneg hCs.le (by positivity)) (marked_nonneg ..)
  have hb_bound (U : Finset Site) (u v : Site) (y : ℝ) (hy : y ∈ Icc x₀ x) :
      0 ≤ b U u v y ∧ b U u v y ≤ σ U u v y ∧
        b U u v y ≤ m u v y + e U u y v ∧
        σ U u v y ≤ τ U u v y / (y * H y ^ 2) + m u v y + e U u y v := by
    have hs := hsrc₀ U u v y hy
    refine ⟨hs.1, hs.2.1, ?_, ?_⟩
    · have h := (le_max_left _ _).trans (le_max_right 0
          (max (b U u v y - m u v y) (σ U u v y - (τ U u v y / (y * H y ^ 2) + m u v y))))
      linarith
    · have h := (le_max_right _ _).trans (le_max_right 0
          (max (b U u v y - m u v y) (σ U u v y - (τ U u v y / (y * H y ^ 2) + m u v y))))
      linarith
  refine ⟨fun U u y => r • e U u y, ?_⟩
  intro major
  have hmajor (u v : Site) (y : ℝ) : major u v y = r * m u v y := by
    dsimp [major, m]
    rw [← hrC]
    ring
  refine ⟨?_, ?_, ?_⟩
  · intro U u y hy
    obtain ⟨he₀, hnorm₀⟩ := herr₀ U u y hy
    refine ⟨fun v => mul_nonneg hr.le (he0 U u y v), ?_⟩
    rw [scaled_mul L (B y) hr.le]
    have heDom (v : Site) : e U u y v ≤ err₀ U u y v := by
      have hs := hsrc₀ U u v y hy
      exact max_le (he₀ v) (max_le (by exact sub_le_iff_le_add.mpr (by simpa [m, add_comm] using hs.2.2.1))
        (by exact sub_le_iff_le_add.mpr (by simpa [m, add_comm, add_left_comm] using hs.2.2.2)))
    have hnorm : scaledNorm L (B y) 2 (e U u y) ≤ scaledNorm L (B y) 2 (err₀ U u y) := by
      unfold scaledNorm
      gcongr
      exact eLpNorm_mono (measurable_of_countable _).aestronglyMeasurable
        (fun v => by simpa [abs_of_nonneg (he0 U u y v), abs_of_nonneg (he₀ v)] using heDom v)
    calc
      _ ≤ ENNReal.ofReal r * ENNReal.ofReal (Cs * flowLambda L (B y) ^ P) := by
        gcongr
        exact hnorm.trans hnorm₀
      _ = _ := by rw [← ENNReal.ofReal_mul hr.le, ← mul_assoc, hrC]
  · intro U u v y hy
    obtain ⟨hb0, hbs, hbm, hσm⟩ := hb_bound U u v y hy
    rw [hmajor]
    change _ ∧ _ ∧ b U u v y ≤ r * m u v y + r * e U u y v ∧
      σ U u v y ≤ τ U u v y / (y * H y ^ 2) + r * m u v y + r * e U u y v
    have hm' := mul_le_mul_of_nonneg_right hr₁ (hm0 u v y)
    have he' := mul_le_mul_of_nonneg_right hr₁ (he0 U u y v)
    exact ⟨hb0, hbs, by linarith, by linarith⟩
  · intro z hz
    let D := 768 * Cs * H x ^ 4
    let k : Site → ℝ := (D * z) • markedKernel L (B z)
    have hD : 0 ≤ D := by dsimp [D]; positivity
    have hz0 : 0 ≤ z := (hx₀.trans_le hz.1).le
    have hDz := mul_nonneg hD hz0
    have ⟨hmass, hnorm⟩ := marked_norm (hsub z hz) hA (henergy z hz)
    refine ⟨k, fun w => mul_nonneg hDz (marked_nonneg ..), ?_, ?_⟩
    · dsimp only [k]
      rw [norm_mul hDz, hmass, scaled_mul L (B z) hDz]
      calc
        _ ≤ ENNReal.ofReal (D * z) * (ENNReal.ofReal 1 + ENNReal.ofReal (Real.sqrt A)) := by
          rw [mul_add, ENNReal.ofReal_one]
          gcongr
        _ = _ := by
          rw [← ENNReal.ofReal_add zero_le_one (Real.sqrt_nonneg A), ← ENNReal.ofReal_mul hDz, hCeq]
          congr 1
          dsimp [D]
          ring
    intro l hl U u v good block
    have hsubI : Icc l z ⊆ Icc x₀ x := Icc_subset_Icc ((le_max_left ..).trans hl.1) hz.2
    have hl0 : 0 ≤ l := (hx₀.trans_le ((le_max_left ..).trans hl.1)).le
    have hmon : MonotoneOn (τ U u v) (uIcc l z) := by
      rw [uIcc_of_le hl.2]
      exact ((deleted_mono L U u v).comp_monotoneOn hBmono).mono hsubI
    have hsigI : IntervalIntegrable (σ U u v) volume l z :=
      hmon.intervalIntegrable_deriv.congr_uIoo (by
        rw [uIoo_of_le hl.2]
        exact (hσd U u v).mono (Ioo_subset_Ioo ((le_max_left ..).trans hl.1) hz.2))
    have hsigInt : ∫ y in l..z, σ U u v y ≤ τ U u v z - τ U u v l := by
      have h := hmon.intervalIntegral_deriv_mem_uIcc
      have hτorder : τ U u v l ≤ τ U u v z := hmon (left_mem_uIcc) (right_mem_uIcc) hl.2
      rw [uIcc_of_le (sub_nonneg.mpr hτorder)] at h
      have heq : (∫ y in l..z, σ U u v y) = ∫ y in l..z, deriv (τ U u v) y := by
        rw [intervalIntegral.integral_of_le hl.2, intervalIntegral.integral_of_le hl.2]
        simp only [← restrict_Ioo_eq_restrict_Ioc]
        exact setIntegral_congr_fun measurableSet_Ioo fun y hy =>
          (hσd U u v (Ioo_subset_Ioo ((le_max_left ..).trans hl.1) hz.2 hy)).symm
      exact heq.le.trans h.2
    have hbI : IntervalIntegrable (fun y => E U u v y * b U u v y) volume l z :=
      IntervalIntegrable.mono_set (hvInt U u v).2 (by rwa [uIcc_of_le hl.2, uIcc_of_le hx₀x])
    have hratio (y : ℝ) :
        good y = b U u v y * (m u v y / (m u v y + e U u y v)) := by
      dsimp only [good]
      rw [hmajor]
      change _ * (r * m u v y / (r * m u v y + r * e U u y v)) = _
      rw [← mul_add, mul_div_mul_left _ _ hr.ne']
    have hgoodI : IntervalIntegrable (fun y => E U u v y * good y) volume l z := by
      rw [intervalIntegrable_iff_integrableOn_Icc_of_le hl.2] at hbI ⊢
      have hR := (hmeas U u v).mono_measure (Measure.restrict_mono hsubI le_rfl)
      apply hbI.mono'
      · convert hbI.aestronglyMeasurable.mul hR.aestronglyMeasurable using 1
        ext y
        rw [hratio, Pi.mul_apply, mul_assoc]
      · filter_upwards [ae_restrict_mem measurableSet_Icc] with y hy
        obtain ⟨hb0, _, hbm, _⟩ := hb_bound U u v y (hsubI hy)
        obtain ⟨hg0, _, hr'⟩ := good_le_major hb0 (hm0 u v y) (he0 U u y v) hbm
        have hE0 := (zero_le_one.trans (hE U u v y (hsubI hy)).1)
        have hle := mul_le_mul_of_nonneg_left (mul_le_of_le_one_right hb0 hr') hE0
        rw [hratio, Real.norm_of_nonneg (mul_nonneg hE0 hg0)]
        exact hle
    refine ⟨hbI, hgoodI, ?_, ?_, ?_, ?_⟩
    · exact intervalIntegral.integral_nonneg hl.2
        (fun y hy => mul_nonneg (zero_le_one.trans (hE U u v y (hsubI hy)).1)
          (hb_bound U u v y (hsubI hy)).1)
    · calc
        block ≤ ∫ y in l..z, 2 * σ U u v y := by
          apply intervalIntegral.integral_mono_on hl.2 hbI (hsigI.const_mul _)
          intro y hy
          obtain ⟨hb0, hbs, _, _⟩ := hb_bound U u v y (hsubI hy)
          exact (mul_le_mul_of_nonneg_right (hE U u v y (hsubI hy)).2 hb0).trans
            (mul_le_mul_of_nonneg_left hbs (by norm_num))
        _ = 2 * ∫ y in l..z, σ U u v y := intervalIntegral.integral_const_mul ..
        _ ≤ _ := mul_le_mul_of_nonneg_left hsigInt (by norm_num)
    · linarith [ENNReal.toReal_nonneg (a := twoPointOff L (B l) U u v)]
    · have hdom (y : ℝ) (hy : y ∈ Icc l z) :
          E U u v y * good y ≤ D * markedKernel L (B z) (v - u) := by
        have hy' := hsubI hy
        have hyhalf : z / 2 ≤ y := (le_max_right ..).trans (hl.1.trans hy.1)
        have hq := marked_domination (hBmono hy' hz hy.2) (hsub y hy') (hsub z hz)
          (by
            rw [volumeMoment_two, volumeSecondMoment_toReal_eq (hsub z hz), hχinv z hz,
              volumeMoment_two, volumeSecondMoment_toReal_eq (hsub y hy'), hχinv y hy']
            exact mark_ratio hx (hx₀.trans_le hy'.1) hz0 hyhalf
              hZ
              (hH y hy').2.2.1 (hH z hz).2.2.2) (v - u)
        obtain ⟨hg0, hgm, _⟩ := good_le_major (hb_bound U u v y hy').1 (hm0 u v y)
          (he0 U u y v) (hb_bound U u v y hy').2.2.1
        rw [hratio]
        calc
          _ ≤ 2 * m u v y :=
            (mul_le_mul_of_nonneg_right (hE U u v y hy').2 hg0).trans
              (mul_le_mul_of_nonneg_left hgm (by norm_num))
          _ ≤ 2 * (Cs * (2 * H x) ^ 4 * (24 * markedKernel L (B z) (v - u))) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (hH y hy').1
                (hH y hy').2.1 4) hCs.le) hq (marked_nonneg ..) (by positivity)) (by norm_num)
          _ = _ := by dsimp [D]; ring
      refine (intervalIntegral.integral_mono_on hl.2 hgoodI (intervalIntegrable_const) hdom).trans ?_
      rw [intervalIntegral.integral_const, smul_eq_mul]
      change (z - l) * (D * markedKernel L (B z) (v - u)) ≤ _
      calc
        _ ≤ z * (D * markedKernel L (B z) (v - u)) :=
          mul_le_mul_of_nonneg_right (sub_le_self z hl0) (mul_nonneg hD (marked_nonneg ..))
        _ = k (v - u) := by dsimp [k]; ring

end Z6.Auxiliary349
