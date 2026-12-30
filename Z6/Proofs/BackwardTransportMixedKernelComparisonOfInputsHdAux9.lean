module

public import Mathlib
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.Defs.Frontier
public import Z6.Defs.Sec6
public import Z6.Foundations.EntryParameters
public import Z6.Foundations.SquareDiagram
public import Z6.Defs.Sec3
public import Z6.Foundations.RootedLaw
import Z6.Assembly.FutureVolumeTransport
import Z6.Evolution.FutureVolumeExteriorFormulaAux
import Z6.Bridge.Moments
import Z6.Evolution.AttachmentNormalization
import Z6.Evolution.Generator
import Z6.Evolution.FutureVolumePairMomentUpperAux
import Z6.Evolution.MarkedAttachmentMeansAux
import Z6.Foundations.ClusterConditioning
import Z6.Proofs.CommonBoundaryWeightForm
import Z6.Proofs.JoiningPairVolumeMoment
import Z6.Proofs.LargeContactLowFrequencyCap
import Z6.Proofs.MarkedRowCrudeSquareBound
import Z6.Assembly.FutureVolumeSprinkling
import Z6.Assembly.StoppedScaleWindow
import Z6.Proofs.BackwardTransportMixedKernelComparisonOfInputsHdAux
import Z6.Evolution.AlternatingClusterKernel
import Z6.Assembly.AlternatingClusterKernel
import Z6.Proofs.MixedContactMassIncrementAux
import Z6.Proofs.FourierVarianceThresholds
import Z6.Assembly.BackwardAveragingFourierAdjoint
import Z6.Assembly.MixedContactTranslationKernelBound
import Z6.Proofs.BackwardTransportMixedKernelComparisonOfInputsHdAux3
import Z6.Proofs.BackwardTransportMixedKernelComparisonOfInputsHdAux6
import Z6.Proofs.BackwardTransportMixedKernelComparisonOfInputsHdAux8
import Z6.Evolution.FutureSeedPairMassErrorAux

/-!
# The rerooting factor as the zeroth seed moment

The rerooting factor `Pc 1 A` of the Fourier adjointness of backward averaging is the real part of
the zeroth seed spatial moment, an exact identity of definitions given the finiteness of that
moment.
-/

public section

open MeasureTheory UnitAddTorus Filter
open scoped NNReal ENNReal Topology ComplexConjugate

namespace Z6.Auxiliary2341

/-- The rerooting factor at the constant mark one is the zeroth seed spatial moment. -/
theorem pc_one_eq_seedSpatialMoment {L : ℕ} (hL : 1 ≤ L) {βs β : ℝ≥0} (hst : βs ≤ β)
    (hβ : (β : ℝ≥0∞) < criticalIntensity L) (A : Finset (Fin 6 → ℤ)) (hA : A.Nonempty)
    (hfin : seedSpatialMoment L βs β 0 A < ⊤) :
    (chiReal L βs / (chiReal L β * A.card)) •
      ∫ q, ((⋃ a ∈ A, cluster (seedConfig A q.1 q.2) a).encard : ℝ≥0∞).toReal • (1 : ℂ)
        ∂(percolationMeasure L β).prod (percolationMeasure L (β - βs)) =
      (((seedSpatialMoment L βs β 0 A).toReal : ℝ) : ℂ) := by
  have hP := ((future_volume_transport 0 (by norm_num)).choose_spec.2 L hL βs β hst hβ).1 A hA
  simp only [Pi.one_apply, mul_one] at hP
  set μ := (percolationMeasure L β).prod (percolationMeasure L (β - βs))
  set X : ((Bond → Bool) × (Bond → Bool)) → ℝ≥0∞ :=
    fun q => ((⋃ a ∈ A, cluster (seedConfig A q.1 q.2) a).encard : ℝ≥0∞)
  have hβs : (βs : ℝ≥0∞) < criticalIntensity L := lt_of_le_of_lt (by exact_mod_cast hst) hβ
  have hχs := susceptibility_lt_top hβs
  have hχ := susceptibility_lt_top hβ
  have hχs1 := one_le_susceptibility L βs
  have hχ1 := one_le_susceptibility L β
  have hcard : (0 : ℝ≥0∞) < A.card := by exact_mod_cast hA.card_pos
  have hpre_ne : susceptibility L βs / (susceptibility L β * (A.card : ℝ≥0∞)) ≠ 0 := by
    refine ENNReal.div_ne_zero.mpr ⟨(lt_of_lt_of_le one_pos hχs1).ne', ?_⟩
    exact ENNReal.mul_ne_top hχ.ne (ENNReal.natCast_ne_top _)
  have hlin : ∫⁻ q, X q ∂μ < ⊤ := by
    have h2 : susceptibility L βs / (susceptibility L β * (A.card : ℝ≥0∞)) * ∫⁻ q, X q ∂μ < ⊤ := by
      rw [hP]; exact hfin
    by_contra hc
    rw [not_lt, top_le_iff] at hc
    rw [hc, ENNReal.mul_top hpre_ne] at h2
    exact lt_irrefl _ h2
  have hXm : AEMeasurable X μ :=
    (Bridge.measurable_coe_encard.comp (Measurable.of_mem fun v =>
      measurableSet_setOfPred.1 (Auxiliary57.measurableSet_mem_later A v))).aemeasurable
  have hint : ∫ q, (X q).toReal ∂μ = (∫⁻ q, X q ∂μ).toReal :=
    integral_toReal hXm (ae_lt_top' hXm hlin.ne)
  have hcomplex : (∫ q, (X q).toReal • (1 : ℂ) ∂μ) = (((∫ q, (X q).toReal ∂μ) : ℝ) : ℂ) := by
    simp only [Complex.real_smul, mul_one]
    exact integral_complex_ofReal
  change (chiReal L βs / (chiReal L β * A.card)) • ∫ q, (X q).toReal • (1 : ℂ) ∂μ = _
  rw [hcomplex, hint, ← hP, ENNReal.toReal_mul, ENNReal.toReal_div, ENNReal.toReal_mul]
  simp only [chiReal, Real.toNNReal_coe, ENNReal.toReal_natCast, Complex.real_smul,
    Complex.ofReal_mul]

end Z6.Auxiliary2341

/-!
# Window estimates for the rerooting factor

On the half-logarithmic window the rerooting factor `F = D_(s,t)` (the zeroth seed moment) is
finite, and its `L¹` and `L²` distances to one under the earlier volume-biased law are at most `2
√d h` and `N 2 √d h / √G_s`.
-/

namespace Z6.Auxiliary2341

open MeasureTheory UnitAddTorus Filter Set

private abbrev Site := Fin 6 → ℤ

private noncomputable abbrev expect (L : ℕ) (s : ℝ≥0) (f : Finset Site → ℝ) : ℝ≥0∞ :=
  volumeBiased L s (finLift fun A => ENNReal.ofReal (f A))

private theorem expect_abs_eq_norm {L : ℕ} {s : ℝ≥0} (hs : (s : ℝ≥0∞) < criticalIntensity L)
    (f : Finset Site → ℝ) :
    expect L s (fun A => |f A|) = eLpNorm (fun p => finLift f p.1) 1 (rootedLaw L s) := by
  unfold expect
  rw [eLpNorm_one_eq_lintegral_eNorm
    (Auxiliary257.aemeasurable_rootedLaw L s (fun p => finLift f p.1)).aestronglyMeasurable,
    ← Auxiliary257.lintegral_fst_rootedLaw hs]
  apply lintegral_congr_ae
  filter_upwards [Auxiliary257.ae_rootedLaw_finite L s] with p hp
  rw [← hp.coe_toFinset]
  simp only [finLift_coe, ← ofReal_norm, Real.norm_eq_abs]

private theorem expect_square_le {L : ℕ} {s : ℝ≥0} (hs : (s : ℝ≥0∞) < criticalIntensity L)
    (f : Finset Site → ℝ) {B : ℝ} (hB : 0 ≤ B)
    (h : eLpNorm (fun p => finLift f p.1) 2 (rootedLaw L s) ≤ ENNReal.ofReal B) :
    expect L s (fun A => f A ^ 2) ≤ ENNReal.ofReal (B ^ 2) := by
  let u : Set Site × Site → ℝ := fun p => finLift f p.1
  have hu := (Auxiliary257.aemeasurable_rootedLaw L s u).aestronglyMeasurable
  have hnorm := eLpNorm_nnreal_pow_eq_lintegral (p := (2 : ℝ≥0)) (by norm_num) hu
  have hnorm' : eLpNorm u 2 (rootedLaw L s) ^ (2 : ℕ) =
      ∫⁻ p, ‖u p‖ₑ ^ (2 : ℕ) ∂rootedLaw L s := by
    simpa only [ENNReal.coe_ofNat, NNReal.coe_ofNat, ENNReal.rpow_two] using hnorm
  rw [expect, ← Auxiliary257.lintegral_fst_rootedLaw hs, ENNReal.ofReal_pow hB]
  refine (le_of_eq (lintegral_congr_ae ?_)).trans (hnorm'.symm.trans_le (pow_le_pow_left' h 2))
  filter_upwards [Auxiliary257.ae_rootedLaw_finite L s] with p hp
  dsimp only [u]
  rw [← hp.coe_toFinset]
  simp only [finLift_coe, ← ofReal_norm, Real.norm_eq_abs,
    ← ENNReal.ofReal_pow (abs_nonneg _), sq_abs]

private theorem attach_mean {L : ℕ} (hL : 1 ≤ L) {s : ℝ≥0}
    (hs : (s : ℝ≥0∞) < criticalIntensity L) :
    volumeBiasedReal L s (finLift (attachRate L s 1)) = 1 := by
  have h := attachment_normalization_of_inputs.{0}
    (fun Λ fi de J hJ f β hβ => @merger_generator_deriv Λ fi de J hJ f β hβ)
    cluster_conditioning_indep hL hs
  exact h.2.2.2.1

private theorem clock_mono {L : ℕ} {s t : ℝ≥0} (hst : s ≤ t)
    (ht : (t : ℝ≥0∞) < criticalIntensity L) : flowTime L s ≤ flowTime L t :=
  Auxiliary269.flowTime_mono_real s.coe_nonneg (NNReal.coe_le_coe.mpr hst) (by simpa using ht)

private theorem clock_lt {L : ℕ} (hL : 1 ≤ L) {s t : ℝ≥0} (hst : s < t)
    (ht : (t : ℝ≥0∞) < criticalIntensity L) (hpos : 0 < flowTime L t) :
    flowTime L s < flowTime L t := by
  refine lt_of_le_of_ne (clock_mono hst.le ht) fun he => ?_
  have hs := (ENNReal.coe_le_coe.mpr hst.le).trans_lt ht
  exact hst.ne (Auxiliary64.eq_of_flowTime_eq hL (fun _ hb => attach_mean hL hb) hs hpos he.symm).symm

private theorem eta_le {L : ℕ} {δ M c₀ T : ℝ} {K K' : ℕ → ℝ}
    (H : EntryHistory L δ M c₀ K K' T) {s : ℝ≥0}
    (hs : (s : ℝ≥0∞) < criticalIntensity L)
    (hhalf : entryS0 L / 2 ≤ flowTime L s) (hT : flowTime L s ≤ T) :
    eta1 L s ≤ ENNReal.ofReal (flowLambda L s) := by
  have h := (H.1.2.2.2 s s.coe_nonneg (by simpa using hs) hhalf hT).2.2.2.1
  simp only [Real.toNNReal_coe] at h
  exact le_trans le_self_add (le_trans le_self_add h)

private theorem small_coupling {L : ℕ} (hL : 1 ≤ L) {δ M c₀ T ε : ℝ} {K K' : ℕ → ℝ}
    (H : EntryHistory L δ M c₀ K K' T) (hε : 0 < ε)
    (hLε : ⌈c₀⁻¹ / ε⌉₊ ≤ L) {t : ℝ≥0} (ht : (t : ℝ≥0∞) < criticalIntensity L)
    (hentry : entryS0 L ≤ flowTime L t) (hT : flowTime L t ≤ T) :
    0 < flowLambda L t ∧ flowLambda L t ≤ ε := by
  obtain ⟨hhalf, hlambda⟩ := Auxiliary269.lambda_le_of_stopped hL H ht hentry hT
  refine ⟨flowLambda_pos hL (by linarith) (by simpa using ht), hlambda.trans ?_⟩
  have hr : (L : ℝ) ≤ (rangeCount L : ℝ) := by
    exact_mod_cast (by have := two_mul_le_rangeCount L; omega : L ≤ rangeCount L)
  have hrc : (0 : ℝ) < rangeCount L := by exact_mod_cast rangeCount_pos hL
  have hceil : c₀⁻¹ / ε ≤ (L : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast hLε)
  rw [entryJ, ← div_eq_mul_inv, div_le_iff₀ hrc]
  exact (div_le_iff₀ hε).mp (hceil.trans hr) |>.trans_eq (mul_comm _ _)

private theorem log_coupling_bound {d : ℝ} (hd : 0 < d) :
    d * Real.log (1 / d) ≤ 2 * Real.sqrt d := by
  have hd' := Real.sqrt_pos.mpr hd
  have hlog : Real.log (1 / d) = 2 * Real.log (1 / Real.sqrt d) := by
    have e := Real.log_pow (1 / Real.sqrt d) 2
    simpa [div_pow, Real.sq_sqrt hd.le] using e
  have h := Real.log_le_sub_one_of_pos (one_div_pos.mpr hd')
  rw [hlog]
  calc
    _ ≤ d * (2 * (1 / Real.sqrt d)) := by gcongr; linarith
    _ = 2 * Real.sqrt d := by
      field_simp
      nlinarith only [Real.sq_sqrt hd.le]

private theorem integral_clock {L : ℕ} {s t : ℝ≥0} (hst : s ≤ t)
    (hs : 0 < (s : ℝ)) (ht : (t : ℝ≥0∞) < criticalIntensity L) :
    IntervalIntegrable (fun x => flowG L x * chiReal L x) volume (s : ℝ) t ∧
      (∫ x in (s : ℝ)..(t : ℝ), flowG L x * chiReal L x) = flowTime L t - flowTime L s := by
  have hst' : (s : ℝ) ≤ (t : ℝ) := NNReal.coe_le_coe.mpr hst
  have ht' : ENNReal.ofReal (t : ℝ) < criticalIntensity L := by simpa using ht
  have hdomain (x : ℝ) (hx : x ∈ Icc (s : ℝ) (t : ℝ)) :
      0 < x ∧ ENNReal.ofReal x < criticalIntensity L :=
    ⟨hs.trans_le hx.1, (ENNReal.ofReal_le_ofReal hx.2).trans_lt ht'⟩
  have hderiv (x : ℝ) (hx : x ∈ Icc (s : ℝ) (t : ℝ)) :
      HasDerivAt (flowTime L) (flowG L x * chiReal L x) x := by
    obtain ⟨hx₀, hxcrit⟩ := hdomain x hx
    have hd := ((Auxiliary269.analyticOnNhd_chiReal L x ⟨hx₀, hxcrit⟩).differentiableAt.hasDerivAt).log
      (chiReal_pos hxcrit).ne'
    change HasDerivAt (flowTime L) _ x at hd
    have heq : deriv (flowTime L) x = flowG L x * chiReal L x := by
      rw [← derivWithin_of_mem_nhds (Ici_mem_nhds hx₀), derivWithin_flowTime hx₀.le hxcrit]
    rw [← heq, hd.deriv]
    exact hd
  have hcont : ContinuousOn (fun x => flowG L x * chiReal L x) (Icc (s : ℝ) (t : ℝ)) := by
    have hc : ContinuousOn (chiReal L) (Icc (s : ℝ) (t : ℝ)) :=
      fun x hx => (Auxiliary269.analyticOnNhd_chiReal L x (hdomain x hx)).continuousAt.continuousWithinAt
    have hd : ContinuousOn (deriv (chiReal L)) (Icc (s : ℝ) (t : ℝ)) :=
      fun x hx => ((Auxiliary269.analyticOnNhd_chiReal L).deriv x
        (hdomain x hx)).continuousAt.continuousWithinAt
    refine (hd.div hc fun x hx => (chiReal_pos (hdomain x hx).2).ne').congr ?_
    intro x hx
    have hχ := chiReal_pos (hdomain x hx).2
    change flowG L x * chiReal L x = deriv (chiReal L) x / chiReal L x
    rw [flowG_eq_deriv L (hdomain x hx).1]
    field_simp
  have hint : IntervalIntegrable _ volume (s : ℝ) t := hcont.intervalIntegrable_of_Icc hst'
  rw [← uIcc_of_le hst'] at hderiv
  exact ⟨hint, intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint⟩

private theorem integral_variance {L : ℕ} {s t : ℝ≥0} (hst : s ≤ t)
    (hs : 0 < (s : ℝ)) (ht : (t : ℝ≥0∞) < criticalIntensity L)
    {d : ℝ} (hd : 0 < d)
    (hη : ∀ b : ℝ≥0, s ≤ b → b ≤ t → eta1 L b ≤ ENNReal.ofReal (2 * d))
    (hJ : IntervalIntegrable (fun x => flowG L x * chiReal L x *
      Real.sqrt (eta1 L x.toNNReal).toReal) volume (s : ℝ) t) :
    (∫ x in (s : ℝ)..(t : ℝ), flowG L x * chiReal L x *
      Real.sqrt (eta1 L x.toNNReal).toReal) ≤
      2 * Real.sqrt d * (flowTime L t - flowTime L s) := by
  obtain ⟨hint, heq⟩ := integral_clock hst hs ht
  rw [← heq, ← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_mono_on (NNReal.coe_le_coe.mpr hst) hJ (hint.const_mul _)
  intro x hx
  obtain ⟨hl, hu⟩ := hx
  have hx₀ : 0 ≤ x := s.coe_nonneg.trans hl
  have hxcrit : ENNReal.ofReal x < criticalIntensity L :=
    (ENNReal.ofReal_le_ofReal hu).trans_lt (by simpa using ht)
  have hηx := hη x.toNNReal (by rwa [← NNReal.coe_le_coe, Real.coe_toNNReal _ hx₀])
    (by rwa [← NNReal.coe_le_coe, Real.coe_toNNReal _ hx₀])
  have hηr := ENNReal.toReal_mono ENNReal.ofReal_ne_top hηx
  rw [ENNReal.toReal_ofReal (by positivity)] at hηr
  have hsqrt : Real.sqrt (2 * d) ≤ 2 * Real.sqrt d := by
    rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
    exact mul_le_mul_of_nonneg_right (by rw [Real.sqrt_le_left (by norm_num)]; norm_num)
      (Real.sqrt_nonneg _)
  rw [mul_comm (2 * Real.sqrt d)]
  exact mul_le_mul_of_nonneg_left ((Real.sqrt_le_sqrt hηr).trans hsqrt)
    (mul_nonneg (flowG_nonneg hxcrit) (chiReal_pos hxcrit).le)

set_option linter.unusedVariables false in
/-- Window facts for the rerooting factor `F = D_(s,t)`: finiteness, the `L¹` and `L²` bounds on
`F - 1` under the earlier law, the scale window `G ≥ c d^0.287` and the comparison `G ≤ 2 G_s`. -/
theorem window_facts (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (hc₀ : 0 < c₀) (hc₀₁ : c₀ ≤ 1) :
    ∃ N > (0 : ℝ), ∃ c > (0 : ℝ), ∃ L₀ : ℕ, ∀ L ≥ L₀, ∀ T : ℝ,
    EntryHistory L δ M c₀ K K' T →
    ∀ βs β : ℝ≥0, βs < β → (β : ℝ≥0∞) < criticalIntensity L →
    entryS0 L ≤ flowTime L β → flowTime L β ≤ T →
    let h := flowTime L β - flowTime L βs
    let d := flowLambda L β
    h ≤ Real.log (1 / d) / 2 →
    let G := flowG L β
    let F A := (seedSpatialMoment L βs β 0 A).toReal
    0 < d ∧ d ≤ 1 / 40 ∧ 0 < h ∧ c * d ^ (0.287 : ℝ) ≤ G ∧ 0 < flowG L βs ∧
      G ≤ 2 * flowG L βs ∧
      (∀ A : Finset (Fin 6 → ℤ), A.Nonempty → seedSpatialMoment L βs β 0 A < ⊤) ∧
      volumeBiased L βs (finLift fun A => ENNReal.ofReal |F A - 1|) ≤
        ENNReal.ofReal (2 * Real.sqrt d * h) ∧
      volumeBiased L βs (finLift fun A => ENNReal.ofReal ((F A - 1) ^ 2)) ≤
        ENNReal.ofReal ((N * (2 * Real.sqrt d * h) / Real.sqrt (flowG L βs)) ^ 2) := by
  classical
  obtain ⟨N, hN, htransport⟩ := future_volume_transport (1 / 2) (by norm_num)
  obtain ⟨Nsp, _, hsprinkle⟩ := future_volume_sprinkling (1 / 2) (by norm_num)
  obtain ⟨c, hc, _, _, Cw, hCw, _, _, Lw, hwindow⟩ :=
    stopped_scale_window (1 / 2) 1 (by norm_num) (by norm_num) δ M c₀ K K' hc₀ hc₀₁
  let ε := min (1 / 40 : ℝ) ((1 / (4 * Cw)) ^ 2)
  have hε : 0 < ε := lt_min (by norm_num) (by positivity)
  refine ⟨N, hN, c, hc, max Lw (max 1 ⌈c₀⁻¹ / ε⌉₊), ?_⟩
  intro L hL T H s t hst ht hentry hT h d hlength G F
  have hLw : Lw ≤ L := (le_max_left _ _).trans hL
  have hL' : max 1 ⌈c₀⁻¹ / ε⌉₊ ≤ L := (le_max_right _ _).trans hL
  have hL₁ : 1 ≤ L := (le_max_left _ _).trans hL'
  have hLε : ⌈c₀⁻¹ / ε⌉₊ ≤ L := (le_max_right _ _).trans hL'
  obtain ⟨hd, hdε⟩ := small_coupling hL₁ H hε hLε ht hentry hT
  have hd₄₀ : d ≤ 1 / 40 := hdε.trans (min_le_left _ _)
  have hh : 0 < h := sub_pos.mpr (clock_lt hL₁ hst ht (by linarith [Auxiliary269.one_le_entryS0 hL₁]))
  have hhalf : 0 < entryS0 L / 2 := by linarith [Auxiliary269.one_le_entryS0 hL₁]
  obtain ⟨_, hwindowAt, hhistoryAt⟩ := hwindow L hLw T H
  obtain ⟨_, _, _, hcompare, u, hut, hu, hutime⟩ := hwindowAt t ht hentry hT
  have hsub (v : ℝ≥0) (hvt : v ≤ t) : (v : ℝ≥0∞) < criticalIntensity L :=
    (ENNReal.coe_le_coe.mpr hvt).trans_lt ht
  have hlength' : h ≤ (1 / 2) * Real.log (1 / d) := by
    calc
      _ ≤ _ := hlength
      _ = _ := by ring
  have hus : u ≤ s := by
    by_contra! hsu
    have htime := clock_lt hL₁ hsu (hsub u hut) (hhalf.trans_le hu)
    dsimp only [h] at hlength'
    linarith only [hutime, htime, hlength']
  have hshalf := hu.trans (clock_mono hus (hsub s hst.le))
  have hshist := hhistoryAt s (hsub s hst.le) hshalf ((clock_mono hst.le ht).trans hT)
  have hspos : 0 < (s : ℝ) := by linarith only [hshist.1]
  have hcompare' (v : ℝ≥0) (hsv : s ≤ v) (hvt : v ≤ t) :
      flowLambda L v ≤ 2 * d ∧
      |flowG L v / G - 1| ≤ Cw * d * Real.log (1 / d) := by
    have hv : flowTime L t - flowTime L v ≤ (1 / 2) * Real.log (1 / d) :=
      (sub_le_sub_left (clock_mono hsv (hsub v hvt)) _).trans hlength'
    obtain ⟨hlambdaV, hGv, _, _⟩ := hcompare v hvt hv
    exact ⟨hlambdaV, hGv⟩
  have hη (v : ℝ≥0) (hsv : s ≤ v) (hvt : v ≤ t) :
      eta1 L v ≤ ENNReal.ofReal (2 * d) :=
    (eta_le H (hsub v hvt) (hshalf.trans (clock_mono hsv (hsub v hvt)))
      ((clock_mono hvt ht).trans hT)).trans (ENNReal.ofReal_le_ofReal (hcompare' v hsv hvt).1)
  have hκ (v : ℝ≥0) (hsv : s ≤ v) (hvt : v ≤ t) : |gRate L v| ≤ 1 / 2 := by
    have hcrit : ENNReal.ofReal (v : ℝ) < criticalIntensity L := by simpa using hsub v hvt
    have hdv := flowLambda_pos hL₁ (hspos.trans_le (NNReal.coe_le_coe.mpr hsv)) hcrit
    have hδ := H.1.2.1
    have hg := (H.1.2.2.2 v v.coe_nonneg hcrit
      (hshalf.trans (clock_mono hsv (hsub v hvt))) ((clock_mono hvt ht).trans hT)).1
    have hg' : |gRate L v / flowLambda L v| ≤ 4 := by
      rcases abs_le.mp hg with ⟨hl, hu'⟩
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    rw [abs_div, abs_of_pos hdv] at hg'
    have hgv := (div_le_iff₀ hdv).mp hg'
    have hlv := (hcompare' v hsv hvt).1
    linarith only [hgv, hlv, hd₄₀]
  have hGlo : c * d ^ (0.287 : ℝ) ≤ G :=
    (hhistoryAt t ht (by linarith only [hhalf, hentry]) hT).2.2.2.1
  have hG : 0 < G := (mul_pos hc (Real.rpow_pos_of_pos hd _)).trans_le hGlo
  have hdroot : Real.sqrt d ≤ 1 / (4 * Cw) := by
    have htmp := Real.sqrt_le_sqrt (hdε.trans (min_le_right _ _))
    rwa [Real.sqrt_sq (by positivity)] at htmp
  have hGb : G ≤ 2 * flowG L s := by
    have hw := (abs_le.mp (hcompare' s le_rfl hst.le).2).1
    have herr : Cw * d * Real.log (1 / d) ≤ 1 / 2 := calc
      _ = Cw * (d * Real.log (1 / d)) := by ring
      _ ≤ Cw * (2 * Real.sqrt d) := mul_le_mul_of_nonneg_left (log_coupling_bound hd) hCw.le
      _ ≤ Cw * (2 * (1 / (4 * Cw))) := by gcongr
      _ = _ := by field_simp [hCw.ne']; ring
    have hratio : 1 / 2 ≤ flowG L s / G := by linarith only [hw, herr]
    linarith only [(le_div_iff₀ hG).mp hratio]
  have hGs : 0 < flowG L s := by linarith only [hG, hGb]
  obtain ⟨_, _, hJ, hnorm₁, hnorm₂⟩ :=
    (htransport L hL₁ s t hst.le ht).2.2.2.2.2 hκ
  have hfin := (hsprinkle L hL₁ s t hst.le ht hκ).2.1
  have hJbound := integral_variance hst.le hspos ht hd hη hJ
  refine ⟨hd, hd₄₀, hh, hGlo, hGs, hGb, fun A hA => (hfin A hA).1, ?_, ?_⟩
  · change expect L s (fun A => |F A - 1|) ≤ _
    rw [expect_abs_eq_norm (hsub s hst.le)]
    exact hnorm₁.trans (ENNReal.ofReal_le_ofReal hJbound)
  · change expect L s (fun A => (F A - 1) ^ 2) ≤ _
    apply expect_square_le (hsub s hst.le) _ (by positivity)
    exact hnorm₂.trans (ENNReal.ofReal_le_ofReal
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hJbound hN.le) (Real.sqrt_nonneg _)))

end Z6.Auxiliary2341

/-!
# The rerooted column identity

For a fixed right shape `C`, the row `E ↦ K(E, C)` of the mixed kernel at frequency zero is
translation invariant and bounded, so it lies in the cluster Hilbert space. The Fourier
adjointness of backward averaging, with the constant mark one, reroots the mean of its backward
average onto the earlier law, with the rerooting factor `D_(s,t)`, the zeroth seed moment.
-/

namespace Z6.Auxiliary2341

open scoped NNReal ENNReal Topology ComplexConjugate Pointwise

theorem attachWeight_map (L : ℕ) (D : Finset (Fin 6 → ℤ)) (y z : Fin 6 → ℤ) :
    attachWeight L (D.map (Equiv.addRight z).toEmbedding) (y + z) = attachWeight L D y := by
  simp [attachWeight, Finset.sum_map, add_sub_add_right_eq_sub]

theorem kernel_map (L : ℕ) (β : ℝ≥0) (D E : Finset (Fin 6 → ℤ)) (z : Fin 6 → ℤ) :
    markedContactKernel L β (fun _ _ _ _ => 1) (D.map (Equiv.addRight z).toEmbedding)
      (E.map (Equiv.addRight z).toEmbedding) = markedContactKernel L β (fun _ _ _ _ => 1) D E := by
  rw [Auxiliary257.markedContactKernel_one, Auxiliary257.markedContactKernel_one, ← Finset.map_union]
  congr 2
  rw [← (Equiv.addRight z).tsum_eq]
  refine tsum_congr fun u => ?_
  rw [← (Equiv.addRight z).tsum_eq]
  refine tsum_congr fun v => ?_
  simp only [Equiv.coe_addRight]
  rw [attachWeight_map, attachWeight_map, Auxiliary77.off_shift]

theorem map_map_addRight (C : Finset (Fin 6 → ℤ)) (z x : Fin 6 → ℤ) :
    (C.map (Equiv.addRight z).toEmbedding).map (Equiv.addRight x).toEmbedding =
      C.map (Equiv.addRight (z + x)).toEmbedding := by
  rw [Finset.map_map]
  congr 1
  ext a
  simp [add_assoc]

/-- The frequency-zero translation sum is invariant under translating the left shape. -/
theorem zero_sum_map_left (L : ℕ) (β : ℝ≥0) (D C : Finset (Fin 6 → ℤ)) (x : Fin 6 → ℤ) :
    (∑' z : Fin 6 → ℤ, mFourier z (0 : UnitAddTorus (Fin 6)) *
        markedContactKernel L β (fun _ _ _ _ => 1) (D.map (Equiv.addRight x).toEmbedding)
          (C.map (Equiv.addRight z).toEmbedding)) =
      ∑' z : Fin 6 → ℤ, mFourier z (0 : UnitAddTorus (Fin 6)) *
        markedContactKernel L β (fun _ _ _ _ => 1) D (C.map (Equiv.addRight z).toEmbedding) := by
  rw [← (Equiv.addRight x).tsum_eq]
  refine tsum_congr fun z => ?_
  simp only [Equiv.coe_addRight, mFourier_apply_zero, one_mul]
  rw [← map_map_addRight, kernel_map]

set_option linter.unusedVariables false in
/-- The rerooted column identity at frequency zero. -/
theorem reroot_column {L : ℕ} (hL : 1 ≤ L) {βs β : ℝ≥0} (hst : βs < β)
    (hβ : (β : ℝ≥0∞) < criticalIntensity L) :
    open Classical in
    let Site := Fin 6 → ℤ
    let Shape := {A : Finset Site // A.Nonempty}
    let shift (A : Shape) (z : Site) : Shape := ⟨A.1.map ((Equiv.addRight z).toEmbedding), A.2.map⟩
    let term (b : ℝ≥0) (k : UnitAddTorus (Fin 6)) (A B : Shape) (z : Site) :=
      mFourier z k * markedContactKernel L b (fun _ _ _ _ => 1) A.1 (shift B z).1
    let mixed (b : ℝ≥0) k (A B : Shape) := (∑' z, term b k A B z) /
      ((chiReal L b * A.1.card * B.1.card : ℝ) : ℂ)
    ∀ anchor : Shape → Site, (∀ A z, anchor (shift A z) = anchor A + z) →
    let w (b : ℝ≥0) (A : Shape) := (volumeBiased L b (finLift fun C =>
      if h : C.Nonempty then if shift ⟨C, h⟩ (-anchor ⟨C, h⟩) = A then 1 else 0 else 0)).toReal
    let law (s t : ℝ≥0) := (percolationMeasure L s).prod (percolationMeasure L (t - s))
    let present (q : (Bond → Bool) × (Bond → Bool)) (e : Bond) := q.1 e || q.2 e
    let occurs (A : Shape) (ω : Bond → Bool) := ∃ u ∈ A.1, cluster ω u = (A.1 : Set Site)
    let coeff (s t : ℝ≥0) (A D : Shape) :=
      D.1.card / (A.1.card : ℝ) *
      ((law s t) {q | occurs A (present q) ∧ occurs D q.1 ∧ D.1 ⊆ A.1}).toReal /
      ((percolationMeasure L t) {ω | occurs A ω}).toReal
    let back (s t : ℝ≥0) (f : Shape → ℂ) (A : Shape) := ∑' D, (coeff s t A D : ℂ) * f D
    let diff k A C := back βs β (fun E => mixed β k E C) A - mixed β k A C
    (∀ A : Finset Site, A.Nonempty → seedSpatialMoment L βs β 0 A < ⊤) →
    ∀ C : Shape,
      Summable (fun D => w βs D * (mixed β 0 D C).re) ∧
      Summable (fun A => w β A * (mixed β 0 A C).re) ∧
      Summable (fun D => w βs D * (mixed β 0 D C).re * (seedSpatialMoment L βs β 0 D.1).toReal) ∧
      HasSum (fun A => w β A * (diff 0 A C).re)
        ((∑' D, w βs D * (mixed β 0 D C).re * (seedSpatialMoment L βs β 0 D.1).toReal) -
          ∑' A, w β A * (mixed β 0 A C).re) := by
  intro Site Shape shift term mixed anchor hanchor w law present occurs coeff back diff hfin C
  classical
  have hβs : (βs : ℝ≥0∞) < criticalIntensity L := lt_trans (by exact_mod_cast hst) hβ
  have hK := (mixed_contact_translation_kernel_bound hL hst hβ (0 : UnitAddTorus (Fin 6))).1
  set r := (attachMoment L β C.1 1).toReal / (chiReal L β * C.1.card) with hr
  have hmle : ∀ D : Shape, ‖mixed β 0 D C‖ ≤ (mixed β 0 D C).re ∧ (mixed β 0 D C).re ≤ r :=
    fun D => ⟨(hK D C).2.1, (hK D C).2.2.trans (min_le_right _ _)⟩
  have hm0 : ∀ D : Shape, 0 ≤ (mixed β 0 D C).re := fun D => (norm_nonneg _).trans (hmle D).1
  have hr0 : 0 ≤ r := (hm0 C).trans (hmle C).2
  have hwsum : ∀ b : ℝ≥0, (b : ℝ≥0∞) < criticalIntensity L → Summable (w b) ∧ ∀ A, 0 ≤ w b A :=
    fun b hb => ⟨((alternating_cluster_kernel hL hb 0).2.1 anchor hanchor).1,
      fun A => ENNReal.toReal_nonneg⟩
  have hsumm : ∀ b : ℝ≥0, (b : ℝ≥0∞) < criticalIntensity L →
      Summable (fun D => w b D * (mixed β 0 D C).re) := by
    intro b hb
    obtain ⟨hs, hn⟩ := hwsum b hb
    refine Summable.of_nonneg_of_le (fun D => mul_nonneg (hn D) (hm0 D))
      (fun D => mul_le_mul_of_nonneg_left (hmle D).2 (hn D)) (hs.mul_right r)
  -- the row as a cluster function
  let row : Finset Site → ℂ := fun K => if h : K.Nonempty then mixed β 0 ⟨K, h⟩ C else 0
  let fC : Set Site → ℂ := finLift row
  have hfC : ∀ D : Shape, fC (D.1 : Set Site) = mixed β 0 D C := fun D => by
    show finLift row (D.1 : Set Site) = _
    rw [finLift_coe]
    simp only [row]
    rw [dite_eq_left D.2]
  have hshift : ∀ (D : Shape) (x : Site), mixed β 0 (shift D x) C = mixed β 0 D C := by
    intro D x
    simp only [mixed, term, shift, Finset.card_map]
    rw [zero_sum_map_left]
  have hrow : ∀ (K : Finset Site) (z : Site), row (K.image (· + z)) = row K := by
    intro K z
    have hKm : K.image (· + z) = K.map (Equiv.addRight z).toEmbedding := by
      rw [Finset.map_eq_image]; rfl
    by_cases hK0 : K.Nonempty
    · have hK1 : (K.image (· + z)).Nonempty := hK0.image _
      simp only [row, dite_eq_left hK0, dite_eq_left hK1]
      rw [← hshift ⟨K, hK0⟩ z]
      congr 1
      exact Subtype.ext hKm
    · have hK1 : ¬ (K.image (· + z)).Nonempty := by rwa [Finset.image_nonempty]
      simp only [row]
      rw [dite_eq_right hK0, dite_eq_right hK1]
  have hcov : IsCovariant 0 fC := by
    intro A _ x
    rw [mFourier_apply_zero, one_mul]
    have : x +ᵥ A = (· + x) '' A := by
      ext y
      simp only [Set.mem_vadd_set, vadd_eq_add, Set.mem_image]
      constructor
      · rintro ⟨a, ha, rfl⟩; exact ⟨a, ha, add_comm a x⟩
      · rintro ⟨a, ha, rfl⟩; exact ⟨a, ha, add_comm x a⟩
    rw [this]
    exact Auxiliary149.finLift_translate row hrow x A
  have hbound : ∀ K, ‖fC K‖ ≤ r := by
    intro K
    simp only [fC, finLift]
    split_ifs with hK
    · simp only [row]
      split_ifs with h
      · exact (hmle _).1.trans (hmle _).2
      · simpa using hr0
    · simpa using hr0
  have hmemf : fC ∈ clusterHilbert L βs 0 := by
    refine ⟨hcov, ?_⟩
    calc volumeBiased L βs (fun K => (‖fC K‖₊ : ℝ≥0∞) ^ 2)
        ≤ volumeBiased L βs (fun _ => ENNReal.ofReal r ^ 2 * 1) := by
          apply Auxiliary416.volumeBiased_mono_pt
          intro K
          rw [mul_one]
          gcongr
          rw [← ENNReal.ofReal_coe_nnreal, coe_nnNorm]
          exact ENNReal.ofReal_le_ofReal (hbound K)
      _ = ENNReal.ofReal r ^ 2 * 1 := by
          rw [volumeBiased_const_mul hβs, Auxiliary265.volumeBiased_one hβs]
      _ < ⊤ := by simp
  have hmemg : (fun _ : Set Site => (1 : ℂ)) ∈ clusterHilbert L β 0 := by
    refine ⟨fun A _ x => by simp [mFourier_apply_zero], ?_⟩
    have h1 : (fun K : Set Site => (‖(1 : ℂ)‖₊ : ℝ≥0∞) ^ 2) = fun _ => 1 := by
      funext K; simp
    rw [h1, Auxiliary265.volumeBiased_one hβ]
    exact ENNReal.one_lt_top
  have hadj := (backward_averaging_fourier_adjoint hL hst.le hβ anchor hanchor).2 0 fC
    (fun _ => 1) hmemf hmemg
  obtain ⟨-, hsl, hsr, heq⟩ := hadj
  have hPc : ∀ A : Shape, (chiReal L βs / (chiReal L β * A.1.card)) •
      ∫ q, ((⋃ a ∈ A.1, cluster (seedConfig A.1 q.1 q.2) a).encard : ℝ≥0∞).toReal • (1 : ℂ)
        ∂(percolationMeasure L β).prod (percolationMeasure L (β - βs)) =
      (((seedSpatialMoment L βs β 0 A.1).toReal : ℝ) : ℂ) :=
    fun A => pc_one_eq_seedSpatialMoment hL hst.le hβ A.1 A.2 (hfin A.1 A.2)
  have hl := Complex.hasSum_re hsl.hasSum
  rw [heq, Complex.re_tsum hsr] at hl
  have hr := Complex.hasSum_re hsr.hasSum
  have hrA : ∀ A : Shape, w βs A * (mixed β 0 A C).re * (seedSpatialMoment L βs β 0 A.1).toReal =
      ((w βs A : ℂ) * conj (fC (A.1 : Set Site)) *
        ((chiReal L βs / (chiReal L β * A.1.card)) •
          ∫ q, ((⋃ a ∈ A.1, cluster (seedConfig A.1 q.1 q.2) a).encard : ℝ≥0∞).toReal • (1 : ℂ)
            ∂(percolationMeasure L β).prod (percolationMeasure L (β - βs)))).re := by
    intro A
    rw [hPc A, hfC]
    simp [Complex.mul_re, Complex.conj_re, Complex.conj_im]
  have hr' : Summable (fun A : Shape =>
      w βs A * (mixed β 0 A C).re * (seedSpatialMoment L βs β 0 A.1).toReal) := by
    simp only [hrA]; exact hr.summable
  have hl' : HasSum (fun A : Shape => w β A * (back βs β (fun E => mixed β 0 E C) A).re)
      (∑' A : Shape, w βs A * (mixed β 0 A C).re * (seedSpatialMoment L βs β 0 A.1).toReal) := by
    simp only [hrA]
    convert hl using 2 with A
    show _ = ((w β A : ℂ) * conj (back βs β (fun D => fC (D.1 : Set Site)) A) * 1).re
    rw [show (fun D : Shape => fC (D.1 : Set Site)) = fun E => mixed β 0 E C from funext hfC]
    simp only [mul_one, Complex.mul_re, Complex.conj_re, Complex.conj_im, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero]
  refine ⟨hsumm βs hβs, hsumm β hβ, hr', ?_⟩
  have h2 := hl'.sub (hsumm β hβ).hasSum
  convert h2 using 1
  funext A
  simp only [diff, Complex.sub_re, mul_sub]

end Z6.Auxiliary2341

/-!
# The rerooted mean bound for the mixed kernel

The abstract rerooted mean bound, instantiated with the mixed kernel at frequency zero, a
plus/minus decomposition, and the `L¹`, `L²` bounds on `D_(s,t) - 1`.
-/

namespace Z6.Auxiliary2341

private theorem enorm_eq_ofReal_re {z : ℂ} (h : ‖z‖ ≤ z.re) : ‖z‖ₑ = ENNReal.ofReal z.re := by
  rw [← ofReal_norm, le_antisymm h (Complex.re_le_norm z)]

set_option linter.unusedVariables false in
/-- The rerooted mean bound for the mixed kernel. -/
theorem mean_bound_mixed {L : ℕ} (hL : 1 ≤ L) {βs β : ℝ≥0} (hst : βs < β)
    (hβ : (β : ℝ≥0∞) < criticalIntensity L) :
    open Classical in
    let Site := Fin 6 → ℤ
    let Shape := {A : Finset Site // A.Nonempty}
    let shift (A : Shape) (z : Site) : Shape := ⟨A.1.map ((Equiv.addRight z).toEmbedding), A.2.map⟩
    let term (b : ℝ≥0) (k : UnitAddTorus (Fin 6)) (A B : Shape) (z : Site) :=
      mFourier z k * markedContactKernel L b (fun _ _ _ _ => 1) A.1 (shift B z).1
    let mixed (b : ℝ≥0) k (A B : Shape) := (∑' z, term b k A B z) /
      ((chiReal L b * A.1.card * B.1.card : ℝ) : ℂ)
    ∀ anchor : Shape → Site, (∀ A z, anchor (shift A z) = anchor A + z) →
    let w (b : ℝ≥0) (A : Shape) := (volumeBiased L b (finLift fun C =>
      if h : C.Nonempty then if shift ⟨C, h⟩ (-anchor ⟨C, h⟩) = A then 1 else 0 else 0)).toReal
    let law (s t : ℝ≥0) := (percolationMeasure L s).prod (percolationMeasure L (t - s))
    let present (q : (Bond → Bool) × (Bond → Bool)) (e : Bond) := q.1 e || q.2 e
    let occurs (A : Shape) (ω : Bond → Bool) := ∃ u ∈ A.1, cluster ω u = (A.1 : Set Site)
    let coeff (s t : ℝ≥0) (A D : Shape) :=
      D.1.card / (A.1.card : ℝ) *
      ((law s t) {q | occurs A (present q) ∧ occurs D q.1 ∧ D.1 ⊆ A.1}).toReal /
      ((percolationMeasure L t) {ω | occurs A ω}).toReal
    let back (s t : ℝ≥0) (f : Shape → ℂ) (A : Shape) := ∑' D, (coeff s t A D : ℂ) * f D
    let diff k A C := back βs β (fun E => mixed β k E C) A - mixed β k A C
    let S (s t : ℝ≥0) := ∑' A, ∑' B, ENNReal.ofReal (w s A * w t B * (mixed t 0 A B).re)
    let F (A : Finset Site) := (seedSpatialMoment L βs β 0 A).toReal
    ∀ (pl mi : Shape → Shape → ℂ) (P Q a b : ℝ), 0 < P → 0 < Q → 0 ≤ a → 0 < b →
    (∀ A B, mixed β 0 A B = pl A B + mi A B ∧ ‖pl A B‖ ≤ (pl A B).re ∧ ‖mi A B‖ ≤ (mi A B).re) →
    (∀ A, 0 < w βs A → (∑' B, ENNReal.ofReal (w β B) * ‖pl A B‖ₑ ^ 2) ≤ ENNReal.ofReal (P ^ 2)) →
    (∑' A, ∑' B, ENNReal.ofReal (w βs A * w β B) * ‖mi A B‖ₑ ^ 2) ≤ ENNReal.ofReal Q →
    S βs β < ⊤ → S β β < ⊤ →
    (∀ A : Finset Site, A.Nonempty → seedSpatialMoment L βs β 0 A < ⊤) →
    volumeBiased L βs (finLift fun A => ENNReal.ofReal |F A - 1|) ≤ ENNReal.ofReal a →
    volumeBiased L βs (finLift fun A => ENNReal.ofReal ((F A - 1) ^ 2)) ≤ ENNReal.ofReal (b ^ 2) →
    (∑' A, ∑' C, ENNReal.ofReal (w β A * w β C * (diff 0 A C).re)) ≤
      ENNReal.ofReal (P * a + Real.sqrt Q * b + max ((S βs β).toReal - (S β β).toReal) 0) := by
  intro Site Shape shift term mixed anchor hanchor w law present occurs coeff back diff S F
    pl mi P Q a b hP hQ ha hb hdec hplus hminus hSs hSt hfin hF1 hF2
  have hβs : (βs : ℝ≥0∞) < criticalIntensity L := lt_trans (by exact_mod_cast hst) hβ
  have hcol := reroot_column hL hst hβ anchor hanchor hfin
  have hpt := pointwise_diff_bound hL hst hβ anchor hanchor (0 : UnitAddTorus (Fin 6))
  have hw0 : ∀ b A, 0 ≤ w b A := fun b A => ENNReal.toReal_nonneg
  obtain ⟨hws, hw1, -⟩ := (alternating_cluster_kernel hL hβ 0).2.1 anchor hanchor
  have hwt1 : ∑' C, ENNReal.ofReal (w β C) ≤ 1 := by
    rw [← ENNReal.ofReal_tsum_of_nonneg (hw0 β) hws]
    exact ENNReal.ofReal_le_of_le_toReal (by rw [ENNReal.toReal_one]; exact hw1.le)
  have hinv : ∀ (G : Finset Site → ℝ),
      (∀ z A, G (A.map (Equiv.addRight z).toEmbedding) = G A) →
      ∀ (z : Site) (K : Set Site),
        finLift (fun A => ENNReal.ofReal (G A)) ((· + z) '' K) =
          finLift (fun A => ENNReal.ofReal (G A)) K :=
    fun G hG z K => Auxiliary60.lift_shift _ (fun z A => by rw [hG]) z K
  have hFinv : ∀ z A, F (A.map (Equiv.addRight z).toEmbedding) = F A :=
    fun z A => congrArg ENNReal.toReal (Auxiliary60.moment_shift L βs β z A)
  have hF1' : ∑' D : Shape, ENNReal.ofReal (w βs D) * ENNReal.ofReal |F D.1 - 1| ≤ ENNReal.ofReal a := by
    refine le_trans ?_ hF1
    have := shape_sum_le hβs anchor (finLift fun A => ENNReal.ofReal |F A - 1|)
      (hinv (fun A => |F A - 1|) (fun z A => by rw [hFinv]))
    simpa only [finLift_coe] using this
  have hF2' : ∑' D : Shape, ENNReal.ofReal (w βs D) * ENNReal.ofReal ((F D.1 - 1) ^ 2) ≤
      ENNReal.ofReal (b ^ 2) := by
    refine le_trans ?_ hF2
    have := shape_sum_le hβs anchor (finLift fun A => ENNReal.ofReal ((F A - 1) ^ 2))
      (hinv (fun A => (F A - 1) ^ 2) (fun z A => by rw [hFinv]))
    simpa only [finLift_coe] using this
  have hpl : ∀ A B, 0 ≤ (pl A B).re := fun A B => (norm_nonneg _).trans (hdec A B).2.1
  have hmi : ∀ A B, 0 ≤ (mi A B).re := fun A B => (norm_nonneg _).trans (hdec A B).2.2
  have hm : ∀ A B, (mixed β 0 A B).re = (pl A B).re + (mi A B).re := fun A B => by
    rw [(hdec A B).1, Complex.add_re]
  have hdif : ∀ A C, 0 ≤ w β A * w β C * (diff 0 A C).re := by
    intro A C
    rcases (hw0 β A).eq_or_lt with hA | hA
    · rw [← hA]; simp
    rcases (hw0 β C).eq_or_lt with hC | hC
    · rw [← hC]; simp
    exact mul_nonneg (mul_nonneg hA.le hC.le) ((norm_nonneg _).trans (hpt A C hA hC).1)
  have hplus' : ∀ D, 0 < w βs D →
      ∑' C, ENNReal.ofReal (w β C) * ENNReal.ofReal ((pl D C).re) ^ 2 ≤ ENNReal.ofReal (P ^ 2) := by
    intro D hD
    simpa only [enorm_eq_ofReal_re (hdec _ _).2.1] using hplus D hD
  have hminus' : ∑' D, ∑' C, ENNReal.ofReal (w βs D * w β C) * ENNReal.ofReal ((mi D C).re) ^ 2 ≤
      ENNReal.ofReal Q := by
    simpa only [enorm_eq_ofReal_re (hdec _ _).2.2] using hminus
  exact mean_bound_abstract (w βs) (w β) (fun D C => (mixed β 0 D C).re) (fun D C => (pl D C).re)
    (fun D C => (mi D C).re) (fun A C => (diff 0 A C).re) (fun D => F D.1) P Q a b hP hQ ha hb
    (hw0 βs) (hw0 β) hwt1 hpl hmi hm hdif (fun C _ => (hcol C).1) (fun C _ => (hcol C).2.1)
    (fun C _ => (hcol C).2.2) hSs.ne hSt.ne hplus' hminus' hF1' hF2'

end Z6.Auxiliary2341
