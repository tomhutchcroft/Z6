module

public import Mathlib
public import Z6.Defs.Sec5
public import Z6.Foundations.EntryParameters
import Z6.Evolution.MarkedAttachmentMeansAux
import Z6.Foundations.FourierMarkNorm
import Z6.Proofs.FourierVarianceThresholds
import Z6.Proofs.MarkedRowCrudeSquareBound
import Z6.Proofs.MarkedRowCrudeSquareBoundAux

/-!
# Fourier inversion and square bounds for centered forcing

ana:energy
-/

public section

open MeasureTheory UnitAddTorus
open scoped NNReal ENNReal Topology ComplexConjugate

namespace Z6.Auxiliary2964

abbrev Site := Fin 6 → ℤ
abbrev Freq := UnitAddTorus (Fin 6)

noncomputable def inverseReal (f : Freq → ℝ) (x : Site) : ℝ :=
  (mFourierCoeff (fun θ => (f θ : ℂ)) x).re

theorem inverseReal_def (f : Freq → ℝ) (x : Site) :
    inverseReal f x =
      (∫ θ : Freq, (f θ : ℂ) * conj (mFourier x θ)).re := by
  unfold inverseReal mFourierCoeff
  change (∫ θ : Freq, mFourier (-x) θ • (f θ : ℂ)
    ∂(Measure.pi fun _ => (AddCircle.haarAddCircle : Measure UnitAddCircle))).re = _
  rw [← TauCeti.UnitAddTorus.volume_eq_pi_haarAddCircle]
  simp only [mFourier_neg, smul_eq_mul, mul_comm]

private theorem inverseReal_integral {f : Freq → ℝ} (hf : Continuous f) (x : Site) :
    inverseReal f x = ∫ θ : Freq, f θ * (mFourier x θ).re := by
  rw [inverseReal_def]
  change RCLike.re (∫ θ : Freq, (f θ : ℂ) * conj (mFourier x θ)) = _
  rw [← integral_re]
  · congr 1
    ext θ
    change ((f θ : ℂ) * conj (mFourier x θ)).re = _
    simp [Complex.mul_re]
  · exact ((Complex.continuous_ofReal.comp hf).mul
      (Complex.continuous_conj.comp (mFourier x).continuous)).integrable_of_hasCompactSupport
        (.of_compactSpace _)

theorem inverseReal_even {f : Freq → ℝ} (hf : Continuous f) (x : Site) :
    inverseReal f (-x) = inverseReal f x := by
  simp only [inverseReal_integral hf, mFourier_neg, Complex.conj_re]

theorem inverseReal_norm {L : ℕ} {β : ℝ≥0} {f : Freq → ℝ}
    (hf : Continuous f) (hξ : 0 < corrLength L β) :
    Summable (fun x => inverseReal f x ^ 2) ∧
      scaledNorm L β 2 (inverseReal f) ≤ ENNReal.ofReal
        (Real.sqrt (∫ θ, f θ ^ 2 ∂nuMeasure L β)) := by
  let z (θ : Freq) : ℂ := f θ
  have hz : Continuous z := Complex.continuous_ofReal.comp hf
  let : (2 : ℝ≥0∞).HolderConjugate 2 := Auxiliary214.holder_two
  have hn := scaledNorm_mFourierCoeff_le L β hz.aestronglyMeasurable
    (p := 2) (q := 2) le_rfl
  have hm : MemLp z 2 (nuMeasure L β) := hz.memLp_of_hasCompactSupport (.of_compactSpace _)
  rw [hm.eLpNorm_eq_integral_rpow_norm (by norm_num) (by norm_num)] at hn
  simp only [ENNReal.toReal_ofNat, z, Complex.norm_real, Real.norm_eq_abs,
    Real.rpow_two, sq_abs] at hn
  rw [show (2 : ℝ)⁻¹ = 1 / 2 by norm_num, ← Real.sqrt_eq_rpow] at hn
  have hk : scaledNorm L β 2 (inverseReal f) ≤
      scaledNorm L β 2 (mFourierCoeff z) := by
    unfold scaledNorm
    gcongr
    exact eLpNorm_mono Measurable.of_discrete.aestronglyMeasurable
      (fun x => Complex.abs_re_le_norm (mFourierCoeff z x))
  have hbound := hk.trans hn
  refine ⟨?_, hbound⟩
  have hfinite : scaledNorm L β 2 (inverseReal f) < ⊤ :=
    hbound.trans_lt ENNReal.ofReal_lt_top
  unfold scaledNorm at hfinite
  have hfactor : ENNReal.ofReal (corrLength L β ^ (6 * (1 - (2 : ℝ≥0∞).toReal⁻¹))) ≠ 0 :=
    (ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos hξ _)).ne'
  have hLp : MemLp (inverseReal f) 2 Measure.count := by
    change eLpNorm (inverseReal f) 2 Measure.count < ⊤
    by_contra! h
    rw [top_le_iff.mp h, ENNReal.mul_top hfactor] at hfinite
    exact (lt_irrefl _ hfinite)
  have hi := (memLp_two_iff_integrable_sq hLp.aestronglyMeasurable).mp hLp
  exact (integrable_count_iff.mp hi).congr fun x => Real.norm_of_nonneg (sq_nonneg _)

private theorem finite_fourier_pair {L : ℕ} {β : ℝ≥0} {f : Freq → ℝ}
    (hf : Continuous f) (A : Finset Site) :
    (∫ θ : Freq, f θ *
        ((A.card : ℝ) / zetaReal L β * ‖fourierMark θ (A : Set Site)‖ ^ 2)
        ∂nuMeasure L β) =
      corrLength L β ^ 6 *
        ((A.card : ℝ)⁻¹ * ∑ x ∈ A, ∑ y ∈ A, inverseReal f (x - y)) /
        zetaReal L β := by
  classical
  by_cases hA : A.card = 0
  · simp [hA]
  have hcard : (A.card : ℝ) ≠ 0 := by exact_mod_cast hA
  have heq (θ : Freq) :
      (A.card : ℝ) / zetaReal L β * ‖fourierMark θ (A : Set Site)‖ ^ 2 =
        ((A.card : ℝ)⁻¹ / zetaReal L β) *
          ∑ x ∈ A, ∑ y ∈ A, (mFourier (x - y) θ).re := by
    rw [Auxiliary214.fourierMark_coe, norm_mul, norm_inv, Complex.norm_real, Real.norm_natCast,
      mul_pow, Auxiliary23.norm_sum_mFourier_sq, Finset.sum_comm]
    field_simp
  let B (x y : Site) (θ : Freq) := f θ * (mFourier (x - y) θ).re
  have hB (x y : Site) : Integrable (B x y) (nuMeasure L β) :=
    (hf.mul (Complex.continuous_re.comp (mFourier (x - y)).continuous)).integrable_of_hasCompactSupport (.of_compactSpace _)
  have hsplit (θ : Freq) :
      f θ * ((A.card : ℝ) / zetaReal L β * ‖fourierMark θ (A : Set Site)‖ ^ 2) =
        ((A.card : ℝ)⁻¹ / zetaReal L β) * ∑ x ∈ A, ∑ y ∈ A, B x y θ := by
    rw [heq, mul_left_comm, Finset.mul_sum]
    simp_rw [Finset.mul_sum, B]
  have hBi (x y : Site) : (∫ θ, B x y θ ∂nuMeasure L β) =
      corrLength L β ^ 6 * inverseReal f (x - y) := by
    rw [nuMeasure, integral_smul_measure, ENNReal.toReal_ofReal (by positivity), smul_eq_mul,
      inverseReal_integral hf]
  simp_rw [hsplit]
  rw [integral_const_mul, integral_finsetSum A (fun x _ =>
    integrable_finsetSum A (fun y _ => hB x y))]
  simp_rw [integral_finsetSum A (fun y _ => hB _ y), hBi, ← Finset.mul_sum]
  ring

private theorem measurable_joint_lift (s : Freq → Finset Site → ℝ)
    (hs : ∀ A, Measurable (fun θ => s θ A)) :
    Measurable (fun z : Freq × (Bond → Bool) => finLift (s z.1) (cluster z.2 0)) := by
  classical
  let : MeasurableSpace (Option (Finset Site)) := ⊤
  let q (cfg : Bond → Bool) : Option (Finset Site) :=
    if h : (cluster cfg 0).Finite then some h.toFinset else none
  have hq : Measurable q := by
    apply measurable_to_countable'
    intro A
    cases A with
    | none =>
      have he : q ⁻¹' {none} = {cfg | ((cluster cfg 0).encard : ℝ≥0∞) = ⊤} := by
        ext cfg
        by_cases h : (cluster cfg 0).Finite
        · simp [q, h]
        · simp [q, h]
          exact h
      rw [he]
      exact measurable_encard_cluster (measurableSet_singleton _)
    | some A =>
      have he : q ⁻¹' {some A} = {cfg | cluster cfg 0 = (A : Set Site)} := by
        ext cfg
        by_cases h : (cluster cfg 0).Finite
        · simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_ofPred_eq, q,
            dite_eq_left h, Option.some.injEq]
          rw [← Finset.coe_inj, h.coe_toFinset]
        · simp [q, h, show cluster cfg 0 ≠ (A : Set Site) from
            fun he => h (he ▸ A.finite_toSet)]
      rw [he]
      exact measurableSet_cluster_eq 0 A
  let S (z : Freq × Option (Finset Site)) : ℝ :=
    match z.2 with
    | none => 0
    | some A => s z.1 A
  have hS : Measurable S := by
    apply measurable_from_prod_countable_left
    intro A
    rcases A with _ | A
    · exact measurable_const
    · exact hs A
  convert hS.comp (measurable_fst.prodMk (hq.comp measurable_snd)) using 1
  ext z
  by_cases h : (cluster z.2 0).Finite <;> simp [finLift, h, q, S]

theorem centered_inversion {L : ℕ} (hL : 1 ≤ L) {β : ℝ≥0}
    (hβ : (β : ℝ≥0∞) < criticalIntensity L) (hG : 0 < flowG L β)
    {f : Freq → ℝ} (hf : Continuous f) :
    let c := fun θ : Freq => volumeBiasedReal L β (finLift fun A =>
      (A.card : ℝ) / zetaReal L β * (attachRate L β 1 A - 1) *
        ‖fourierMark θ (A : Set Site)‖ ^ 2)
    let centered := fun A : Finset Site => (attachRate L β 1 A - 1) *
      (corrLength L β ^ 6 * ((A.card : ℝ)⁻¹ *
        ∑ x ∈ A, ∑ y ∈ A, inverseReal f (x - y)) / zetaReal L β)
    Integrable (fun θ => f θ * c θ) (nuMeasure L β) ∧
      (∫ θ, f θ * c θ ∂nuMeasure L β) = volumeBiasedReal L β (finLift centered) := by
  intro c centered
  let μ := percolationMeasure L β
  let ν := nuMeasure L β
  let w (cfg : Bond → Bool) := ((cluster cfg 0).encard : ℝ≥0∞).toReal
  let s (θ : Freq) (A : Finset Site) := (A.card : ℝ) / zetaReal L β *
    (attachRate L β 1 A - 1) * ‖fourierMark θ (A : Set Site)‖ ^ 2
  let H (z : Freq × (Bond → Bool)) := f z.1 * (w z.2 * finLift (s z.1) (cluster z.2 0))
  let D := ((flowG L β)⁻¹ + 1) / zetaReal L β
  have hζ := Auxiliary214.zetaReal_pos' hβ
  have hw : Integrable (fun cfg => w cfg ^ 2) μ := by
    simpa only [w, ENNReal.toReal_pow] using
      integrable_toReal_of_lintegral_ne_top (measurable_encard_cluster.pow_const 2).aemeasurable
        (volumeMoment_lt_top hβ 2).ne
  have hD : 0 ≤ D := by dsimp [D]; positivity
  have hs (A : Finset Site) : Continuous (fun θ => s θ A) :=
    continuous_const.mul ((Auxiliary214.continuous_X A).norm.pow 2)
  have hH : Integrable H (ν.prod μ) := by
    apply ((hf.integrable_of_hasCompactSupport (.of_compactSpace _)).norm.mul_prod
      (hw.const_mul D)).mono
    · exact ((hf.measurable.comp measurable_fst).mul
        ((measurable_encard_cluster.ennreal_toReal.comp measurable_snd).mul
          (measurable_joint_lift s fun A => (hs A).measurable))).aestronglyMeasurable
    · filter_upwards with z
      have hw₀ : 0 ≤ w z.2 := ENNReal.toReal_nonneg
      rw [show ‖‖f z.1‖ * (D * w z.2 ^ 2)‖ = ‖f z.1‖ * (D * w z.2 ^ 2) from
        Real.norm_of_nonneg (by positivity)]
      rw [show ‖H z‖ = ‖f z.1‖ * (w z.2 * ‖finLift (s z.1) (cluster z.2 0)‖) from by
        simp only [H, norm_mul, Real.norm_of_nonneg hw₀]]
      refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
      by_cases h : (cluster z.2 0).Finite
      · obtain ⟨A, hA⟩ := h.exists_finset_coe
        have he : w z.2 = (A.card : ℝ) := by simp only [w, ← hA, Auxiliary214.encard_toReal_coe]
        rw [← hA, finLift_coe, he]
        have hrate := Auxiliary49.finLift_attachRate_one_bounds hL hβ hG (A : Set Site)
        rw [finLift_coe] at hrate
        have ha : |attachRate L β 1 A - 1| ≤ (flowG L β)⁻¹ + 1 :=
          abs_le.mpr ⟨by linarith [hrate.1, inv_pos.mpr hG],
            by linarith [hrate.2]⟩
        have hX := Auxiliary265.norm_fourierMark_le z.1 (A : Set Site)
        simp only [s, norm_mul, Real.norm_of_nonneg (div_nonneg (by positivity :
          0 ≤ (A.card : ℝ)) hζ.le),
          Real.norm_eq_abs (attachRate L β 1 A - 1), Real.norm_of_nonneg (sq_nonneg _)]
        calc
          _ ≤ (A.card : ℝ) * ((A.card : ℝ) / zetaReal L β *
              ((flowG L β)⁻¹ + 1) * 1 ^ 2) := by gcongr
          _ = _ := by dsimp [D]; ring
      · simp [finLift, h, mul_nonneg hD (sq_nonneg _)]
  have hF (θ : Freq) : f θ * c θ = (∫ cfg, H (θ, cfg) ∂μ) / chiReal L β := by
    change f θ * volumeBiasedReal L β (finLift (s θ)) = _
    rw [volumeBiasedReal, ← mul_div_assoc, ← integral_const_mul]
  simp_rw [hF]
  refine ⟨hH.integral_prod_left.div_const _, ?_⟩
  rw [integral_div, integral_integral_swap (f := fun θ cfg => H (θ, cfg)) hH, volumeBiasedReal]
  congr 1
  apply integral_congr_ae
  filter_upwards [ae_encard_cluster_ne_top hβ] with cfg hcfg
  have h : (cluster cfg 0).Finite := Set.encard_ne_top_iff.mp (ENat.toENNReal_ne_top.mp hcfg)
  obtain ⟨A, hA⟩ := h.exists_finset_coe
  have hfirst :
      (fun θ => H (θ, cfg)) = fun θ => (w cfg * (attachRate L β 1 A - 1)) *
        (f θ * ((A.card : ℝ) / zetaReal L β * ‖fourierMark θ (A : Set Site)‖ ^ 2)) := by
    ext θ
    simp only [H, ← hA, finLift_coe, s]
    ring
  rw [hfirst, integral_const_mul, finite_fourier_pair hf A]
  change _ = w cfg * finLift centered (cluster cfg 0)
  rw [← hA, finLift_coe]
  simp only [centered]
  ring

private theorem ofReal_abs_volumeBiasedReal_le {L : ℕ} {β : ℝ≥0}
    (hβ : (β : ℝ≥0∞) < criticalIntensity L) (F : Set Site → ℝ) :
    ENNReal.ofReal |volumeBiasedReal L β F| ≤
      volumeBiased L β (fun A => ENNReal.ofReal |F A|) := by
  have hχ := Auxiliary214.chiReal_pos' hβ
  unfold volumeBiasedReal volumeBiased
  rw [abs_div, abs_of_pos hχ, ENNReal.ofReal_div_of_pos hχ, Auxiliary214.ofReal_chiReal hβ]
  apply ENNReal.div_le_div_right
  simp only [← Real.norm_eq_abs, ofReal_norm]
  refine (eNorm_integral_le_lintegral_eNorm _).trans_eq ?_
  refine lintegral_congr_ae ((ae_encard_cluster_ne_top hβ).mono fun cfg hc => ?_)
  beta_reduce
  rw [eNorm_mul, ← ofReal_norm, Real.norm_of_nonneg ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hc]

theorem centered_cs {L : ℕ} {β : ℝ≥0}
    (hβ : (β : ℝ≥0∞) < criticalIntensity L) (u v : Finset Site → ℝ)
    {d B : ℝ} (hd : 0 ≤ d) (hB : 0 ≤ B)
    (hu : volumeBiased L β (finLift fun A => ENNReal.ofReal (u A ^ 2)) ≤ ENNReal.ofReal d)
    (hv : volumeBiased L β (finLift fun A => ENNReal.ofReal (v A ^ 2)) ≤ ENNReal.ofReal B ^ 2) :
    |volumeBiasedReal L β (finLift fun A => u A * v A)| ≤ Real.sqrt d * B := by
  let U := fun A => ENNReal.ofReal |finLift u A|
  let V := fun A => ENNReal.ofReal |finLift v A|
  have hp (A : Set Site) :
      ENNReal.ofReal |finLift (fun a => u a * v a) A| = U A * V A := by
    classical
    by_cases h : A.Finite <;> simp [finLift, h, U, V, abs_mul, ENNReal.ofReal_mul (abs_nonneg _)]
  have hsq (f : Finset Site → ℝ) (A : Set Site) :
      ENNReal.ofReal |finLift f A| ^ 2 = finLift (fun a => ENNReal.ofReal (f a ^ 2)) A := by
    classical
    by_cases h : A.Finite <;>
      simp [finLift, h, ← ENNReal.ofReal_pow (abs_nonneg _) 2, sq_abs]
  have h1 := ofReal_abs_volumeBiasedReal_le hβ (finLift fun A => u A * v A)
  simp_rw [hp] at h1
  have hcs := Auxiliary214.volumeBiased_cs hβ U V
  have hcs' : volumeBiased L β (fun A => U A * V A) ^ 2 ≤
      ENNReal.ofReal d * ENNReal.ofReal B ^ 2 := by
    refine hcs.trans ?_
    dsimp only [U, V]
    simp_rw [hsq]
    exact mul_le_mul' hu hv
  have h2 : ENNReal.ofReal |volumeBiasedReal L β (finLift fun A => u A * v A)| ^ 2 ≤
      ENNReal.ofReal (Real.sqrt d * B) ^ 2 := by
    calc
      _ ≤ volumeBiased L β (fun A => U A * V A) ^ 2 := by gcongr
      _ ≤ _ := hcs'
      _ = _ := by
        rw [ENNReal.ofReal_mul (Real.sqrt_nonneg _), mul_pow,
          ← ENNReal.ofReal_pow (Real.sqrt_nonneg _) 2, Real.sq_sqrt hd]
  rw [← ENNReal.rpow_two, ← ENNReal.rpow_two, ENNReal.rpow_le_rpow_iff (by norm_num),
    ENNReal.ofReal_le_ofReal_iff (mul_nonneg (Real.sqrt_nonneg _) hB)] at h2
  exact h2

theorem feedback_norm_bound {L : ℕ} {β : ℝ≥0} (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    {p C D H A : ℝ} (hp : 0 < p) (hC : 0 ≤ C) (hD : 0 ≤ D) (hH : 1 ≤ H) (hA : 0 ≤ A)
    (hint : Integrable (fun θ => phi L β θ ^ p) (nuMeasure L β))
    {J : ℝ≥0∞} (hJ : J ≤ ENNReal.ofReal (D * (1 + A)))
    (hfb : ENNReal.ofReal (∫ θ, phi L β θ ^ p ∂nuMeasure L β) ≤
      ENNReal.ofReal C * (1 + ENNReal.ofReal (H ^ 4) * J)) :
    eLpNorm (phi L β) (ENNReal.ofReal p) (nuMeasure L β) ^ (p / 2) ≤
      ENNReal.ofReal (Real.sqrt (C * (D + 1)) * H ^ 2 * Real.sqrt (1 + A)) := by
  have hp₀ : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.mpr hp).ne'
  have hφ (θ : Freq) := (Auxiliary265.nsq_fourierMark hβ θ).2
  have hm : MemLp (phi L β) (ENNReal.ofReal p) (nuMeasure L β) := by
    apply (integrable_norm_rpow_iff (Auxiliary214.continuous_phi hβ).aestronglyMeasurable hp₀
      ENNReal.ofReal_ne_top).mp
    simpa only [Real.norm_of_nonneg (hφ _), ENNReal.toReal_ofReal hp.le] using hint
  let X := ∫ θ, phi L β θ ^ p ∂nuMeasure L β
  have hX : 0 ≤ X := integral_nonneg fun θ => Real.rpow_nonneg (hφ θ) _
  rw [hm.eLpNorm_eq_integral_rpow_norm hp₀ ENNReal.ofReal_ne_top]
  simp only [ENNReal.toReal_ofReal hp.le, Real.norm_of_nonneg (hφ _)]
  change ENNReal.ofReal (X ^ p⁻¹) ^ (p / 2) ≤ _
  rw [ENNReal.ofReal_rpow_of_nonneg (Real.rpow_nonneg hX _) (by positivity),
    ← Real.rpow_mul hX, show p⁻¹ * (p / 2) = 1 / 2 from by field_simp [hp.ne'],
    ← Real.sqrt_eq_rpow]
  have hpoly : 1 + H ^ 4 * (D * (1 + A)) ≤ (D + 1) * (H ^ 4 * (1 + A)) := by
    have hh : 1 ≤ H ^ 4 := one_le_pow₀ hH
    have hh' : 1 ≤ H ^ 4 * (1 + A) := by nlinarith [mul_nonneg (pow_nonneg (by linarith) 4) hA]
    nlinarith only [hh']
  have hb : ENNReal.ofReal X ≤ ENNReal.ofReal (C * (D + 1) * (H ^ 4 * (1 + A))) := by
    refine hfb.trans (le_trans (b := ENNReal.ofReal C *
      (1 + ENNReal.ofReal (H ^ 4) * ENNReal.ofReal (D * (1 + A)))) (by gcongr) ?_)
    rw [← ENNReal.ofReal_mul (pow_nonneg (show 0 ≤ H by linarith) _), ← ENNReal.ofReal_one,
      ← ENNReal.ofReal_add zero_le_one (by positivity), ← ENNReal.ofReal_mul hC]
    apply ENNReal.ofReal_le_ofReal
    nlinarith only [mul_le_mul_of_nonneg_left hpoly hC]
  have hxle := (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hb
  apply ENNReal.ofReal_le_ofReal
  refine (Real.sqrt_le_sqrt hxle).trans_eq ?_
  rw [Real.sqrt_mul (by positivity), Real.sqrt_mul (pow_nonneg (show 0 ≤ H by linarith) _),
    show H ^ 4 = (H ^ 2) ^ 2 by ring, Real.sqrt_sq (sq_nonneg _)]
  ring

theorem first_crossing_past_sup {L : ℕ} {βe β : ℝ≥0} {A Q : ℝ} (hA : 0 ≤ A) (hQ : 0 ≤ Q)
    (I : ℝ≥0 → ℝ) (hIA : I β = A)
    (hcross : ∀ b : ℝ≥0, βe ≤ b → b < β → I b < A)
    (hbelow : ∀ b : ℝ≥0, βe ≤ b → b ≤ β → flowTime L b < entryS0 L →
      markedSquareIntegral L b ≤ Q)
    (habove : ∀ b : ℝ≥0, b ≤ β → entryS0 L ≤ flowTime L b →
      markedSquareIntegral L b ≤ Q + I b) :
    (1 + ⨆ b : {b : ℝ≥0 // βe ≤ b ∧ b ≤ β}, ENNReal.ofReal (markedSquareIntegral L b.1)) ≤
      ENNReal.ofReal ((1 + Q) * (1 + A)) := by
  have hpast (b : {b : ℝ≥0 // βe ≤ b ∧ b ≤ β}) : markedSquareIntegral L b.1 ≤ Q + A := by
    by_cases hs : entryS0 L ≤ flowTime L b.1
    · have hIb : I b.1 ≤ A := by
        rcases b.2.2.eq_or_lt with hbβ | hbβ
        · rw [hbβ, hIA]
        · exact (hcross b.1 b.2.1 hbβ).le
      exact (habove b.1 b.2.2 hs).trans (add_le_add_right hIb Q)
    · exact (hbelow b.1 b.2.1 b.2.2 (lt_of_not_ge hs)).trans (le_add_of_nonneg_right hA)
  calc
    _ ≤ 1 + ENNReal.ofReal (Q + A) :=
      add_le_add_right (iSup_le fun b => ENNReal.ofReal_le_ofReal (hpast b)) _
    _ = ENNReal.ofReal (1 + (Q + A)) := by
      rw [ENNReal.ofReal_add zero_le_one (add_nonneg hQ hA), ENNReal.ofReal_one]
    _ ≤ _ := ENNReal.ofReal_le_ofReal (by nlinarith only [mul_nonneg hQ hA])

theorem centered_forcing_from_test {L : ℕ} {β : ℝ≥0} (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    {f : Freq → ℝ} (hf : Continuous f) (hf₀ : ∀ k, 0 ≤ f k) (hξ : 0 < corrLength L β)
    {A D Cp Cv cg θ₀ : ℝ} (hA : 0 ≤ A) (hD : 0 < D) (hCp : 0 < Cp) (hCv : 0 < Cv) (hcg : 0 < cg)
    (hI : (∫ k, f k ^ 2 ∂nuMeasure L β) ≤ A)
    (hd : 0 < flowLambda L β) (hH : 1 ≤ Real.log (1 / flowLambda L β))
    (hβhalf : (1 / 2 : ℝ) ≤ β)
    (hG : cg * flowLambda L β ^ θ₀ ≤ flowG L β)
    (hVβ : (β : ℝ) ^ 2 * flowG L β ^ 2 ≤ flowV L β)
    (hmean : volumeBiasedReal L β (finLift (attachRate L β 1)) = 1)
    (hη : eta1 L β ≤ ENNReal.ofReal (flowLambda L β)) {J : ℝ≥0∞}
    (hJ : J ≤ ENNReal.ofReal (D * (1 + A)))
    (hfeedback : let H := Real.log (1 / flowLambda L β)
      let p : ℝ := 13 / 4
      Integrable (fun k => phi L β k ^ p) (nuMeasure L β) ∧
      ENNReal.ofReal (∫ k, phi L β k ^ p ∂nuMeasure L β) ≤
        ENNReal.ofReal Cp * (1 + ENNReal.ofReal (H ^ 4) * J))
    (hvertex : let p : ℝ := 13 / 4
      ∀ g : Site → ℝ, (∀ x, g (-x) = g x) → Summable (fun x => g x ^ 2) →
        volumeBiased L β (fun S => ENNReal.ofReal
          ((corrLength L β ^ 6 *
            (((S.encard : ℝ≥0∞).toReal)⁻¹ * ∑' x : S, ∑' y : S, g ((x : Site) - y))) /
            zetaReal L β) ^ 2) ≤
          (ENNReal.ofReal (Cv * flowV L β ^ (-p / 4)) *
            (eLpNorm (phi L β) (ENNReal.ofReal p) (nuMeasure L β)) ^ (p / 2) *
            scaledNorm L β 2 g) ^ 2) :
    let d := flowLambda L β
    let H := Real.log (1 / d)
    let C := Cv * (cg ^ 2 / 4) ^ (-(13 / 4 : ℝ) / 4) * Real.sqrt (Cp * (D + 1))
    |volumeBiasedReal L β (finLift fun S => (attachRate L β 1 S - 1) *
        (corrLength L β ^ 6 *
          ((S.card : ℝ)⁻¹ * ∑ x ∈ S, ∑ y ∈ S, inverseReal f (x - y)) / zetaReal L β))| ≤
      C * H ^ 2 * d ^ (1 / 2 - 13 * θ₀ / 8) * Real.sqrt A * Real.sqrt (1 + A) := by
  classical
  intro d H C
  let p : ℝ := 13 / 4
  have hd' : 0 < d := hd
  have hGb : 0 ≤ cg * d ^ θ₀ := (mul_pos hcg (Real.rpow_pos_of_pos hd' _)).le
  obtain ⟨hgs, hgn⟩ := inverseReal_norm hf hξ
  have hgn' := hgn.trans (ENNReal.ofReal_le_ofReal (Real.sqrt_le_sqrt hI))
  let Bφ := Real.sqrt (Cp * (D + 1)) * H ^ 2 * Real.sqrt (1 + A)
  have hφnorm : eLpNorm (phi L β) (ENNReal.ofReal p) (nuMeasure L β) ^ (p / 2) ≤
      ENNReal.ofReal Bφ :=
    feedback_norm_bound hβ (by norm_num [p]) hCp.le hD.le hH hA hfeedback.1 hJ hfeedback.2
  have hdsq : (d ^ θ₀) ^ 2 = d ^ (2 * θ₀) := by
    rw [← Real.rpow_mul_natCast hd'.le]
    push_cast
    rw [mul_comm θ₀ 2]
  have hV : cg ^ 2 / 4 * d ^ (2 * θ₀) ≤ flowV L β := by
    calc
      _ = (1 / 2 : ℝ) ^ 2 * (cg * d ^ θ₀) ^ 2 := by rw [mul_pow, hdsq]; ring
      _ ≤ (β : ℝ) ^ 2 * flowG L β ^ 2 := by gcongr
      _ ≤ _ := hVβ
  let Bv := Cv * (cg ^ 2 / 4) ^ (-p / 4) * d ^ (-13 * θ₀ / 8)
  have hVpow : Cv * flowV L β ^ (-p / 4) ≤ Bv := by
    have hv₀ : 0 < cg ^ 2 / 4 * d ^ (2 * θ₀) := by positivity
    calc
      _ ≤ Cv * (cg ^ 2 / 4 * d ^ (2 * θ₀)) ^ (-p / 4) :=
        mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos hv₀ hV (by norm_num [p])) hCv.le
      _ = Bv := by
        dsimp [Bv]
        have hm : (2 * θ₀) * (-p / 4) = -13 * θ₀ / 8 := by dsimp only [p]; ring
        rw [Real.mul_rpow (by positivity) (Real.rpow_nonneg hd'.le _), ← Real.rpow_mul hd'.le, hm]
        ring
  let u (S : Finset Site) := attachRate L β 1 S - 1
  let v (S : Finset Site) := corrLength L β ^ 6 *
    ((S.card : ℝ)⁻¹ * ∑ x ∈ S, ∑ y ∈ S, inverseReal f (x - y)) / zetaReal L β
  -- Fourier inversion makes the tested pair sum nonnegative for this multiplier.
  have hv₀ (S : Finset Site) : 0 ≤ v S := by
    change 0 ≤ corrLength L β ^ 6 *
      ((S.card : ℝ)⁻¹ * ∑ x ∈ S, ∑ y ∈ S, inverseReal f (x - y)) / zetaReal L β
    rw [← finite_fourier_pair hf S]
    have hζ := Auxiliary214.zetaReal_pos' hβ
    exact integral_nonneg fun k => mul_nonneg (hf₀ k) (by positivity)
  have hu : volumeBiased L β (finLift fun S => ENNReal.ofReal (u S ^ 2)) ≤ ENNReal.ofReal d := by
    simpa only [u, eta1, hmean] using hη
  let B := Bv * Bφ * Real.sqrt A
  have hv : volumeBiased L β (finLift fun S => ENNReal.ofReal (v S ^ 2)) ≤ ENNReal.ofReal B ^ 2 := by
    have htest := hvertex (inverseReal f) (inverseReal_even hf) hgs
    refine (Auxiliary214.volumeBiased_mono _ _ ?_).trans (htest.trans ?_)
    · intro S
      by_cases hS : S.Finite
      · obtain ⟨S, rfl⟩ := hS.exists_finset_coe
        rw [finLift_coe, Auxiliary214.encard_toReal_coe, ENNReal.ofReal_pow (hv₀ S)]
        simp only [v]
        rw [Finset.tsum_subtype' S (fun x => ∑' y : (S : Set Site), inverseReal f (x - y))]
        have hsum (x : Site) : (∑' y : (S : Set Site), inverseReal f (x - y)) =
            ∑ y ∈ S, inverseReal f (x - y) :=
          Finset.tsum_subtype' S (fun y => inverseReal f (x - y))
        simp_rw [hsum]
        exact le_rfl
      · simp [finLift, hS]
    · dsimp only [B]
      rw [ENNReal.ofReal_mul (show 0 ≤ Bv * Bφ by positivity),
        ENNReal.ofReal_mul (show 0 ≤ Bv by positivity)]
      gcongr
  change |volumeBiasedReal L β (finLift fun S => u S * v S)| ≤ _
  calc
    _ ≤ Real.sqrt d * B := centered_cs hβ u v hd'.le (by positivity) hu hv
    _ = C * H ^ 2 * (Real.sqrt d * d ^ (-13 * θ₀ / 8)) * Real.sqrt A * Real.sqrt (1 + A) := by
      dsimp [B, Bv, Bφ, C, p]
      ring
    _ = _ := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_add hd']
      have heq : 1 / 2 + -13 * θ₀ / 8 = 1 / 2 - 13 * θ₀ / 8 := by ring
      rw [heq]

end Z6.Auxiliary2964

end
