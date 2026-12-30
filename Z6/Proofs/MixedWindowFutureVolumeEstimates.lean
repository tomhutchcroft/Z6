module

public import Mathlib
public import Z6.Defs.Frontier
public import Z6.Defs.Sec3
public import Z6.Defs.Sec6
public import Z6.Defs.Entry
public import Z6.Foundations.EntryParameters
public import Z6.Foundations.RootedLaw
public import Z6.Foundations.SquareDiagram
import Z6.Evolution.AttachmentNormalization
import Z6.Evolution.Generator
import Z6.Evolution.FutureVolumePairMomentUpperAux
import Z6.Evolution.MarkedAttachmentMeansAux
import Z6.Foundations.ClusterConditioning
import Z6.Proofs.CommonBoundaryWeightForm
import Z6.Proofs.JoiningPairVolumeMoment
import Z6.Proofs.LargeContactLowFrequencyCap
import Z6.Proofs.MarkedRowCrudeSquareBound

/-!
# Mixed-window future-volume estimates

Combine the future-volume transport norms with the earlier attachment variance. On the exceptional
set the rate is bounded by a multiple of its centered value, so the same variance controls both
exceptional moments.
-/

public section

open MeasureTheory UnitAddTorus Filter Set
open scoped NNReal ENNReal Topology ComplexConjugate

namespace Z6

private abbrev Site := Fin 6 → ℤ

private noncomputable abbrev expect (L : ℕ) (s : ℝ≥0) (f : Finset Site → ℝ) : ℝ≥0∞ :=
  volumeBiased L s (finLift fun A => ENNReal.ofReal (f A))

private theorem expect_mono {L : ℕ} {s : ℝ≥0} {f g : Finset Site → ℝ}
    (h : ∀ A, f A ≤ g A) : expect L s f ≤ expect L s g := by
  apply Auxiliary416.volumeBiased_mono_pt
  intro A
  by_cases hA : A.Finite
  · rw [← hA.coe_toFinset]
    simpa only [finLift_coe] using ENNReal.ofReal_le_ofReal (h hA.toFinset)
  · simp [finLift, hA]

private theorem expect_add {L : ℕ} {s : ℝ≥0} (hs : (s : ℝ≥0∞) < criticalIntensity L)
    {f g : Finset Site → ℝ} (hf : ∀ A, 0 ≤ f A) (hg : ∀ A, 0 ≤ g A) :
    expect L s (fun A => f A + g A) = expect L s f + expect L s g := by
  unfold expect
  rw [← Auxiliary416.volumeBiased_add hs]
  congr 1
  funext A
  by_cases hA : A.Finite
  · rw [← hA.coe_toFinset]
    simp only [finLift_coe, ENNReal.ofReal_add (hf _) (hg _)]
  · simp [finLift, hA]

private theorem expect_scale {L : ℕ} {s : ℝ≥0} (hs : (s : ℝ≥0∞) < criticalIntensity L)
    {c : ℝ} (hc : 0 ≤ c) (f : Finset Site → ℝ) :
    expect L s (fun A => c * f A) = ENNReal.ofReal c * expect L s f := by
  unfold expect
  rw [← volumeBiased_const_mul hs]
  congr 1
  funext A
  by_cases hA : A.Finite
  · rw [← hA.coe_toFinset]
    simp only [finLift_coe, ENNReal.ofReal_mul hc]
  · simp [finLift, hA]

private theorem expect_abs_mul_le {L : ℕ} {s : ℝ≥0} (hs : (s : ℝ≥0∞) < criticalIntensity L)
    (f g : Finset Site → ℝ) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hf : expect L s (fun A => f A ^ 2) ≤ ENNReal.ofReal (a ^ 2))
    (hg : expect L s (fun A => g A ^ 2) ≤ ENNReal.ofReal (b ^ 2)) :
    expect L s (fun A => |f A| * |g A|) ≤ ENNReal.ofReal (a * b) := by
  let lift (u : Finset Site → ℝ) := finLift (fun A => ENNReal.ofReal |u A|)
  have hmul : finLift (fun A => ENNReal.ofReal (|f A| * |g A|)) =
      fun K => lift f K * lift g K := by
    funext K
    by_cases hK : K.Finite
    · rw [← hK.coe_toFinset]
      simp only [lift, finLift_coe, ENNReal.ofReal_mul (abs_nonneg _)]
    · simp [lift, finLift, hK]
  have hsq (u : Finset Site → ℝ) :
      (fun K => lift u K ^ (2 : ℕ)) = finLift (fun A => ENNReal.ofReal (u A ^ 2)) := by
    funext K
    by_cases hK : K.Finite
    · rw [← hK.coe_toFinset]
      simp only [lift, finLift_coe, ← ENNReal.ofReal_pow (abs_nonneg _), sq_abs]
    · simp [lift, finLift, hK]
  have h := Auxiliary214.volumeBiased_cs hs (lift f) (lift g)
  rw [← hmul, hsq, hsq] at h
  apply (ENNReal.rpow_le_rpow_iff (show (0 : ℝ) < 2 by norm_num)).mp
  simp only [ENNReal.rpow_two]
  calc
    _ ≤ expect L s (fun A => f A ^ 2) * expect L s (fun A => g A ^ 2) := h
    _ ≤ ENNReal.ofReal (a ^ 2) * ENNReal.ofReal (b ^ 2) := mul_le_mul' hf hg
    _ = _ := by rw [ENNReal.ofReal_pow ha, ENNReal.ofReal_pow hb, ← mul_pow, ← ENNReal.ofReal_mul ha]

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

private theorem tail_rate_bound {θ D : ℝ} (hθ : 0 < θ) (hθ₁ : θ ≤ 1)
    (hD : 1 + θ / 4 < D) : D ≤ 5 / θ * |D - 1| := by
  have hx : 0 ≤ D - 1 := by linarith
  rw [abs_of_nonneg hx, div_mul_eq_mul_div, le_div_iff₀ hθ]
  have hm := mul_le_mul_of_nonneg_right hθ₁ hx
  nlinarith only [hm, hD]

private theorem moments {L : ℕ} {s : ℝ≥0} (hs : (s : ℝ≥0∞) < criticalIntensity L)
    (D F : Finset Site → ℝ) {θ a b j : ℝ}
    (hθ : 0 < θ) (hθ₁ : θ < 1) (ha : 0 ≤ a) (hb : 0 ≤ b) (hj : 0 ≤ j)
    (hD : ∀ A, 0 ≤ D A)
    (hvar : expect L s (fun A => (D A - 1) ^ 2) ≤ ENNReal.ofReal (a ^ 2))
    (habs : expect L s (fun A => |F A - 1|) ≤ ENNReal.ofReal j)
    (hsq : expect L s (fun A => (F A - 1) ^ 2) ≤ ENNReal.ofReal (b ^ 2)) :
    expect L s (fun A => D A * |(F A - θ) / (1 - θ) - 1|) ≤
      ENNReal.ofReal ((j + a * b) / (1 - θ)) ∧
    expect L s (fun A => if 1 + θ / 4 < D A then D A * F A else 0) ≤
      ENNReal.ofReal (50 / θ ^ 2 * a ^ 2 + 5 / θ * (a * b)) ∧
    expect L s (fun A => if 1 + θ / 4 < D A then D A + D A ^ 2 else 0) ≤
      ENNReal.ofReal (50 / θ ^ 2 * a ^ 2) := by
  let x := fun A => D A - 1
  let y := fun A => F A - 1
  have hxy := expect_abs_mul_le hs x y ha hb hvar hsq
  have hden : 0 < 1 - θ := sub_pos.mpr hθ₁
  have h₅ : 0 ≤ 5 / θ := by positivity
  have h₅₀ : 0 ≤ 50 / θ ^ 2 := by positivity
  have hscaled (f : Finset Site → ℝ) {c k : ℝ} (hc : 0 ≤ c)
      (hf : expect L s f ≤ ENNReal.ofReal k) :
      expect L s (fun A => c * f A) ≤ ENNReal.ofReal (c * k) := by
    rw [expect_scale hs hc f, ENNReal.ofReal_mul hc]
    exact mul_le_mul_right hf _
  have hsum (f g : Finset Site → ℝ) {c k : ℝ}
      (hf : ∀ A, 0 ≤ f A) (hg : ∀ A, 0 ≤ g A) (hc : 0 ≤ c) (hk : 0 ≤ k)
      (hf' : expect L s f ≤ ENNReal.ofReal c) (hg' : expect L s g ≤ ENNReal.ofReal k) :
      expect L s (fun A => f A + g A) ≤ ENNReal.ofReal (c + k) := by
    rw [expect_add hs hf hg, ENNReal.ofReal_add hc hk]
    exact add_le_add hf' hg'
  have htail (A : Finset Site) (hA : 1 + θ / 4 < D A) :
      D A + D A ^ 2 ≤ (50 / θ ^ 2) * x A ^ 2 := by
    have hA₁ : 1 ≤ D A := by linarith
    have hDsq := pow_le_pow_left₀ (hD A) (tail_rate_bound hθ hθ₁.le hA) 2
    rw [abs_of_nonneg (sub_nonneg.mpr hA₁), show D A - 1 = x A from rfl,
      mul_pow, div_pow] at hDsq
    have hDle := mul_le_mul_of_nonneg_right hA₁ (hD A)
    norm_num at hDsq
    calc
      _ ≤ 2 * D A ^ 2 := by nlinarith only [hDle]
      _ ≤ 2 * ((25 / θ ^ 2) * x A ^ 2) := by gcongr
      _ = _ := by ring
  have hvar' := hscaled (fun A => x A ^ 2) h₅₀ hvar
  refine ⟨?_, ?_, ?_⟩
  · calc
      _ ≤ expect L s (fun A => (1 - θ)⁻¹ * (|y A| + |x A| * |y A|)) := by
        apply expect_mono
        intro A
        rw [div_sub_one hden.ne', sub_sub_sub_cancel_right, abs_div, abs_of_pos hden]
        change D A * (|y A| / (1 - θ)) ≤ _
        have hDx : D A ≤ 1 + |x A| := by
          have := le_abs_self (x A)
          dsimp only [x] at this
          linarith
        rw [div_eq_mul_inv, ← mul_assoc, mul_comm (1 - θ)⁻¹]
        apply mul_le_mul_of_nonneg_right _ (inv_nonneg.mpr hden.le)
        simpa only [add_mul, one_mul] using mul_le_mul_of_nonneg_right hDx (abs_nonneg (y A))
      _ ≤ ENNReal.ofReal ((j + a * b) / (1 - θ)) := by
        rw [div_eq_inv_mul]
        exact hscaled _ (inv_nonneg.mpr hden.le)
          (hsum _ _ (fun _ => abs_nonneg _) (fun _ => by positivity) hj (mul_nonneg ha hb) habs hxy)
  · calc
      _ ≤ expect L s (fun A => (50 / θ ^ 2) * x A ^ 2 + 5 / θ * (|x A| * |y A|)) := by
        apply expect_mono
        intro A
        split_ifs with hA
        · have hF : F A ≤ 1 + |y A| := by
            have := le_abs_self (y A)
            dsimp only [y] at this
            linarith
          calc
            D A * F A ≤ D A * (1 + |y A|) := mul_le_mul_of_nonneg_left hF (hD A)
            _ ≤ 50 / θ ^ 2 * x A ^ 2 + 5 / θ * (|x A| * |y A|) := by
              rw [mul_add, mul_one, ← mul_assoc]
              refine add_le_add ((le_add_of_nonneg_right (sq_nonneg _)).trans (htail A hA)) ?_
              exact mul_le_mul_of_nonneg_right (tail_rate_bound hθ hθ₁.le hA) (abs_nonneg _)
        · positivity
      _ ≤ _ := hsum _ _ (fun _ => by positivity) (fun _ => by positivity)
        (by positivity) (by positivity) hvar' (hscaled _ h₅ hxy)
  · exact (expect_mono (fun A => by
      split_ifs with hA
      · exact htail A hA
      · positivity)).trans hvar'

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

private theorem exp_normalization {h : ℝ} (hh : 0 < h) :
    h / (1 - Real.exp (-h)) ≤ 1 + h := by
  have hexp : Real.exp (-h) < 1 := Real.exp_lt_one_iff.mpr (neg_neg_of_pos hh)
  apply (div_le_iff₀ (sub_pos.mpr hexp)).mpr
  have hadd := Real.add_one_le_exp h
  have hm : (1 + h) * Real.exp (-h) ≤ 1 := by
    rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _), one_mul]
    linarith
  linarith only [hm, mul_sub (1 + h) 1 (Real.exp (-h)), mul_one (1 + h)]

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

private theorem scalar_bounds {N k d h G Gs : ℝ}
    (hN : 0 < N) (hk : 0 ≤ k) (hd : 0 < d) (hh : 0 < h) (hG : 0 < G) (hGs : 0 < Gs)
    (hrootRatio : Real.sqrt d / Real.sqrt Gs ≤ k)
    (hrootG : Real.sqrt G ≤ 2 * Real.sqrt Gs) :
    let C := 200 + 40 * N + (2 + 4 * N * k)
    let ϑ := Real.exp (-h)
    let j := 2 * Real.sqrt d * h
    let a := 2 * Real.sqrt d
    let b := N * j / Real.sqrt Gs
    (j + a * b) / (1 - ϑ) ≤ C * (1 + h) * Real.sqrt d ∧
    50 / ϑ ^ 2 * a ^ 2 + 5 / ϑ * (a * b) ≤ C * (d / ϑ ^ 2 + h * d / (ϑ * Real.sqrt G)) ∧
    50 / ϑ ^ 2 * a ^ 2 ≤ C * d / ϑ ^ 2 := by
  intro C ϑ j a b
  have hϑ : 0 < ϑ := Real.exp_pos _
  have hϑ₁ : ϑ < 1 := Real.exp_lt_one_iff.mpr (neg_neg_of_pos hh)
  have ha2 : a ^ 2 = 4 * d := by
    dsimp only [a]
    rw [mul_pow, Real.sq_sqrt hd.le]
    ring
  have hmul : a * b ≤ 4 * N * k * Real.sqrt d * h := by
    calc
      _ = (4 * N * Real.sqrt d * h) * (Real.sqrt d / Real.sqrt Gs) := by
        dsimp only [a, b, j]
        ring
      _ ≤ (4 * N * Real.sqrt d * h) * k := mul_le_mul_of_nonneg_left hrootRatio (by positivity)
      _ = _ := by ring
  have hbG : b ≤ 4 * N * h * Real.sqrt d / Real.sqrt G := by
    apply (div_le_div_iff₀ (Real.sqrt_pos.mpr hGs) (Real.sqrt_pos.mpr hG)).mpr
    calc
      _ ≤ (N * j) * (2 * Real.sqrt Gs) :=
        mul_le_mul_of_nonneg_left hrootG (by positivity)
      _ = _ := by dsimp only [j]; ring
  have htail : 50 / ϑ ^ 2 * a ^ 2 = 200 * (d / ϑ ^ 2) := by rw [ha2]; ring
  have hcross : 5 / ϑ * (a * b) ≤ 40 * N * (h * d / (ϑ * Real.sqrt G)) := by
    calc
      _ ≤ 5 / ϑ * (a * (4 * N * h * Real.sqrt d / Real.sqrt G)) := by gcongr
      _ = (40 * N * h * (Real.sqrt d ^ 2)) / (ϑ * Real.sqrt G) := by
        dsimp only [a]
        simp only [div_eq_mul_inv, mul_inv_rev]
        ring
      _ = _ := by rw [Real.sq_sqrt hd.le]; ring
  have hNk : 0 ≤ N * k := mul_nonneg hN.le hk
  have hC₁ : 2 + 4 * N * k ≤ C := by dsimp only [C]; linarith only [hN]
  have hC₂ : 40 * N ≤ C := by dsimp only [C]; linarith only [hNk]
  have hC₃ : 200 ≤ C := by dsimp only [C]; linarith only [hN, hNk]
  refine ⟨?_, ?_, ?_⟩
  · calc
      _ ≤ ((2 + 4 * N * k) * Real.sqrt d * h) / (1 - ϑ) :=
        div_le_div_of_nonneg_right (by dsimp only [j]; nlinarith only [hmul]) (sub_nonneg.mpr hϑ₁.le)
      _ = (2 + 4 * N * k) * (h / (1 - ϑ)) * Real.sqrt d := by ring
      _ ≤ C * (1 + h) * Real.sqrt d := by
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul hC₁ (exp_normalization hh) (by positivity) (by positivity))
          (Real.sqrt_nonneg _)
  · rw [htail, mul_add]
    exact add_le_add (mul_le_mul_of_nonneg_right hC₃ (by positivity))
      (hcross.trans (mul_le_mul_of_nonneg_right hC₂ (by positivity)))
  · rw [htail, mul_div_assoc]
    exact mul_le_mul_of_nonneg_right hC₃ (by positivity)

set_option linter.unusedVariables false in
theorem mixed_window_future_volume_estimates_of_inputs
    (h_future_volume_transport :
      ∀ (κ : ℝ) (hκ : κ < 1),
        ∃ C > (0 : ℝ), ∀ L : ℕ, 1 ≤ L → ∀ βs βt : ℝ≥0, βs ≤ βt → (βt : ℝ≥0∞) < criticalIntensity L →
          let Site := Fin 6 → ℤ
          let seedLaw := fun (b c : ℝ≥0) =>
            (percolationMeasure L c).prod (percolationMeasure L (c - b))
          let later := fun (A : Finset Site) (q : (Bond → Bool) × (Bond → Bool)) =>
            ⋃ a ∈ A, cluster (seedConfig A q.1 q.2) a
          let D := fun b c A => (seedSpatialMoment L b c 0 A).toReal
          let Ppos := fun b c (f : Set Site → ℝ≥0∞) (A : Finset Site) =>
            susceptibility L b / (susceptibility L c * (A.card : ℝ≥0∞)) *
              ∫⁻ q, ((later A q).encard : ℝ≥0∞) * f (later A q) ∂seedLaw b c
          let P := fun (b c : ℝ≥0) (f : Set Site → ℝ) (A : Finset Site) =>
            (chiReal L b / (chiReal L c * A.card)) •
              ∫ q, ((later A q).encard : ℝ≥0∞).toReal • f (later A q) ∂seedLaw b c
          let Pc := fun (b c : ℝ≥0) (f : Set Site → ℂ) (A : Finset Site) =>
            (chiReal L b / (chiReal L c * A.card)) •
              ∫ q, ((later A q).encard : ℝ≥0∞).toReal • f (later A q) ∂seedLaw b c
          let Dinf := eLpNorm (fun p => finLift (D βs βt) p.1) ⊤ (rootedLaw L βs)
          (∀ A : Finset Site, A.Nonempty → Ppos βs βt 1 A = seedSpatialMoment L βs βt 0 A) ∧
          (∀ f : Set Site → ℝ≥0∞, Measurable f →
            (∀ A : Finset Site, A.Nonempty →
              Ppos βs βt 0 A = 0 ∧
              (∀ g : Set Site → ℝ≥0∞, (∀ C, f C ≤ g C) → Ppos βs βt f A ≤ Ppos βs βt g A) ∧
              ∀ g : Set Site → ℝ≥0∞, Measurable g →
                Ppos βs βt (f + g) A = Ppos βs βt f A + Ppos βs βt g A) ∧
            (∀ βl : ℝ≥0, βs ≤ βl → βl ≤ βt → ∀ A : Finset Site, A.Nonempty →
              Ppos βs βl (finLift (Ppos βl βt f)) A = Ppos βs βt f A) ∧
            volumeBiased L βs (finLift (Ppos βs βt f)) = volumeBiased L βt f) ∧
          (∀ f : Set Site → ℂ, Integrable (fun q => f q.1) (rootedLaw L βt) →
            Integrable (fun q => finLift (Pc βs βt f) q.1) (rootedLaw L βs) ∧
            (∫ q, finLift (Pc βs βt f) q.1 ∂rootedLaw L βs) =
              ∫ q, f q.1 ∂rootedLaw L βt) ∧
          (∀ (p : ℝ≥0∞), 1 ≤ p → ∀ f : Set Site → ℂ,
            MemLp (fun q => f q.1) p (rootedLaw L βt) →
            (∀ᵐ q ∂rootedLaw L βs, ∀ A : Finset Site, (A : Set Site) = q.1 →
              Integrable (fun w => ((later A w).encard : ℝ≥0∞).toReal • f (later A w))
                (seedLaw βs βt)) ∧
            eLpNorm (fun q => finLift (Pc βs βt f) q.1) p (rootedLaw L βs) ≤
              Dinf ^ (1 - (p⁻¹).toReal) * eLpNorm (fun q => f q.1) p (rootedLaw L βt)) ∧
          (∀ (θ : UnitAddTorus (Fin 6)) (A : Finset Site), A.Nonempty →
            let X := fourierMark θ
            let J := fun b : ℝ =>
              (flowG L b * chiReal L b * (phi L βt θ / phi L b.toNNReal θ)) •
                Pc βs b.toNNReal (markResidual L b.toNNReal θ) A
            Integrable (fun q => ((later A q).encard : ℝ≥0∞).toReal • X (later A q)) (seedLaw βs βt) ∧
            (∀ b : ℝ≥0, βs ≤ b → b ≤ βt →
              Integrable (fun q => ((later A q).encard : ℝ≥0∞).toReal • markResidual L b θ (later A q))
                (seedLaw βs b)) ∧
            IntervalIntegrable J volume (βs : ℝ) (βt : ℝ) ∧
            Pc βs βt X A = (phi L βt θ / phi L βs θ) • X (A : Set Site) +
              ∫ b in (βs : ℝ)..(βt : ℝ), J b) ∧
          ((∀ b : ℝ≥0, βs ≤ b → b ≤ βt → |gRate L b| ≤ κ) →
            Dinf ≤ ENNReal.ofReal (C / flowG L βs) ∧
            (let err := fun (b : ℝ≥0) => finLift (fun A => attachRate L b 1 A - 1)
            ∀ A : Finset Site, A.Nonempty →
              Integrable (fun q => ((later A q).encard : ℝ≥0∞).toReal • err βt (later A q))
                (seedLaw βs βt) ∧
              HasDerivWithinAt (fun b : ℝ => D βs b.toNNReal A)
                (flowG L βt * chiReal L βt * P βs βt (err βt) A) (Set.Ici (βs : ℝ)) (βt : ℝ) ∧
              let J := fun b : ℝ => flowG L b * chiReal L b * P βs b.toNNReal (err b.toNNReal) A
              IntervalIntegrable J volume (βs : ℝ) (βt : ℝ) ∧
              D βs βt A - 1 = ∫ b in (βs : ℝ)..(βt : ℝ), J b) ∧
            (let J := fun b : ℝ => flowG L b * chiReal L b * Real.sqrt ((eta1 L b.toNNReal).toReal)
            let e := fun (p : Set Site × Site) => finLift (fun A => D βs βt A - 1) p.1
            IntervalIntegrable J volume (βs : ℝ) (βt : ℝ) ∧
            eLpNorm e 1 (rootedLaw L βs) ≤ ENNReal.ofReal (∫ b in (βs : ℝ)..(βt : ℝ), J b) ∧
            eLpNorm e 2 (rootedLaw L βs) ≤
              ENNReal.ofReal (C * (∫ b in (βs : ℝ)..(βt : ℝ), J b) / Real.sqrt (flowG L βs)))))
    (h_stopped_scale_window :
      ∀ (W a : ℝ) (hW : 0 ≤ W) (ha : 0 < a)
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
    (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (hc₀ : 0 < c₀) (hc₀₁ : c₀ ≤ 1) :
  ∃ C > (0 : ℝ), ∃ L₀ : ℕ, ∀ L ≥ L₀, ∀ T : ℝ,
    EntryHistory L δ M c₀ K K' T →
    ∀ βs β : ℝ≥0, βs < β → (β : ℝ≥0∞) < criticalIntensity L →
    entryS0 L ≤ flowTime L β → flowTime L β ≤ T →
    let h := flowTime L β - flowTime L βs
    let d := flowLambda L β
    h ≤ Real.log (1 / d) / 2 →
    let ϑ := Real.exp (-h)
    let q := 1 + ϑ / 4
    let G := flowG L β
    let D := attachRate L βs 1
    let F A := (seedSpatialMoment L βs β 0 A).toReal
    let U A := (F A - ϑ) / (1 - ϑ)
    let E (f : Finset (Fin 6 → ℤ) → ℝ) := volumeBiased L βs (finLift fun A => ENNReal.ofReal (f A))
    E (fun A => D A * |U A - 1|) ≤ ENNReal.ofReal (C * (1 + h) * Real.sqrt d) ∧
    E (fun A => if q < D A then D A * F A else 0) ≤
      ENNReal.ofReal (C * (d / ϑ ^ 2 + h * d / (ϑ * Real.sqrt G))) ∧
    E (fun A => if q < D A then D A + D A ^ 2 else 0) ≤ ENNReal.ofReal (C * d / ϑ ^ 2) := by
  classical
  obtain ⟨N, hN, htransport⟩ := h_future_volume_transport (1 / 2) (by norm_num)
  obtain ⟨c, hc, _, _, Cw, hCw, _, _, Lw, hwindow⟩ :=
    h_stopped_scale_window (1 / 2) 1 (by norm_num) (by norm_num) δ M c₀ K K' hc₀ hc₀₁
  let k := Real.sqrt (2 / c)
  let C := 200 + 40 * N + (2 + 4 * N * k)
  let ε := min (1 / 40 : ℝ) ((1 / (4 * Cw)) ^ 2)
  have hε : 0 < ε := lt_min (by norm_num) (by positivity)
  refine ⟨C, by positivity, max Lw (max 1 ⌈c₀⁻¹ / ε⌉₊), ?_⟩
  intro L hL T H s t hst ht hentry hT h d hlength ϑ q G D F U E
  have hLw : Lw ≤ L := (le_max_left _ _).trans hL
  have hL' : max 1 ⌈c₀⁻¹ / ε⌉₊ ≤ L := (le_max_right _ _).trans hL
  have hL₁ : 1 ≤ L := (le_max_left _ _).trans hL'
  have hLε : ⌈c₀⁻¹ / ε⌉₊ ≤ L := (le_max_right _ _).trans hL'
  obtain ⟨hd, hdε⟩ := small_coupling hL₁ H hε hLε ht hentry hT
  have hd₄₀ : d ≤ 1 / 40 := hdε.trans (min_le_left _ _)
  have hd₁ : d ≤ 1 := hd₄₀.trans (by norm_num)
  have hh : 0 < h := sub_pos.mpr (clock_lt hL₁ hst ht (by linarith [Auxiliary269.one_le_entryS0 hL₁]))
  have hϑ : 0 < ϑ := Real.exp_pos _
  have hϑ₁ : ϑ < 1 := Real.exp_lt_one_iff.mpr (neg_neg_of_pos hh)
  have hhalf : 0 < entryS0 L / 2 := by linarith [Auxiliary269.one_le_entryS0 hL₁]
  obtain ⟨_, hwindowAt, hhistoryAt⟩ := hwindow L hLw T H
  obtain ⟨_, _, _, hcompare, u, hut, hu, hutime⟩ := hwindowAt t ht hentry hT
  have hsub (v : ℝ≥0) (hvt : v ≤ t) : (v : ℝ≥0∞) < criticalIntensity L :=
    (ENNReal.coe_le_coe.mpr hvt).trans_lt ht
  have hlength' : h ≤ (1 / 2) * Real.log (1 / d) := by
    calc
      _ ≤ _ := hlength
      _ = _ := by ring
  -- The full half-logarithmic window starts within the available history.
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
  have hrootG : Real.sqrt G ≤ 2 * Real.sqrt (flowG L s) := calc
    _ ≤ Real.sqrt (4 * flowG L s) := Real.sqrt_le_sqrt (by linarith only [hGb, hGs])
    _ = _ := by rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4)]; norm_num
  have hrootRatio : Real.sqrt d / Real.sqrt (flowG L s) ≤ k := by
    rw [← Real.sqrt_div hd.le]
    apply Real.sqrt_le_sqrt
    have hpow : d ≤ d ^ (0.287 : ℝ) := by
      simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge hd hd₁
        (show (0.287 : ℝ) ≤ 1 by norm_num)
    apply (div_le_iff₀ hGs).mpr
    rw [div_mul_eq_mul_div, le_div_iff₀ hc, mul_comm d c]
    exact ((mul_le_mul_of_nonneg_left hpow hc.le).trans hGlo).trans hGb
  -- Convert the two transport norms into moments under the earlier shape law.
  obtain ⟨_, _, hJ, hnorm₁, hnorm₂⟩ :=
    (htransport L hL₁ s t hst.le ht).2.2.2.2.2 hκ
  let j := 2 * Real.sqrt d * h
  let a := 2 * Real.sqrt d
  let b := N * j / Real.sqrt (flowG L s)
  have ha : 0 ≤ a := by positivity
  have hb : 0 ≤ b := by positivity
  have hj : 0 ≤ j := by positivity
  have ha2 : a ^ 2 = 4 * d := by
    change (2 * Real.sqrt d) ^ 2 = _
    rw [mul_pow, Real.sq_sqrt (show 0 ≤ d from hd.le)]
    ring
  have hJbound := integral_variance hst.le hspos ht hd hη hJ
  have habs : expect L s (fun A => |F A - 1|) ≤ ENNReal.ofReal j := by
    rw [expect_abs_eq_norm (hsub s hst.le)]
    exact hnorm₁.trans (ENNReal.ofReal_le_ofReal hJbound)
  have hsq : expect L s (fun A => (F A - 1) ^ 2) ≤ ENNReal.ofReal (b ^ 2) := by
    apply expect_square_le (hsub s hst.le) _ hb
    exact hnorm₂.trans (ENNReal.ofReal_le_ofReal
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hJbound hN.le) (Real.sqrt_nonneg _)))
  have hV : expect L s (fun A => (D A - 1) ^ 2) ≤ ENNReal.ofReal (a ^ 2) := by
    have hv : eta1 L s = expect L s (fun A => (D A - 1) ^ 2) := by
      rw [eta1, attach_mean hL₁ (hsub s hst.le)]
    rw [← hv, ha2]
    exact (hη s le_rfl hst.le).trans (ENNReal.ofReal_le_ofReal (by linarith only [hd]))
  have hD (A : Finset Site) : 0 ≤ D A := by
    simpa only [finLift_coe] using
      (Auxiliary49.finLift_attachRate_one_bounds hL₁ (hsub s hst.le) hGs (A : Set Site)).1
  obtain ⟨h₁, h₂, h₃⟩ := moments (hsub s hst.le) D F hϑ hϑ₁ ha hb hj hD hV habs hsq
  obtain ⟨r₁, r₂, r₃⟩ :=
    scalar_bounds hN (Real.sqrt_nonneg _) hd hh hG hGs hrootRatio hrootG
  exact ⟨h₁.trans (ENNReal.ofReal_le_ofReal r₁), h₂.trans (ENNReal.ofReal_le_ofReal r₂),
    h₃.trans (ENNReal.ofReal_le_ofReal r₃)⟩

end Z6

end
