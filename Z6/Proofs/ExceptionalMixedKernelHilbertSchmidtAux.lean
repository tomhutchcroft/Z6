module

public import Mathlib
public import Z6.Defs.Sec6
public import Z6.Foundations.SquareDiagram
public import Z6.Defs.Entry
public import Z6.Evolution.AlternatingClusterKernel
import all Z6.Evolution.AlternatingClusterKernel
import Z6.Evolution.AttachmentNormalization
import Z6.Evolution.Generator
import Z6.Evolution.FutureVolumePairMomentUpperAux
import Z6.Evolution.FutureVolumeExteriorFormula
import Z6.Evolution.MarkedAttachmentMeansAux
import Z6.Foundations.ClusterConditioning
import Z6.Proofs.CommonBoundaryWeightForm
import Z6.Proofs.LargeContactLowFrequencyCap
import Z6.Proofs.MixedContactMassIncrementAux
import all Z6.Proofs.MixedContactPathSeriesDomination
import all Z6.Proofs.MixedContactPathSeriesDominationAux

/-! # Estimates for the exceptional mixed kernel -/

public section

open Classical MeasureTheory UnitAddTorus Filter Set
open scoped NNReal ENNReal Topology ComplexConjugate

namespace Z6.Auxiliary154

open Auxiliary77 (Site Shape shift)

theorem attachRate_shift (L : ℕ) (s : ℝ≥0) (A : Shape) (z : Site) :
    attachRate L s 1 (shift A z).1 = attachRate L s 1 A.1 := by
  change attachRate L s 1 (A.1.map (Equiv.addRight z).toEmbedding) = _
  rw [Finset.map_eq_image]
  exact Auxiliary149.attach_one_shift L s A.1 z

theorem attach_mean {L : ℕ} (hL : 1 ≤ L) {b : ℝ≥0}
    (hb : (b : ℝ≥0∞) < criticalIntensity L) :
    volumeBiasedReal L b (finLift (attachRate L b 1)) = 1 := by
  have h := attachment_normalization_of_inputs.{0}
    (fun Λ fi de J hJ f β hβ => @merger_generator_deriv Λ fi de J hJ f β hβ)
    cluster_conditioning_indep hL hb
  exact h.2.2.2.1

theorem clock_mono {L : ℕ} {s t : ℝ≥0} (hst : s ≤ t)
    (ht : (t : ℝ≥0∞) < criticalIntensity L) : flowTime L s ≤ flowTime L t :=
  Auxiliary269.flowTime_mono_real s.coe_nonneg (NNReal.coe_le_coe.mpr hst) (by simpa using ht)

theorem clock_lt {L : ℕ} (hL : 1 ≤ L) {s t : ℝ≥0} (hst : s < t)
    (ht : (t : ℝ≥0∞) < criticalIntensity L) (hpos : 0 < flowTime L t) :
    flowTime L s < flowTime L t := by
  refine lt_of_le_of_ne (clock_mono hst.le ht) fun he => ?_
  have hs := (ENNReal.coe_le_coe.mpr hst.le).trans_lt ht
  exact hst.ne (Auxiliary64.eq_of_flowTime_eq hL (fun _ hb => attach_mean hL hb) hs hpos he.symm).symm

theorem eta_le {L : ℕ} {δ M c₀ T : ℝ} {K K' : ℕ → ℝ}
    (H : EntryHistory L δ M c₀ K K' T) {b : ℝ≥0}
    (hb : (b : ℝ≥0∞) < criticalIntensity L) (hhalf : entryS0 L / 2 ≤ flowTime L b)
    (hT : flowTime L b ≤ T) : eta1 L b ≤ ENNReal.ofReal (flowLambda L b) := by
  have h := (H.1.2.2.2 b b.coe_nonneg (by simpa using hb) hhalf hT).2.2.2.1
  simp only [Real.toNNReal_coe] at h
  exact le_trans le_self_add (le_trans le_self_add h)

theorem exp_normalization {h : ℝ} (hh : 0 < h) :
    h / (1 - Real.exp (-h)) ≤ 1 + h := by
  have hexp : Real.exp (-h) < 1 := Real.exp_lt_one_iff.mpr (neg_neg_of_pos hh)
  apply (div_le_iff₀ (sub_pos.mpr hexp)).mpr
  have hadd := Real.add_one_le_exp h
  have hm : (1 + h) * Real.exp (-h) ≤ 1 := by
    rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _), one_mul]
    linarith
  linarith only [hm, mul_sub (1 + h) 1 (Real.exp (-h)), mul_one (1 + h)]

theorem shape_average {L : ℕ} {b : ℝ≥0} (hb : (b : ℝ≥0∞) < criticalIntensity L)
    (anchor : Shape → Site) (F : Finset Site → ℝ≥0∞)
    (hF : ∀ A z, F (shift A z).1 = F A.1) :
    (∑' A, Auxiliary77.rawWeight L b anchor A * F A.1) = volumeBiased L b (finLift F) := by
  simpa only [Auxiliary77.weight, ENNReal.ofReal_toReal (Auxiliary77.rawWeight_ne_top hb anchor _), finLift_coe]
    using Auxiliary149.volumeBiased_shape hb anchor (finLift F) (fun A => by simp [Auxiliary77.rep, finLift_coe, hF])

theorem rate_variance {L : ℕ} (hL : 1 ≤ L) {b : ℝ≥0}
    (hb : (b : ℝ≥0∞) < criticalIntensity L) :
    volumeBiased L b (finLift fun A => ENNReal.ofReal ((attachRate L b 1 A - 1) ^ 2)) =
      eta1 L b := by
  rw [eta1, attach_mean hL hb]

theorem rate_exception {L : ℕ} (hL : 1 ≤ L) {b : ℝ≥0}
    (hb : (b : ℝ≥0∞) < criticalIntensity L) :
    volumeBiased L b (finLift fun A => if 2 < attachRate L b 1 A then 1 else 0) ≤ eta1 L b := by
  rw [← rate_variance hL hb, volumeBiased, volumeBiased]
  simp only [div_eq_mul_inv]
  apply mul_le_mul_left
  apply lintegral_mono
  intro ω
  dsimp only
  apply mul_le_mul_right
  by_cases hfin : (cluster ω 0).Finite
  · rw [← hfin.coe_toFinset, finLift_coe, finLift_coe]
    split_ifs with h
    · rw [← ENNReal.ofReal_one]
      apply ENNReal.ofReal_le_ofReal
      nlinarith only [h, sq_nonneg (attachRate L b 1 hfin.toFinset - 2)]
    · exact bot_le
  · simp [finLift, hfin]

theorem shape_moment_sq {L : ℕ} {b : ℝ≥0}
    (hb : (b : ℝ≥0∞) < criticalIntensity L) (F : Finset Site → ℝ) (a : ℝ) (ha : 0 ≤ a)
    (hF : eLpNorm (fun p => finLift F p.1) 2 (rootedLaw L b) ≤ ENNReal.ofReal a) :
    volumeBiased L b (finLift fun A => ENNReal.ofReal (F A ^ 2)) ≤ ENNReal.ofReal (a ^ 2) := by
  let u : Set Site × Site → ℝ := fun p => finLift F p.1
  have hu := (Auxiliary257.aemeasurable_rootedLaw L b u).aestronglyMeasurable
  have hnorm := eLpNorm_nnreal_pow_eq_lintegral (p := (2 : ℝ≥0)) (by norm_num) hu
  have hnorm' : eLpNorm u 2 (rootedLaw L b) ^ (2 : ℕ) =
      ∫⁻ p, ‖u p‖ₑ ^ (2 : ℕ) ∂rootedLaw L b := by
    simpa only [ENNReal.coe_ofNat, NNReal.coe_ofNat, ENNReal.rpow_two] using hnorm
  rw [← Auxiliary257.lintegral_fst_rootedLaw hb, ENNReal.ofReal_pow ha]
  refine (le_of_eq (lintegral_congr_ae ?_)).trans (hnorm'.symm.trans_le (pow_le_pow_left' hF 2))
  filter_upwards [Auxiliary257.ae_rootedLaw_finite L b] with p hp
  dsimp only [u]
  rw [← hp.coe_toFinset]
  simp only [finLift_coe, ← ofReal_norm, Real.norm_eq_abs,
    ← ENNReal.ofReal_pow (abs_nonneg _), sq_abs]

theorem integral_variance {L : ℕ} {s t : ℝ≥0} (hst : s ≤ t)
    (hs : 0 < (s : ℝ)) (ht : (t : ℝ≥0∞) < criticalIntensity L)
    {d : ℝ} (hd : 0 < d)
    (hη : ∀ b : ℝ≥0, s ≤ b → b ≤ t → eta1 L b ≤ ENNReal.ofReal (2 * d))
    (hJ : IntervalIntegrable (fun x => flowG L x * chiReal L x *
      Real.sqrt (eta1 L x.toNNReal).toReal) volume (s : ℝ) t) :
    (∫ x in (s : ℝ)..(t : ℝ), flowG L x * chiReal L x *
      Real.sqrt (eta1 L x.toNNReal).toReal) ≤
      2 * Real.sqrt d * (flowTime L t - flowTime L s) := by
  have hst' : (s : ℝ) ≤ (t : ℝ) := NNReal.coe_le_coe.mpr hst
  have ht' : ENNReal.ofReal (t : ℝ) < criticalIntensity L := by simpa using ht
  have hdomain (x : ℝ) (hx : x ∈ Icc (s : ℝ) (t : ℝ)) :
      0 < x ∧ ENNReal.ofReal x < criticalIntensity L :=
    ⟨hs.trans_le hx.1, (ENNReal.ofReal_le_ofReal hx.2).trans_lt ht'⟩
  have hderiv (x : ℝ) (hx : x ∈ Icc (s : ℝ) (t : ℝ)) :
      HasDerivAt (flowTime L) (flowG L x * chiReal L x) x := by
    obtain ⟨hx₀, hxcrit⟩ := hdomain x hx
    have hd' := ((Auxiliary269.analyticOnNhd_chiReal L x ⟨hx₀, hxcrit⟩).differentiableAt.hasDerivAt).log
      (chiReal_pos hxcrit).ne'
    change HasDerivAt (flowTime L) _ x at hd'
    have he : deriv (flowTime L) x = flowG L x * chiReal L x := by
      rw [← derivWithin_of_mem_nhds (Ici_mem_nhds hx₀), derivWithin_flowTime hx₀.le hxcrit]
    rwa [← he, hd'.deriv]
  have hcont : ContinuousOn (fun x => flowG L x * chiReal L x) (Icc (s : ℝ) (t : ℝ)) := by
    have hc : ContinuousOn (chiReal L) (Icc (s : ℝ) (t : ℝ)) :=
      fun x hx => (Auxiliary269.analyticOnNhd_chiReal L x (hdomain x hx)).continuousAt.continuousWithinAt
    have hd' : ContinuousOn (deriv (chiReal L)) (Icc (s : ℝ) (t : ℝ)) :=
      fun x hx => ((Auxiliary269.analyticOnNhd_chiReal L).deriv x
        (hdomain x hx)).continuousAt.continuousWithinAt
    refine (hd'.div hc fun x hx => (chiReal_pos (hdomain x hx).2).ne').congr ?_
    intro x hx
    have hχ := chiReal_pos (hdomain x hx).2
    change flowG L x * chiReal L x = deriv (chiReal L) x / chiReal L x
    rw [flowG_eq_deriv L (hdomain x hx).1]
    field_simp
  have hint : IntervalIntegrable (fun x => flowG L x * chiReal L x) volume (s : ℝ) t :=
    hcont.intervalIntegrable_of_Icc hst'
  rw [← uIcc_of_le hst'] at hderiv
  rw [← intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint,
    ← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_mono_on hst' hJ (hint.const_mul _)
  intro x hx
  have hx₀ := (hdomain x hx).1.le
  have hηx := hη x.toNNReal
    (by rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ hx₀]; exact hx.1)
    (by rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ hx₀]; exact hx.2)
  have hηr := ENNReal.toReal_mono ENNReal.ofReal_ne_top hηx
  rw [ENNReal.toReal_ofReal (by positivity)] at hηr
  have hsqrt : Real.sqrt (2 * d) ≤ 2 * Real.sqrt d := by
    rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
    exact mul_le_mul_of_nonneg_right (by rw [Real.sqrt_le_left (by norm_num)]; norm_num)
      (Real.sqrt_nonneg _)
  rw [mul_comm (2 * Real.sqrt d)]
  exact mul_le_mul_of_nonneg_left ((Real.sqrt_le_sqrt hηr).trans hsqrt)
    (mul_nonneg (flowG_nonneg (hdomain x hx).2) (chiReal_pos (hdomain x hx).2).le)

theorem small_coupling {L : ℕ} (hL : 1 ≤ L) {δ M c₀ T ε : ℝ} {K K' : ℕ → ℝ}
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

theorem series_le {r q E : ℝ} (hr : 0 ≤ r) (hq : 0 ≤ q) (hE : 0 ≤ E)
    {θ : ℝ} (hθ : 0 < θ) (hgap : θ / 2 ≤ 1 - r * q)
    (f : ℕ → ℝ≥0∞) (hf : ∀ m, f m ≤ ENNReal.ofReal (q ^ m * E)) :
    (∑' m, ENNReal.ofReal r ^ m * f m) ≤ ENNReal.ofReal (2 * E / θ) := by
  have hrq : ENNReal.ofReal (r * q) < 1 := by
    rw [← ENNReal.ofReal_one, ENNReal.ofReal_lt_ofReal_iff (by norm_num)]
    linarith only [hgap, hθ]
  calc
    _ ≤ ∑' n : ℕ, ENNReal.ofReal (r * q) ^ n * ENNReal.ofReal E := by
      refine tsum_le_tsum fun m => (mul_le_mul_right (hf m) _).trans_eq ?_
      rw [ENNReal.ofReal_mul (pow_nonneg hq _), ENNReal.ofReal_pow hq,
        ENNReal.ofReal_mul hr, mul_pow, mul_assoc]
    _ = (1 - ENNReal.ofReal (r * q))⁻¹ * ENNReal.ofReal E := by
      rw [ENNReal.tsum_mul_right, ENNReal.tsum_geometric]
    _ ≤ ENNReal.ofReal (2 * E / θ) := by
      rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_sub _ (mul_nonneg hr hq)]
      rw [← ENNReal.ofReal_inv_of_pos (by linarith only [hgap, hθ] : 0 < 1 - r * q),
        ← ENNReal.ofReal_mul (inv_nonneg.mpr (by linarith only [hgap, hθ]) : 0 ≤ (1 - r * q)⁻¹)]
      apply ENNReal.ofReal_le_ofReal
      rw [inv_mul_eq_div, show (2 * E / θ : ℝ) = E / (θ / 2) by ring]
      exact div_le_div_of_nonneg_left hE (by positivity) hgap

theorem exceptional_square {α : Type*} (ws wt : α → ℝ≥0∞) (P Q : α → Prop)
    (J : α → α → ℂ) (D : α → ℝ) {G : ℝ} (hG : 0 ≤ G)
    (hs : ∑' A, ws A = 1) (ht : ∑' B, wt B = 1)
    (hJ : ∀ A B, ‖J A B‖ ≤ G * D B) :
    (∑' A, ∑' B, ws A * wt B *
        ‖if P A ∨ Q B ∨ 2 < D B then J A B else 0‖ₑ ^ 2) ≤
      ENNReal.ofReal (4 * G ^ 2) *
        ((∑' A, ws A * (if P A then 1 else 0)) +
          (∑' B, wt B * (if Q B then 1 else 0)) +
          (∑' B, wt B * ENNReal.ofReal ((D B - 1) ^ 2))) := by
  classical
  let p (A : α) : ℝ≥0∞ := if P A then 1 else 0
  let q (B : α) : ℝ≥0∞ := if Q B then 1 else 0
  let e (B : α) : ℝ≥0∞ := ENNReal.ofReal ((D B - 1) ^ 2)
  let c := ENNReal.ofReal (4 * G ^ 2)
  have hp (A B : α) :
      ‖if P A ∨ Q B ∨ 2 < D B then J A B else 0‖ₑ ^ 2 ≤ c * (p A + q B + e B) := by
    rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _)]
    by_cases hb : 2 < D B
    · simp only [hb, or_true, ite_true]
      calc
        _ ≤ ENNReal.ofReal ((G * D B) ^ 2) :=
          ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (norm_nonneg _) (hJ A B) 2)
        _ ≤ c * e B := by
          dsimp only [c, e]
          rw [← ENNReal.ofReal_mul (by positivity : 0 ≤ 4 * G ^ 2)]
          apply ENNReal.ofReal_le_ofReal
          rw [mul_pow, show 4 * G ^ 2 * (D B - 1) ^ 2 = G ^ 2 * (4 * (D B - 1) ^ 2) by ring]
          apply mul_le_mul_of_nonneg_left _ (sq_nonneg G)
          nlinarith only [hb, sq_nonneg (D B - 2)]
        _ ≤ _ := mul_le_mul_right (le_add_left (show e B ≤ e B from le_rfl)) _
    · by_cases hpq : P A ∨ Q B
      · have hOne : (1 : ℝ≥0∞) ≤ p A + q B + e B := by
          rcases hpq with hp | hq
          · simpa only [p, hp, ite_true] using (le_add_right le_self_add : (1 : ℝ≥0∞) ≤ 1 + q B + e B)
          · simpa only [q, hq, ite_true] using (le_add_right le_add_self : (1 : ℝ≥0∞) ≤ p A + 1 + e B)
        have hn : ‖J A B‖ ≤ 2 * G := (hJ A B).trans (by nlinarith only [not_lt.mp hb, hG])
        rw [ite_eq_left (hpq.imp_right Or.inl)]
        have he : ENNReal.ofReal (‖J A B‖ ^ 2) ≤ c := by
          apply ENNReal.ofReal_le_ofReal
          simpa only [mul_pow, show (2 : ℝ) ^ 2 = 4 by norm_num] using
            pow_le_pow_left₀ (norm_nonneg _) hn 2
        exact he.trans (by simpa only [mul_one] using mul_le_mul_right hOne c)
      · simp [not_or.mp hpq, hb]
  change _ ≤ c * ((∑' A, ws A * p A) + (∑' B, wt B * q B) + (∑' B, wt B * e B))
  calc
    _ ≤ ∑' A, ∑' B, ws A * wt B * (c * (p A + q B + e B)) := by
      exact tsum_le_tsum fun A => tsum_le_tsum fun B => mul_le_mul_right (hp A B) _
    _ = _ := by
      simp_rw [show ∀ A B, ws A * wt B * (c * (p A + q B + e B)) =
        c * (ws A * p A * wt B + ws A * (wt B * q B) + ws A * (wt B * e B)) by
        intro A B; ring, ENNReal.tsum_mul_left, tsum_add,
        ENNReal.tsum_mul_left, ht, mul_one]
      rw [ENNReal.tsum_mul_right, ENNReal.tsum_mul_right, hs, one_mul, one_mul]

@[expose] noncomputable def weightedContact (L : ℕ) (A B : Shape) (p : Site → Site → ℝ≥0∞) : ℝ≥0∞ :=
  ∑' u, ∑' v, ENNReal.ofReal (attachWeight L A.1 u) * p u v *
    ENNReal.ofReal (attachWeight L B.1 v)

theorem weightedContact_finite (L : ℕ) (A B : Shape) {p : Site → Site → ℝ≥0∞}
    (hp : ∀ u v, p u v ≠ ⊤) : weightedContact L A B p ≠ ⊤ := by
  unfold weightedContact
  rw [tsum_eq_sum (s := Auxiliary77.attachCandidates L A.1)
    (fun u hu => by simp [Auxiliary77.attachWeight_zero_of_notMem L A.1 u hu])]
  refine ENNReal.sum_ne_top.mpr fun u _ => ?_
  rw [tsum_eq_sum (s := Auxiliary77.attachCandidates L B.1)
    (fun v hv => by simp [Auxiliary77.attachWeight_zero_of_notMem L B.1 v hv])]
  exact ENNReal.sum_ne_top.mpr fun v _ =>
    ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (hp u v)) ENNReal.ofReal_ne_top

theorem weightedContact_toReal (L : ℕ) (A B : Shape) {p : Site → Site → ℝ≥0∞}
    (hp : ∀ u v, p u v ≠ ⊤) :
    (weightedContact L A B p).toReal =
      ∑' u, ∑' v, attachWeight L A.1 u * (p u v).toReal * attachWeight L B.1 v := by
  let f (u v : Site) := ENNReal.ofReal (attachWeight L A.1 u) * p u v *
    ENNReal.ofReal (attachWeight L B.1 v)
  have hrow (u : Site) : (∑' v, f u v) ≠ ⊤ := by
    rw [tsum_eq_sum (s := Auxiliary77.attachCandidates L B.1)
      (fun v hv => by simp [f, Auxiliary77.attachWeight_zero_of_notMem L B.1 v hv])]
    exact ENNReal.sum_ne_top.mpr fun v _ =>
      ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (hp u v)) ENNReal.ofReal_ne_top
  change (∑' u, ∑' v, f u v).toReal = _
  rw [ENNReal.tsum_toReal_eq hrow]
  refine tsum_congr fun u => ?_
  have hfin (v : Site) : f u v ≠ ⊤ :=
    ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (hp u v)) ENNReal.ofReal_ne_top
  rw [ENNReal.tsum_toReal_eq hfin]
  simp only [f, ENNReal.toReal_mul, ENNReal.toReal_ofReal (Auxiliary257.attachWeight_nonneg ..)]

theorem weightedContact_mono (L : ℕ) (A B : Shape)
    {p q : Site → Site → ℝ≥0∞} (hle : ∀ u v, p u v ≤ q u v) :
    weightedContact L A B p ≤ weightedContact L A B q :=
  tsum_le_tsum fun _ => tsum_le_tsum fun _ => by gcongr; exact hle _ _

theorem weightedContact_add (L : ℕ) (A B : Shape) (p q : Site → Site → ℝ≥0∞) :
    weightedContact L A B (p + q) = weightedContact L A B p + weightedContact L A B q := by
  simp only [weightedContact, Pi.add_apply, mul_add, add_mul, tsum_add]

theorem fourier_loss {L : ℕ} {b : ℝ≥0} (hb : (b : ℝ≥0∞) < criticalIntensity L)
    (k : UnitAddTorus (Fin 6)) (A B : Shape) (p e : Site → Site → Site → ℝ≥0∞)
    (he : ∀ z u v, p z u v + e z u v = twoPointOff L b (A.1 ∪ (shift B z).1) u v) :
    let f (z : Site) := Auxiliary77.contact L b A (shift B z)
    let g (z : Site) := (weightedContact L A (shift B z) (p z)).toReal
    let den : ℝ := chiReal L b * A.1.card * B.1.card
    let loss := (∑' z, mFourier z k * (f z : ℂ)) / (den : ℂ) -
      (∑' z, mFourier z k * (g z : ℂ)) / (den : ℂ)
    ‖loss‖ₑ ≤ (∑' z, weightedContact L A (shift B z) (e z)) / ENNReal.ofReal den ∧
    ‖loss‖ ≤ (∑' z, f z) / den := by
  intro f g den loss
  let E (z : Site) := weightedContact L A (shift B z) (e z)
  have hp (z u v : Site) : p z u v ≠ ⊤ :=
    ne_top_of_le_ne_top (measure_ne_top _ _) (le_self_add.trans_eq (he z u v))
  have hE (z u v : Site) : e z u v ≠ ⊤ :=
    ne_top_of_le_ne_top (measure_ne_top _ _) (le_add_self.trans_eq (he z u v))
  have hsum (z : Site) : g z + (E z).toReal = f z := by
    dsimp only [g, E]
    rw [← ENNReal.toReal_add (weightedContact_finite _ _ _ (hp z)) (weightedContact_finite _ _ _ (hE z)),
      ← weightedContact_add]
    have eqn : p z + e z = twoPointOff L b (A.1 ∪ (shift B z).1) := funext fun u => funext (he z u)
    rw [eqn]
    exact weightedContact_toReal _ _ _ (p := twoPointOff L b (A.1 ∪ (shift B z).1))
      fun _ _ => measure_ne_top _ _
  have hs := (Auxiliary77.majorant_summable hb A B).of_nonneg_of_le
    (fun z => Auxiliary77.contact_nonneg L b A (shift B z)) (Auxiliary77.contact_shift_le L b A B)
  have hg : Summable g := hs.of_nonneg_of_le (fun _ => ENNReal.toReal_nonneg)
    (fun z => (le_add_of_nonneg_right ENNReal.toReal_nonneg).trans_eq (hsum z))
  have hn (y : ℝ) (hy : 0 ≤ y) (z : Site) : ‖mFourier z k * (y : ℂ)‖ = y := by
    rw [norm_mul, Auxiliary77.phase_norm, one_mul, Complex.norm_real, Real.norm_of_nonneg hy]
  have hx : 0 < den := mul_pos (mul_pos (chiReal_pos (by simpa using hb))
    (Nat.cast_pos.mpr A.2.card_pos)) (Nat.cast_pos.mpr B.2.card_pos)
  have hh : loss = (∑' z, mFourier z k * ((E z).toReal : ℂ)) / (den : ℂ) := by
    dsimp only [loss]
    rw [← sub_div, ← (Auxiliary77.contact_fourier_summable hb k A B).tsum_sub
      (((hg.congr fun z => (hn _ ENNReal.toReal_nonneg z).symm).of_norm) :
        Summable (fun z => mFourier z k * (g z : ℂ)))]
    congr 1
    refine tsum_congr fun z => ?_
    rw [← mul_sub, ← Complex.ofReal_sub]
    congr 2
    linarith only [hsum z]
  have hme (z : Site) : ‖mFourier z k * ((E z).toReal : ℂ)‖ₑ = E z := by
    rw [← ofReal_norm, hn _ ENNReal.toReal_nonneg, ENNReal.ofReal_toReal (weightedContact_finite _ _ _ (hE z))]
  constructor
  · rw [hh, ← ofReal_norm, norm_div, Complex.norm_real, Real.norm_of_nonneg hx.le,
      ENNReal.ofReal_div_of_pos hx, ofReal_norm]
    exact ENNReal.div_le_div (eNorm_tsum_le_tsum_eNorm.trans_eq (tsum_congr hme)) le_rfl
  · rw [hh, norm_div, Complex.norm_real, Real.norm_of_nonneg hx.le]
    apply div_le_div_of_nonneg_right _ hx.le
    have hpoint (z : Site) : ‖mFourier z k * ((E z).toReal : ℂ)‖ ≤ f z := by
      rw [hn _ ENNReal.toReal_nonneg]
      exact (le_add_of_nonneg_left ENNReal.toReal_nonneg).trans_eq (hsum z)
    have hss := hs.of_nonneg_of_le (fun _ => norm_nonneg _) hpoint
    exact (norm_tsum_le_tsum_norm hss).trans
      (hss.tsum_le_tsum hpoint hs)

theorem marked_eq_contact (L : ℕ) (b : ℝ≥0) (A C : Shape) :
    markedContactKernel L b (fun _ _ _ _ => 1) A.1 C.1 = (Auxiliary77.contact L b A C : ℂ) := by
  rw [Auxiliary257.markedContactKernel_one]
  exact congrArg Complex.ofReal
    (weightedContact_toReal L A C (p := twoPointOff L b (A.1 ∪ C.1)) fun _ _ => measure_ne_top _ _)

theorem square_split {α : Type*} (ws wt : α → ℝ≥0∞) (bad : α → α → Prop)
    (J P : α → α → ℂ) (M : α → α → ℝ≥0∞) (B : ℝ≥0∞)
    [DecidableRel bad] (hbad : ∀ a b, bad a b → P a b = 0)
    (hgood : ∀ a b, ¬ bad a b → ‖J a b - P a b‖ₑ ≤ B ∧ ‖J a b - P a b‖ₑ ≤ M a b) :
    (∑' a, ∑' b, ws a * wt b * ‖J a b - P a b‖ₑ ^ 2) ≤
      (∑' a, ∑' b, ws a * wt b * ‖if bad a b then J a b else 0‖ₑ ^ 2) +
      B * ∑' a, ∑' b, ws a * wt b * M a b := by
  simp_rw [← ENNReal.tsum_mul_left, ← tsum_add]
  apply tsum_le_tsum
  intro a
  apply tsum_le_tsum
  intro b
  dsimp only
  rw [← mul_assoc B, mul_comm B (ws a * wt b), mul_assoc (ws a * wt b), ← mul_add]
  apply mul_le_mul_right
  by_cases h : bad a b
  · simp only [hbad _ _ h, sub_zero, ite_eq_left h]
    exact le_self_add
  · rw [ite_eq_right h, eNorm_zero, zero_pow (by decide : (2 : ℕ) ≠ 0), zero_add, pow_two]
    exact mul_le_mul' (hgood a b h).1 (hgood a b h).2

theorem final_bound {h G d Cb Cp Ct : ℝ}
    (hh : 0 ≤ h) (hG : 0 ≤ G) (hG₁ : G ≤ 1) (hd : 0 ≤ d)
    (hCb : 0 ≤ Cb) (hCp : 0 ≤ Cp) (hCt : 0 ≤ Ct) :
    let θ := Real.exp (-h)
    Cb * (1 + h) ^ 2 * G * d +
        2 * G * (Cp * (G * d / θ ^ 3 + h * Real.sqrt G * d / θ ^ 2) +
          Ct * (1 + h) ^ 2 / θ * G * d) ≤
      (Cb + 4 * Cp + 2 * Ct) * Real.exp (4 * h) * G * d := by
  intro θ
  let x := Real.exp h
  have hx : 0 < x := Real.exp_pos _
  have hx₁ : 1 ≤ x := Real.one_le_exp hh
  have hx₂ : 1 + h ≤ x := by change 1 + h ≤ Real.exp h; linarith only [Real.add_one_le_exp h]
  have hx₃ : h ≤ x := by linarith only [hx₂]
  have hsG : Real.sqrt G ≤ 1 := by simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt hG₁
  have hfour : Real.exp (4 * h) = x ^ 4 := by
    change Real.exp ((4 : ℕ) * h) = _
    rw [Real.exp_nat_mul]
  have hθ : θ = x⁻¹ := Real.exp_neg _
  rw [hθ, hfour]
  have h2 : x ^ 2 ≤ x ^ 4 := pow_le_pow_right₀ hx₁ (by decide)
  have h3 : x ^ 3 ≤ x ^ 4 := pow_le_pow_right₀ hx₁ (by decide)
  calc
    _ = Cb * (1 + h) ^ 2 * G * d +
        (2 * Cp * G * x ^ 3 * G * d + 2 * Cp * h * Real.sqrt G * x ^ 2 * G * d +
          2 * Ct * (1 + h) ^ 2 * x * G * G * d) := by
      rw [inv_pow, inv_pow, div_inv_eq_mul, div_inv_eq_mul, div_inv_eq_mul]
      ring
    _ ≤ Cb * x ^ 2 * G * d +
        (2 * Cp * 1 * x ^ 3 * G * d + 2 * Cp * x * 1 * x ^ 2 * G * d +
          2 * Ct * x ^ 2 * x * G * 1 * d) := by gcongr
    _ = Cb * x ^ 2 * G * d + (4 * Cp + 2 * Ct) * x ^ 3 * G * d := by ring
    _ ≤ Cb * x ^ 4 * G * d + (4 * Cp + 2 * Ct) * x ^ 4 * G * d := by gcongr
    _ = _ := by ring

@[expose] noncomputable def terminalTest (D U : Set Site → ℝ) (q : ℝ) (A : Set Site) : ℝ≥0∞ :=
  if D A ≤ q ∧ 2 < U A then ENNReal.ofReal (U A) else 0

theorem terminal_moment_le {L : ℕ} {s : ℝ≥0} (hs : (s : ℝ≥0∞) < criticalIntensity L)
    (D U : Set Site → ℝ) (q : ℝ) (hq : q ≤ 3 / 2) :
    volumeBiased L s (fun A => ENNReal.ofReal (D A) * terminalTest D U q A) ≤
      3 * volumeBiased L s (fun A => ENNReal.ofReal ((U A - 1) ^ 2)) := by
  rw [← volumeBiased_const_mul hs]
  unfold volumeBiased
  simp only [div_eq_mul_inv]
  apply mul_le_mul_left
  apply lintegral_mono
  intro ω
  dsimp only
  apply mul_le_mul_right
  unfold terminalTest
  split_ifs with h
  · have hu : U (cluster ω 0) ≤ 2 * (U (cluster ω 0) - 1) ^ 2 := by
      nlinarith only [h.2, sq_nonneg (U (cluster ω 0) - 2)]
    refine (mul_le_mul' (ENNReal.ofReal_le_ofReal (h.1.trans hq))
      (ENNReal.ofReal_le_ofReal hu)).trans_eq ?_
    rw [← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 3/2)]
    rw [show (3 : ℝ≥0∞) = ENNReal.ofReal (3 : ℝ) by norm_num,
      ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 3)]
    congr 1
    ring
  · simp

theorem terminal_coefficient {x y Gs Gm Δ θ : ℝ} (hx : 0 < x) (hy : 0 < y)
    (hGs : 0 < Gs) (hGm : 0 < Gm) (hΔ : 0 < Δ) (hθ : θ = y / x) (m : ℕ) :
    (ENNReal.ofReal y * ENNReal.ofReal x ^ 2)⁻¹ * ENNReal.ofReal (x * Gm) * ENNReal.ofReal Δ ^ m =
      ENNReal.ofReal (Gs * Gm * θ) * ENNReal.ofReal (Δ * Gs * y) ^ m /
        ENNReal.ofReal (y * (Gs * y) ^ (m+1)) := by
  rw [hθ, ← ENNReal.ofReal_pow hx.le, ← ENNReal.ofReal_mul hy.le,
    ← ENNReal.ofReal_inv_of_pos (mul_pos hy (pow_pos hx 2)),
    ← ENNReal.ofReal_pow hΔ.le, ← ENNReal.ofReal_pow (by positivity : 0 ≤ Δ * Gs * y),
    ← ENNReal.ofReal_mul (by positivity : 0 ≤ (y * x ^ 2)⁻¹),
    ← ENNReal.ofReal_mul (by positivity : 0 ≤ (y * x ^ 2)⁻¹ * (x * Gm)),
    ← ENNReal.ofReal_mul (by positivity : 0 ≤ Gs * Gm * (y / x)),
    ← ENNReal.ofReal_div_of_pos (by positivity : 0 < y * (Gs * y) ^ (m+1))]
  congr 1
  rw [pow_succ, mul_pow, mul_pow, mul_pow]
  field_simp [hx.ne', hy.ne', hGs.ne', pow_ne_zero _ hGs.ne', pow_ne_zero _ hy.ne']
  ring

theorem transport_second_moment {L : ℕ} {s : ℝ≥0}
    (hs : (s : ℝ≥0∞) < criticalIntensity L) (F : Finset Site → ℝ) {N h d G Gs : ℝ}
    (hN : 0 ≤ N) (hh : 0 < h) (hd : 0 < d) (hG : 0 < G) (hGs : 0 < Gs) (hGlo : G / 2 ≤ Gs)
    (hnorm : eLpNorm (fun p => finLift (fun A => F A - 1) p.1) 2 (rootedLaw L s) ≤
      ENNReal.ofReal (N * (2 * Real.sqrt d * h) / Real.sqrt Gs)) :
    let θ := Real.exp (-h)
    volumeBiased L s (finLift fun A => ENNReal.ofReal (((F A - θ) / (1 - θ) - 1) ^ 2)) ≤
      ENNReal.ofReal (8 * N ^ 2 * (1 + h) ^ 2 * d / G) := by
  intro θ
  have hθ₁ : θ < 1 := Real.exp_lt_one_iff.mpr (neg_neg_of_pos hh)
  let a := N * (2 * Real.sqrt d * h) / Real.sqrt Gs
  have ha : 0 ≤ a := by positivity
  have hnorm' : eLpNorm (fun p => finLift (fun A => (1 - θ)⁻¹ * (F A - 1)) p.1)
      2 (rootedLaw L s) ≤ ENNReal.ofReal (a / (1 - θ)) := by
    have hfun : (fun p : Set Site × Site => finLift
        (fun A => (1 - θ)⁻¹ * (F A - 1)) p.1) =
        (1 - θ)⁻¹ • fun p => finLift (fun A => F A - 1) p.1 := by
      funext p
      by_cases hf : p.1.Finite <;> simp [finLift, hf, Pi.smul_apply, smul_eq_mul]
    have hscale : 0 ≤ (1 - θ)⁻¹ := inv_nonneg.mpr (sub_nonneg.mpr hθ₁.le)
    rw [hfun, eLpNorm_const_smul, ← ofReal_norm, Real.norm_of_nonneg hscale, div_eq_inv_mul,
      ENNReal.ofReal_mul hscale]
    exact mul_le_mul_right hnorm _
  have hfun (A : Finset Site) : (F A - θ) / (1 - θ) - 1 = (1 - θ)⁻¹ * (F A - 1) := by
    rw [div_sub_one (sub_pos.mpr hθ₁).ne', div_eq_inv_mul]
    ring
  simp_rw [hfun]
  refine (shape_moment_sq hs _ _ (div_nonneg ha (sub_pos.mpr hθ₁).le) hnorm').trans ?_
  apply ENNReal.ofReal_le_ofReal
  have hrat := exp_normalization hh
  have hgdiv : Gs⁻¹ ≤ 2 / G := by
    rw [inv_eq_one_div]
    apply (div_le_div_iff₀ hGs hG).mpr
    linarith only [hGlo]
  calc
    _ = (4 * N ^ 2 * d) * (h / (1 - θ)) ^ 2 * Gs⁻¹ := by
      dsimp only [a]
      rw [show (N * (2 * Real.sqrt d * h) / Real.sqrt Gs / (1 - θ)) ^ 2 =
          (4 * N ^ 2 * (Real.sqrt d) ^ 2) * (h / (1 - θ)) ^ 2 / (Real.sqrt Gs) ^ 2 by ring,
        Real.sq_sqrt hd.le, Real.sq_sqrt hGs.le, div_eq_mul_inv]
    _ ≤ (4 * N ^ 2 * d) * (1 + h) ^ 2 * (2 / G) := by gcongr
    _ = _ := by ring

theorem bound_tagged_cost {cost : ℝ≥0∞} {r q E θ Gs Gm G : ℝ} {m : ℕ → ℝ≥0∞}
    (hr : 0 ≤ r) (hq : 0 ≤ q) (hE : 0 ≤ E) (hθ : 0 < θ)
    (hs : 0 ≤ Gs) (hm : 0 ≤ Gm) (hProd : Gs * Gm ≤ 2 * G ^ 2)
    (hgap : θ / 2 ≤ 1 - r * q) (hPeel : ∀ n, m n ≤ ENNReal.ofReal (q ^ n * E))
    (hcost : cost ≤ ENNReal.ofReal (Gs * Gm * θ) * ∑' n, ENNReal.ofReal r ^ n * m n) :
    cost ≤ ENNReal.ofReal (4 * G ^ 2 * E) := by
  refine hcost.trans ((mul_le_mul_right (series_le hr hq hE hθ hgap _ hPeel) _).trans ?_)
  rw [← ENNReal.ofReal_mul (by positivity : 0 ≤ Gs * Gm * θ)]
  apply ENNReal.ofReal_le_ofReal
  calc
    _ = (Gs * Gm) * (2 * E) := by field_simp
    _ ≤ (2 * G ^ 2) * (2 * E) := mul_le_mul_of_nonneg_right hProd (by positivity)
    _ = _ := by ring

section TerminalPaths
open Auxiliary150 (Sample atom pathContacts goodJoin partProb pathUpper
  eligible last J RootShape rootShape endSum pathTest law hitMass)
open Classical

private def tagged (g tag : Set Site → Prop) (v : Site) (A : Shape) : Prop :=
  g A.1 ∧ (v ∈ A.1 → tag A.1)

/-- Admissible earlier paths whose terminal earlier cluster passes a specified test. -/
@[expose] def terminalEvent (g tag : Set Site → Prop) (S : Finset Site) (u v : Site) :
    Set ((Bond → Bool) × (Bond → Bool)) :=
  {p |
    let live (A : Shape) := (A.1 : Set Site) ∈ clustersOff S p.1 ∧ g A.1
    let edge (A B : Shape) := live A ∧ live B ∧ ∃ x ∈ A.1, ∃ y ∈ B.1, ∃ hxy : x ≠ y,
      p.2 ⟨s(x,y), Sym2.mk_isDiag_iff.not.mpr hxy⟩ = true
    ∃ A B : Shape, u ∈ A.1 ∧ v ∈ B.1 ∧ live A ∧ live B ∧ tag B.1 ∧ Relation.ReflTransGen edge A B}

theorem terminal_loss_le (L : ℕ) (s t : ℝ≥0) (g tag : Set Site → Prop)
    (S : Finset Site) (u v : Site) :
    let ν := (percolationMeasure L s).prod (percolationMeasure L (t - s))
    ν (terminalEvent g (fun _ => True) S u v) - ν (terminalEvent g (fun A => ¬ tag A) S u v) ≤
      ν (terminalEvent g tag S u v) := by
  intro ν
  apply tsub_le_iff_right.mpr
  rw [add_comm]
  refine (measure_mono ?_).trans (measure_union_le _ _)
  rintro p ⟨A, B, hu, hv, hA, hB, -, he⟩
  by_cases h : tag B.1
  · exact Or.inr ⟨A, B, hu, hv, hA, hB, h, he⟩
  · exact Or.inl ⟨A, B, hu, hv, hA, hB, h, he⟩

private theorem tagged_event_eq (g tag : Set Site → Prop) (S : Finset Site) (u v : Site) :
    terminalEvent g tag S u v = goodJoin S (tagged g tag v) u v := by
  ext p
  constructor
  · rintro ⟨A, B, hu, hv, hA, hB, htag, he⟩
    have hg (C : Shape) (hC : p.1 ∈ atom S C ∧ g C.1) :
        p.1 ∈ atom S C ∧ tagged g tag v C :=
      ⟨hC.1, hC.2, fun hc => (Auxiliary150.atom_same_of_common hC.1 hB.1 hc hv).symm ▸ htag⟩
    refine ⟨A, B, hu, hv, hg A hA, hg B hB, Relation.ReflTransGen.mono ?_ A B he⟩
    exact fun C D h => ⟨hg C h.1, hg D h.2.1, Auxiliary150.hit_iff_contact.mp h.2.2⟩
  · rintro ⟨A, B, hu, hv, hA, hB, he⟩
    refine ⟨A, B, hu, hv, ⟨hA.1, hA.2.1⟩, ⟨hB.1, hB.2.1⟩, hB.2.2 hv,
      Relation.ReflTransGen.mono ?_ A B he⟩
    exact fun _ _ h => ⟨⟨h.1.1, h.1.2.1⟩, ⟨h.2.1.1, h.2.1.2.1⟩, Auxiliary150.hit_iff_contact.mpr h.2.2⟩

private theorem tagged_shift {g tag : Set Site → Prop}
    (hg : ∀ A z, g (shift A z).1 ↔ g A.1) (ht : ∀ A z, tag (shift A z).1 ↔ tag A.1)
    (S : Finset Site) (u v z : Site) (p : Sample) :
    (shiftConfig z p.1, shiftConfig z p.2) ∈
      goodJoin (S.map (Equiv.addRight z).toEmbedding) (tagged g tag (v + z)) (u + z) (v + z) ↔
      p ∈ goodJoin S (tagged g tag v) u v := by
  let e : Shape ≃ Shape :=
    ⟨fun A => shift A z, fun A => shift A (-z), fun A => by simp [Auxiliary77.shift_shift],
      fun A => by simp [Auxiliary77.shift_shift]⟩
  rw [Auxiliary150.good_path_iff, Auxiliary150.good_path_iff]
  apply exists_congr
  intro n
  let e' := Equiv.piCongrRight (fun _ : Fin (n+1) => e)
  rw [e'.symm.exists_congr_left]
  apply exists_congr
  intro B
  rw [Equiv.symm_symm, show e' B = e ∘ B from rfl, e.injective.of_comp_iff B]
  have hmem (A : Shape) (x : Site) : x + z ∈ (shift A z).1 ↔ x ∈ A.1 := Auxiliary77.mem_shift A.1 x z
  simp only [show (⇑e : Shape → Shape) = (fun A => shift A z) from rfl, Function.comp_apply,
    hmem, Auxiliary150.atom_shift shift (fun _ _ => rfl), pathContacts, mem_iInter,
    Auxiliary150.contact_shift shift (fun _ _ => rfl), tagged, hg, ht]

private theorem tagged_part_shift (L : ℕ) (s t : ℝ≥0) (g tag : Set Site → Prop)
    (hg : ∀ A z, g (shift A z).1 ↔ g A.1) (ht : ∀ A z, tag (shift A z).1 ↔ tag A.1)
    (A C : Shape) (u v z : Site) :
    partProb L s t true (tagged g tag (v+z)) (shift A z) (shift C z) (u+z) (v+z) =
      partProb L s t true (tagged g tag v) A C u v := by
  let e := (shiftConfig z).prodCongr (shiftConfig z)
  have hp : MeasurePreserving e (law L s t) (law L s t) :=
    (measurePreserving_shiftConfig L s z).prod (measurePreserving_shiftConfig L (t - s) z)
  have hS : (shift A z).1 ∪ (shift C z).1 = (A.1 ∪ C.1).map (Equiv.addRight z).toEmbedding := by
    simp [Auxiliary77.shift, Finset.map_union]
  simp only [partProb, ite_true, hS]
  rw [← hp.measure_preimage_emb e.measurableEmbedding]
  congr 1
  ext p
  exact tagged_shift hg ht _ u v z p

private theorem tagged_upper {n : ℕ} (L : ℕ) (s t : ℝ≥0) (g tag : Set Site → Prop)
    (A C : Shape) (u v : Site) (B : Fin (n+1) → Shape) :
    pathUpper L s t true (tagged g tag v) A C u v B ≤
      if tag (last B).1 then pathUpper L s t true (fun E => g E.1) A C u v B else 0 := by
  by_cases h : eligible true (A.1 ∪ C.1) (tagged g tag v) u v B
  · have hlast : tagged g tag v (last B) ∧ v ∈ (last B).1 := h.2.2.2.2
    have hg : eligible true (A.1 ∪ C.1) (fun E => g E.1) u v B :=
      ⟨h.1, h.2.1, h.2.2.1, fun i => (h.2.2.2.1 i).1, hlast.1.1, hlast.2⟩
    rw [pathUpper, ite_eq_left h, ite_eq_left (hlast.1.2 hlast.2), pathUpper, ite_eq_left hg]
  · rw [pathUpper, ite_eq_right h]
    exact zero_le

private theorem tagged_contract {L : ℕ} {s t : ℝ≥0} (hL : 1 ≤ L) (hst : s < t)
    (ht : (t : ℝ≥0∞) < criticalIntensity L) (g tag : Set Site → Prop)
    (α : ℝ≥0∞) (F : Set Site → ℝ≥0∞)
    (hEnd : ∀ n (B : Fin (n+1) → Shape), endSum L s t true B ≤ α * (last B).1.card * F (last B).1) :
    (∑' A : RootShape, ∑' C : Shape, (C.1.card : ℝ≥0∞) * percolationMeasure L s (atom ∅ (rootShape A)) *
      percolationMeasure L t (atom ∅ C) * ∑' u : Site, ∑' v : Site,
        J L (rootShape A) u * J L C v * partProb L s t true (tagged g tag v) (rootShape A) C u v) ≤
      α * ∑' n : ℕ, (((t-s : ℝ≥0) : ℝ≥0∞)^n) *
        rootBracket L s (fun ω A => ∑' p : cycleTuples (n + 1 + 1) ω A,
          (A.encard : ℝ≥0∞) * ((p.1 (Fin.last (n+1))).encard : ℝ≥0∞) *
            (∏ i : Fin (n+1), mergeRate L (p.1 i.castSucc) (p.1 i.succ)) *
            if pathTest true g p.1 ∧ tag (p.1 (Fin.last (n+1))) then F (p.1 (Fin.last (n+1))) else 0) := by
  let I := Σ n : ℕ, Fin (n+1) → Shape
  let f (A : RootShape) (C : Shape) (u v : Site) (p : I) :=
    (C.1.card : ℝ≥0∞) *
      if tag (last p.2).1 then pathUpper L s t true (fun E => g E.1) (rootShape A) C u v p.2 else 0
  have hs := (ENNReal.coe_le_coe.mpr hst.le).trans_lt ht
  calc
    _ ≤ ∑' A, ∑' C, ∑' u, ∑' v, ∑' p : I, f A C u v p := by
      simp only [← ENNReal.tsum_mul_left]
      refine tsum_le_tsum fun A => tsum_le_tsum fun C => tsum_le_tsum fun u => tsum_le_tsum fun v => ?_
      rw [tsum_sigma']
      have hp := (Auxiliary150.fixed_incidence L hL hst ht (tagged g tag v) true (rootShape A) C u v).trans
        (tsum_le_tsum fun _ => tsum_le_tsum fun _ => tagged_upper L s t g tag (rootShape A) C u v _)
      refine (le_of_eq (by ac_rfl)).trans ((mul_le_mul_right hp (C.1.card : ℝ≥0∞)).trans_eq ?_)
      simp only [← ENNReal.tsum_mul_left, f]
    _ = ∑' n, ∑' A, ∑' B, ∑' C, ∑' u, ∑' v, f A C u v ⟨n,B⟩ := by
      rw [show (∑' (A : RootShape) (C : Shape) (u : Site) (v : Site), ∑' p : I, f A C u v p) =
          ∑' (p : I) (A : RootShape) (C : Shape) (u : Site) (v : Site), f A C u v p from by
        rw [tsum_comm (f := fun p A => ∑' C : Shape, ∑' u : Site, ∑' v : Site, f A C u v p)]
        refine tsum_congr fun A => ?_
        rw [tsum_comm (f := fun p C => ∑' u : Site, ∑' v : Site, f A C u v p)]
        refine tsum_congr fun C => ?_
        rw [tsum_comm (f := fun p u => ∑' v : Site, f A C u v p)]
        exact tsum_congr fun u => tsum_comm]
      rw [tsum_sigma']
      exact tsum_congr fun _ => tsum_comm
    _ ≤ _ := by
      rw [← ENNReal.tsum_mul_left]
      refine tsum_le_tsum fun n => ?_
      let T (p : Fin (n+1+1) → Set Site) := if pathTest true g p ∧ tag (p (Fin.last (n+1))) then
        F (p (Fin.last (n+1))) else 0
      rw [Auxiliary150.bracket_paths hs n T]
      simp only [← ENNReal.tsum_mul_left]
      refine tsum_le_tsum fun A => tsum_le_tsum fun B => ?_
      by_cases h : tag (last B).1
      · simp only [f, h, ite_true]
        refine (Auxiliary150.row_contraction L s t true g A B α F (hEnd n B)).trans_eq ?_
        simp only [T, Auxiliary150.sets, Fin.cons_last, last, h, and_true]
        ac_rfl
      · simp only [f, h, ite_false, mul_zero, tsum_zero, zero_le]

private theorem tagged_end_sum {L : ℕ} {s t : ℝ≥0} (hL : 1 ≤ L) (hst : s < t)
    (ht : (t : ℝ≥0∞) < criticalIntensity L) {θ Gm : ℝ}
    (hθ : θ = chiReal L s / chiReal L t) (hGm : 0 < Gm)
    (hGsec : 1 - θ = ((t : ℝ) - s) * chiReal L s * Gm) (n : ℕ) (B : Fin (n+1) → Shape) :
    let U (A : Set Site) := (finLift (fun A => (seedSpatialMoment L s t 0 A).toReal) A - θ) / (1 - θ)
    endSum L s t true B ≤ ENNReal.ofReal (chiReal L t * Gm) * (last B).1.card *
      ENNReal.ofReal (U (last B).1) := by
  intro U
  let S := last B
  let e := ∫⁻ ω, ∑' C : clustersOff S.1 ω, ((C : Set Site).encard : ℝ≥0∞) *
    hitMass L s t S C ∂percolationMeasure L t
  have hs := (ENNReal.coe_le_coe.mpr hst.le).trans_lt ht
  have hy := chiReal_pos (L := L) (β := s) (by simpa using hs)
  have hx := chiReal_pos (L := L) (β := t) (by simpa using ht)
  have hδ : 0 < (t : ℝ) - s := sub_pos.mpr hst
  have hcard : 0 < (S.1.card : ℝ) := Nat.cast_pos.mpr S.2.card_pos
  have he : e < ⊤ ∧ (seedSpatialMoment L s t 0 S.1).toReal = θ + θ / S.1.card * e.toReal := by
    rw [hθ]
    have he' := Auxiliary57.scalar_exterior_formula hL hst.le ht S.1 S.2
    exact ⟨by simpa only [e, hitMass, NNReal.coe_sub hst.le] using he'.1,
      by simpa only [e, hitMass, NNReal.coe_sub hst.le] using he'.2.2⟩
  have hU : e.toReal / ((t : ℝ) - s) = (chiReal L t * Gm) * S.1.card * U S.1 := by
    dsimp only [U]
    rw [finLift_coe, he.2, add_sub_cancel_left, hGsec, hθ]
    field_simp [hδ.ne', hy.ne', hx.ne', hcard.ne', hGm.ne']
  simp only [endSum, true_implies]
  refine (Auxiliary150.terminal_good_sum L (b := s) ht B).trans_eq ?_
  change e / ((t - s : ℝ≥0) : ℝ≥0∞) = _
  rw [← ENNReal.ofReal_toReal he.1.ne, ← ENNReal.ofReal_coe_nnreal, NNReal.coe_sub hst.le,
    ← ENNReal.ofReal_div_of_pos hδ, hU, ENNReal.ofReal_mul (by positivity : 0 ≤ chiReal L t * Gm * S.1.card),
    ENNReal.ofReal_mul (mul_nonneg hx.le hGm.le), ENNReal.ofReal_natCast]

private theorem tagged_contract_prefix {n : ℕ} (g : Set Site → Prop)
    (p : Fin (n+1+1) → Set Site) :
    pathTest true g p ↔ (∀ i, 0 < i.val → i.val ≤ n → g (p i)) ∧ g (p (Fin.last (n+1))) := by
  change ((∀ i : Fin n, g (p i.castSucc.succ)) ∧ g (p (Fin.last (n+1)))) ↔ _
  apply and_congr_left
  intro _
  refine ⟨fun H i hi hu => ?_, fun H i => H i.castSucc.succ (by change 0 < i.val + 1; omega)
    (by change i.val + 1 ≤ n; omega)⟩
  let j : Fin n := ⟨i.val-1, by omega⟩
  have hj : j.castSucc.succ = i := Fin.ext (by change i.val-1+1 = i.val; omega)
  exact hj ▸ H j

theorem tagged_cost_bound {L : ℕ} {s t : ℝ≥0} (hL : 1 ≤ L) (hst : s < t)
    (ht : (t : ℝ≥0∞) < criticalIntensity L) {θ Gm : ℝ}
    (hθ : θ = chiReal L s / chiReal L t) (hGm : 0 < Gm)
    (hGsec : 1 - θ = ((t : ℝ) - s) * chiReal L s * Gm) (anchor : Shape → Site)
    (g tag : Set Site → Prop) (hg : ∀ A z, g (shift A z).1 ↔ g A.1) (htag : ∀ A z, tag (shift A z).1 ↔ tag A.1)
    (loss : Shape → Shape → Site → Site → ℝ≥0∞)
    (hloss : ∀ A C u v, loss A C u v ≤
      ((percolationMeasure L s).prod (percolationMeasure L (t-s)))
        (terminalEvent g tag (A.1 ∪ C.1) u v)) :
    let U (A : Set Site) := (finLift (fun A => (seedSpatialMoment L s t 0 A).toReal) A - θ) / (1 - θ)
    let r := ((t : ℝ) - s) * flowG L s * chiReal L s
    (∑' A : Shape, ∑' C : Shape, ENNReal.ofReal (Auxiliary77.weight L s anchor A * Auxiliary77.weight L t anchor C) *
      (∑' z : Site, weightedContact L A (shift C z) (loss A (shift C z))) /
      ENNReal.ofReal (chiReal L t * A.1.card * C.1.card)) ≤
      ENNReal.ofReal (flowG L s * Gm * θ) * ∑' m : ℕ, ENNReal.ofReal r ^ m *
        ((rootBracket L s fun ω A => ∑' p : cycleTuples (m + 1 + 1) ω A,
          (A.encard : ℝ≥0∞) * ((p.1 (Fin.last (m+1))).encard : ℝ≥0∞) *
            (∏ i : Fin (m+1), mergeRate L (p.1 i.castSucc) (p.1 i.succ)) *
            if ∀ i, 0 < i.val → i.val ≤ m → g (p.1 i) then
              (if g (p.1 (Fin.last (m+1))) ∧ tag (p.1 (Fin.last (m+1))) then
                ENNReal.ofReal (U (p.1 (Fin.last (m+1)))) else 0) else 0) /
          ENNReal.ofReal (cycleUnitT L s (m+1))) := by
  intro U r
  let P (A C : Shape) (u v : Site) := partProb L s t true (tagged g tag v) A C u v
  let K (A C : Shape) := ∑' u : Site, ∑' v : Site, J L A u * J L C v * P A C u v
  have hK (A C : Shape) (z : Site) : K (shift A z) (shift C z) = K A C := by
    unfold K
    rw [← (Equiv.addRight z).tsum_eq]
    refine tsum_congr fun u => ?_
    rw [← (Equiv.addRight z).tsum_eq]
    refine tsum_congr fun v => ?_
    change J L (shift A z) (u+z) * J L (shift C z) (v+z) * P (shift A z) (shift C z) (u+z) (v+z) = _
    dsimp only [P, J]
    rw [Auxiliary77.attach_shift, Auxiliary77.attach_shift, tagged_part_shift L s t g tag hg htag]
  have hs := (ENNReal.coe_le_coe.mpr hst.le).trans_lt ht
  have hmono (A C : Shape) : weightedContact L A C (loss A C) ≤ K A C := by
    have hl u v := hloss A C u v
    have hl' (u v : Site) : loss A C u v ≤ P A C u v := by
      simpa only [tagged_event_eq, P, partProb, ite_true] using hl u v
    exact (weightedContact_mono L A C hl').trans_eq
      (tsum_congr fun _ => tsum_congr fun _ => by dsimp only [J]; ac_rfl)
  have h0 := Auxiliary150.outer_reroot hs ht shift (fun _ _ => rfl) anchor K hK
  have hB := tagged_contract hL hst ht g tag _ (fun A => ENNReal.ofReal (U A))
    (tagged_end_sum hL hst ht hθ hGm hGsec)
  refine (tsum_le_tsum fun A => tsum_le_tsum fun C =>
    ENNReal.div_le_div (mul_le_mul_right (tsum_le_tsum fun z => hmono A (shift C z)) _) le_rfl).trans ?_
  have h0' : (∑' A : Shape, ∑' C : Shape,
    ENNReal.ofReal (Auxiliary77.weight L s anchor A * Auxiliary77.weight L t anchor C) *
      (∑' z : Site, K A (shift C z)) / ENNReal.ofReal (chiReal L t * A.1.card * C.1.card)) = _ := h0
  rw [h0']
  refine (mul_le_mul_right hB _).trans_eq ?_
  have hy := chiReal_pos (L := L) (β := s) (by simpa using hs)
  have hx := chiReal_pos (L := L) (β := t) (by simpa using ht)
  have hGs := Auxiliary49.flowG_pos_of_mean_one hs (attach_mean hL hs)
  have hχs : ENNReal.ofReal (chiReal L s) = susceptibility L s := by
    rw [chiReal_coe, ENNReal.ofReal_toReal (susceptibility_lt_top hs).ne]
  have hχt : ENNReal.ofReal (chiReal L t) = susceptibility L t := by
    rw [chiReal_coe, ENNReal.ofReal_toReal (susceptibility_lt_top ht).ne]
  have hδ : 0 < (t : ℝ) - s := sub_pos.mpr hst
  rw [← mul_assoc, ← ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_left]
  refine tsum_congr fun m => ?_
  rw [← mul_assoc, ← hχs, ← hχt, ← ENNReal.ofReal_coe_nnreal, NNReal.coe_sub hst.le,
    terminal_coefficient hx hy hGs hGm hδ hθ]
  simp only [tagged_contract_prefix, cycleUnitT, r, and_assoc, ite_and, div_eq_mul_inv]
  ac_rfl

end TerminalPaths
end Z6.Auxiliary154
