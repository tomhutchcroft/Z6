module

public import Mathlib
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.Defs.Frontier
public import Z6.Defs.Sec3
public import Z6.Defs.Sec5
public import Z6.Defs.Sec6
public import Z6.Foundations.EntryParameters
public import Z6.Foundations.RootedLaw
public import Z6.Defs.Sec7
public import Z6.Defs.Sec9
public import Z6.Defs.Sec10
public import Z6.Combinatorics.PivotalMonotone
public import Z6.External.Russo
public import Z6.Foundations.SquareDiagram
public import Z6.Defs.EntryStanding
import Z6.Assembly.FlowGFlowVBounds
import Z6.Assembly.MarkedAttachmentMeans
import Z6.Evolution.MarkedAttachmentMeansAux
import Z6.Proofs.CommonBoundaryWeightForm
import all Z6.Proofs.FourierVarianceThresholds
import Z6.Proofs.GenuineGraphLeafSumsAndTruncationAux
import Z6.Proofs.LargeContactLowFrequencyCap

/-! # Upper Dini bound for the second attachment variance -/

public section

open Classical
open MeasureTheory UnitAddTorus Filter
open scoped NNReal ENNReal Topology ComplexConjugate

namespace Z6
namespace Auxiliary2977
namespace SecondAttachmentVarianceUpperDiniBound

private abbrev Site := Fin 6 → ℤ

variable {L : ℕ} {β : ℝ≥0}

open scoped Pointwise in
private theorem covariance (L : ℕ) (β : ℝ≥0) :
    IsCovariant 0 (fun A => Complex.ofReal (finLift (centredD2 L β) A)) := by
  intro A hA z
  obtain ⟨B, rfl⟩ := hA.exists_finset_coe
  have hs : z +ᵥ (B : Set Site) = (B.image (· + z) : Set Site) := by
    rw [Finset.coe_image]
    change ((fun a : Site => z + a) '' (B : Set Site)) = _
    simp only [add_comm z]
  simp only [hs, finLift_coe]
  simp only [centredD2, Auxiliary1205.attachRate_translate]
  simp [mFourier]

private theorem sup_bound (hL : 1 ≤ L) (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (hv : |vRate L β| ≤ 1)
    (hrow : ∀ A : Finset Site, A.Nonempty → attachRate L β 2 A ≤ (flowG L β)⁻¹) :
    eLpNorm (fun p : Set Site × Site => Complex.ofReal (finLift (centredD2 L β) p.1)) ⊤
      (rootedLaw L β) ≤ ENNReal.ofReal (3 / flowG L β) := by
  obtain ⟨hG, hG1, -⟩ := flowG_flowV_bounds hL hβ
  rw [eLpNorm_exponent_top (Auxiliary257.aemeasurable_rootedLaw L β _).aestronglyMeasurable]
  apply eLpNormEssSup_le_of_ae_bound
  filter_upwards [Auxiliary257.ae_rootedLaw_finite L β] with p hp
  obtain ⟨A, hA⟩ := hp.exists_finset_coe
  have hi := (one_le_inv₀ hG).mpr hG1
  have hlo : 0 ≤ attachRate L β 2 A := by unfold attachRate; positivity
  have hup : attachRate L β 2 A ≤ (flowG L β)⁻¹ := by
    rcases A.eq_empty_or_nonempty with rfl | ha
    · simp [attachRate, hG.le]
    · exact hrow A ha
  rw [← hA, finLift_coe, Complex.norm_real, Real.norm_eq_abs, centredD2,
    (marked_attachment_means hL hβ).2.1, div_eq_mul_inv (3 : ℝ) (flowG L β)]
  exact abs_le.mpr (by constructor <;> linarith only [hlo, hup, hi, (abs_le.mp hv).1,
    (abs_le.mp hv).2])

private theorem real_sq (f : Set Site → ℝ) :
    Auxiliary265.nsq L β (fun K => (f K : ℂ)) =
      volumeBiased L β (fun K => ENNReal.ofReal (f K ^ 2)) := by
  unfold Auxiliary265.nsq
  congr 1
  funext K
  change ‖(f K : ℂ)‖ₑ ^ 2 = _
  rw [← ofReal_norm, Complex.norm_real, Real.norm_eq_abs,
    ← ENNReal.ofReal_pow (abs_nonneg _), sq_abs]

private theorem lift_sq (f : Finset Site → ℝ) :
    Auxiliary265.nsq L β (fun K => Complex.ofReal (finLift f K)) =
      volumeBiased L β (finLift fun A => ENNReal.ofReal (f A ^ 2)) := by
  rw [real_sq]
  congr 1
  funext A
  by_cases ha : A.Finite <;> simp [finLift, ha]

private theorem orthogonal (hL : 1 ≤ L) (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (hv : |vRate L β| ≤ 1) :
    clusterInner L β (fourierMark 0)
      (fun A => Complex.ofReal (finLift (centredD2 L β) A)) = 0 := by
  let D := finLift (attachRate L β 2)
  let m := volumeBiasedReal L β D
  let w := fun ω : Bond → Bool => ((cluster ω 0).encard : ℝ≥0∞).toReal
  have hm : 0 < m := by
    change 0 < volumeBiasedReal L β (finLift (attachRate L β 2))
    rw [(marked_attachment_means hL hβ).2.1]
    linarith only [(abs_le.mp hv).1]
  have hi := Auxiliary49.integrable_weight_of_volumeBiasedReal_ne_zero D hm.ne'
  have hw : (∫ ω, w ω ∂percolationMeasure L β) = chiReal L β := by
    rw [integral_toReal measurable_encard_cluster.aemeasurable
      ((ae_encard_cluster_ne_top hβ).mono fun _ h => h.lt_top), chiReal_coe]
    rfl
  have hz : (∫ ω, w ω * D (cluster ω 0) - w ω * m ∂percolationMeasure L β) = 0 := by
    have hχ : 0 < chiReal L β := chiReal_pos (by simpa using hβ)
    rw [integral_sub hi ((Auxiliary49.integrable_root_card hβ).mul_const m),
      integral_mul_const, hw]
    unfold m volumeBiasedReal
    rw [mul_div_cancel₀ _ hχ.ne', sub_self]
  have he : (fun ω => (w ω : ℂ) * (conj (fourierMark 0 (cluster ω 0)) *
        Complex.ofReal (finLift (centredD2 L β) (cluster ω 0)))) =ᵐ[percolationMeasure L β]
      fun ω => Complex.ofReal (w ω * D (cluster ω 0) - w ω * m) := by
    filter_upwards [ae_encard_cluster_ne_top hβ] with ω hω
    have hf : (cluster ω 0).Finite := Set.encard_ne_top_iff.mp (by
      intro h; apply hω; simp [h])
    have hx := mem_cluster_self ω 0
    obtain ⟨A, hA⟩ := hf.exists_finset_coe
    rw [← hA] at hx ⊢
    have ha : (A.card : ℂ) ≠ 0 := by
      exact_mod_cast (Finset.card_pos.mpr (show A.Nonempty from ⟨0, hx⟩)).ne'
    have hX : fourierMark 0 (A : Set Site) = 1 := by
      simp [fourierMark, mFourier, tsum_fintype, ha]
    unfold D
    rw [hX, finLift_coe, finLift_coe]
    simp [centredD2, m, D, mul_sub]
  rw [clusterInner, volumeBiasedComplex, integral_congr_ae he, integral_complex_ofReal, hz]
  simp

-- Apply the same Young bound to each pairing, with the real factor on the left.
private theorem young (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (f : Set Site → ℝ) (g : Set Site → ℂ)
    (hf : Auxiliary265.nsq L β (fun A => (f A : ℂ)) ≠ ⊤) (hg : Auxiliary265.nsq L β g ≠ ⊤) :
    volumeBiasedReal L β (fun A => f A * (g A).re) ≤
      (Auxiliary265.nsq L β (fun A => (f A : ℂ))).toReal / 8 + 2 * (Auxiliary265.nsq L β g).toReal := by
  let F := fun A => (f A : ℂ)
  have he : volumeBiasedReal L β (fun A => f A * (g A).re) =
      (clusterInner L β F g).re := by
    have hi := integral_re (Auxiliary265.integrable_inner hβ hf hg)
    simp only [RCLike.re_to_complex] at hi
    unfold F
    rw [volumeBiasedReal, clusterInner, volumeBiasedComplex, Complex.div_ofReal_re, ← hi]
    simp [Complex.mul_re]
  have h := Auxiliary265.norm_inner_le hβ hf hg
  rw [← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow] at h
  rw [he]
  refine ((Complex.re_le_norm _).trans h).trans ?_
  nlinarith only [Real.sq_sqrt (ENNReal.toReal_nonneg (a := Auxiliary265.nsq L β F)),
    Real.sq_sqrt (ENNReal.toReal_nonneg (a := Auxiliary265.nsq L β g)),
    sq_nonneg (Real.sqrt (Auxiliary265.nsq L β F).toReal - 4 * Real.sqrt (Auxiliary265.nsq L β g).toReal)]

private theorem dini (hL : 1 ≤ L) (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (hb : 0 < (β : ℝ)) {f : ℝ → ℝ} {R : ℝ}
    (hf : ContDiffOn ℝ 1 f {b : ℝ | 0 ≤ b ∧ ENNReal.ofReal b < criticalIntensity L})
    (h : timeDeriv L f β + f β ≤ R) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ b in 𝓝[>] (β : ℝ),
      (f b - f β) / (flowTime L b - flowTime L β) + 1 * f β ≤ R + ε := by
  have hc : ENNReal.ofReal (β : ℝ) < criticalIntensity L := by simpa using hβ
  have hn : {b : ℝ | 0 ≤ b ∧ ENNReal.ofReal b < criticalIntensity L} ∈ 𝓝 (β : ℝ) :=
    inter_mem (Ici_mem_nhds hb)
      ((ENNReal.continuous_ofReal.tendsto _).eventually (gt_mem_nhds hc))
  have df : DifferentiableWithinAt ℝ f (Set.Ici 0) β :=
    ((hf.differentiableOn one_ne_zero _ ⟨hb.le, hc⟩).differentiableAt hn).differentiableWithinAt
  have ht : derivWithin (flowTime L) (Set.Ici 0) β ≠ 0 := by
    rw [derivWithin_flowTime hb.le hc]
    exact (mul_pos (flowG_flowV_bounds hL hβ).1 (chiReal_pos hc)).ne'
  have dt := differentiableWithinAt_of_derivWithin_ne_zero ht
  have hr {g : ℝ → ℝ} (hg : DifferentiableWithinAt ℝ g (Set.Ici 0) β) :
      Tendsto (slope g β) (𝓝[>] (β : ℝ)) (𝓝 (derivWithin g (Set.Ici 0) β)) :=
    (hasDerivWithinAt_iff_tendsto_slope.mp hg.hasDerivWithinAt).mono_left
      (nhdsWithin_mono _ fun _ hy => ⟨hb.le.trans hy.le, hy.ne'⟩)
  have hq : Tendsto (fun b => (f b - f β) / (flowTime L b - flowTime L β))
      (𝓝[>] (β : ℝ)) (𝓝 (timeDeriv L f β)) := by
    refine ((hr df).div (hr dt) ht).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with b (hb' : (β : ℝ) < b)
    rw [Pi.div_apply, slope_def_field, slope_def_field, div_div_div_cancel_right₀ (sub_ne_zero.mpr hb'.ne')]
  intro ε hε
  simp only [one_mul]
  exact ((hq.add_const (f β)).eventually (gt_mem_nhds (h.trans_lt
    (lt_add_of_pos_right R hε)))).mono fun _ hy => le_of_lt hy

-- The three applications of Young cost 3/4 of b and 14 times the
-- squared norm of the contact image. Choose τ = 1/100.
private theorem absorb {D b a t w x y z r g v A B W R P : ℝ}
    (hb : 0 ≤ b) (ha : 0 ≤ a) (hw : 0 ≤ w)
    (hrates : |g| + |v| ≤ 1 / 10)
    (hx : x ≤ b / 8 + 2 * a) (hy : y ≤ b / 8 + 2 * t) (hz : z ≤ w / 8 + 2 * t)
    (ha' : a ≤ A * P) (ht : t ≤ 1 / 100 * b + B * P) (hw' : w ≤ W * P)
    (hr : r ≤ R * P)
    (hD : D + (3 + 2 * g + 2 * v) * b ≤ 2 * (1 + v / 3) * x + 3 * y + 4 * z + r) :
    D + b ≤ (6 * A + 14 * B + W + R) * P := by
  have hv : |v| ≤ 1 / 10 := by linarith only [hrates, abs_nonneg g]
  have hcoef : 2 * (1 + v / 3) ∈ Set.Icc (0 : ℝ) 3 :=
    ⟨by linarith only [(abs_le.mp hv).1], by linarith only [(abs_le.mp hv).2]⟩
  have hfirst := mul_le_mul_of_nonneg_left hx hcoef.1
  have hsecond := mul_le_mul_of_nonneg_right hcoef.2 (show 0 ≤ b / 8 + 2 * a by positivity)
  have hdamp : 2 ≤ 3 + 2 * g + 2 * v := by
    linarith only [hrates, neg_le_abs g, neg_le_abs v]
  linarith only [hD, hfirst, hsecond, hy, hz, ha', ht, hw', hr, hw, hb,
    mul_le_mul_of_nonneg_right hdamp hb]

private theorem reduce_power {d e k C : ℝ} {a : ℝ≥0∞}
    (hd : 0 < d) (hd' : d ≤ 1) (hC : 0 < C) (he : k ≤ e)
    (ha : a ≤ ENNReal.ofReal (C * d ^ e)) :
    a.toReal ≤ C * d ^ k := by
  have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top ha
  rw [ENNReal.toReal_ofReal (by positivity)] at h
  exact h.trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_ge hd hd' he) hC.le)

private theorem contact_sq {b t : ℝ≥0∞} {B d k : ℝ}
    (hd : 0 < d) (hd' : d ≤ 1) (hB : 0 < B) (hk : k ≤ 1 + 1 / 40)
    (hb : b ≠ ⊤)
    (ht : t ≤ ENNReal.ofReal (1 / 100) * b + ENNReal.ofReal (B * d ^ (1 + 1 / 40 : ℝ))) :
    t ≠ ⊤ ∧ t.toReal ≤ 1 / 100 * b.toReal + B * d ^ k := by
  have h₁ := ENNReal.mul_ne_top (ENNReal.ofReal_ne_top (r := 1 / 100)) hb
  have h₂ := ENNReal.add_ne_top.mpr ⟨h₁, ENNReal.ofReal_ne_top
    (r := B * d ^ (1 + 1 / 40 : ℝ))⟩
  refine ⟨ne_top_of_le_ne_top h₂ ht, ?_⟩
  have h := ENNReal.toReal_mono h₂ ht
  rw [ENNReal.toReal_add h₁ ENNReal.ofReal_ne_top, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 1 / 100)] at h
  exact h.trans (add_le_add le_rfl (reduce_power hd hd' hB hk le_rfl))

private theorem damped (hL : 1 ≤ L) (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    {A B W R : ℝ} (hA : 0 < A) (hB : 0 < B) (hW : 0 < W) (hR : 0 < R)
    {d : ℝ} (hd : 0 < d) (hd' : d ≤ 1)
    (hrates : |gRate L β| + |vRate L β| ≤ 1 / 10)
    {D : ℝ} {r : ℝ≥0∞} (hb : eta2 L β ≠ ⊤) :
    let ca : ℝ := ((1 / 250 : ℝ) / 8) / 4
    let n₁ := finLift (fun F => attachRate L β 1 F - 1)
    let n₂ := finLift (centredD2 L β)
    let Z := normalizedVolume L β
    let T := contactOperator L β (fun F => (n₂ F : ℂ))
    eta1 L β ≤ ENNReal.ofReal (A * d ^ (1 + ca)) →
    Auxiliary265.nsq L β T ≤ ENNReal.ofReal (1 / 100) * eta2 L β +
      ENNReal.ofReal (B * d ^ (1 + 1 / 40 : ℝ)) →
    volumeBiased L β (fun F => ENNReal.ofReal (Z F ^ 2 * n₁ F ^ 2)) ≤
      ENNReal.ofReal (W * d ^ (1 + ca / 2)) →
    r ≤ ENNReal.ofReal (R * d ^ (1 + ca)) →
    D + (3 + 2 * gRate L β + 2 * vRate L β) * (eta2 L β).toReal ≤
      2 * (1 + vRate L β / 3) * volumeBiasedReal L β (fun F => n₂ F * n₁ F) +
        3 * volumeBiasedReal L β (fun F => n₂ F * (T F).re) +
        4 * volumeBiasedReal L β (fun F => (T F).re * (Z F * n₁ F)) + r.toReal →
    D + (eta2 L β).toReal ≤ (6 * A + 14 * B + W + R) * d ^ (1 + ca / 2) := by
  intro ca n₁ n₂ Z T ha ht hw hr hD
  let N₁ := fun F => (n₁ F : ℂ)
  let N₂ := fun F => (n₂ F : ℂ)
  let U := fun F => ((Z F * n₁ F : ℝ) : ℂ)
  have e₁ : Auxiliary265.nsq L β N₁ = eta1 L β := by
    rw [eta1, (marked_attachment_means hL hβ).2.2]
    exact lift_sq _
  have e₂ : Auxiliary265.nsq L β N₂ = eta2 L β := lift_sq _
  have eu : Auxiliary265.nsq L β U =
      volumeBiased L β (fun F => ENNReal.ofReal (Z F ^ 2 * n₁ F ^ 2)) := by
    unfold U
    rw [real_sq]
    simp only [mul_pow]
  rw [← eu] at hw
  have hpow : 1 + ca / 2 ≤ 1 + ca := by norm_num [ca]
  obtain ⟨htf, ht'⟩ := contact_sq hd hd' hB
    (show 1 + ca / 2 ≤ 1 + 1 / 40 by norm_num [ca]) hb ht
  have hf₁ : Auxiliary265.nsq L β N₁ ≠ ⊤ := e₁ ▸ ne_top_of_le_ne_top ENNReal.ofReal_ne_top ha
  have hf₂ : Auxiliary265.nsq L β N₂ ≠ ⊤ := e₂ ▸ hb
  have hx := young hβ n₂ N₁ hf₂ hf₁
  have hy := young hβ n₂ T hf₂ htf
  have hz := young hβ (fun F => Z F * n₁ F) T (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hw) htf
  change volumeBiasedReal L β (fun F => n₂ F * n₁ F) ≤
    (Auxiliary265.nsq L β N₂).toReal / 8 + 2 * (Auxiliary265.nsq L β N₁).toReal at hx
  rw [e₁, e₂] at hx
  change volumeBiasedReal L β (fun F => n₂ F * (T F).re) ≤
    (Auxiliary265.nsq L β N₂).toReal / 8 + 2 * (Auxiliary265.nsq L β T).toReal at hy
  rw [e₂] at hy
  simp only [mul_comm (Z _ * n₁ _) _] at hz
  exact absorb ENNReal.toReal_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg hrates
    hx hy hz (reduce_power hd hd' hA hpow ha) ht' (reduce_power hd hd' hW le_rfl hw)
    (reduce_power hd hd' hR hpow hr) hD

end SecondAttachmentVarianceUpperDiniBound
end Auxiliary2977

open Auxiliary2977.SecondAttachmentVarianceUpperDiniBound in
/-- D⁺ uses the same right difference quotient as for the active supremum. -/
theorem second_attachment_variance_upper_dini_bound_of_inputs
    (h_second_attachment_variance_deletion_inequality : ∀ (δ M c₀ : ℝ) (K K' : ℕ → ℝ)
        (_hc₀ : 0 < c₀) (_hc₀₁ : c₀ ≤ 1) (_hδ : δ ≤ 1e-8),
        ∃ L₀ : ℕ,
          ∀ L : ℕ, L₀ ≤ L → ∀ T : ℝ, EntryHistory L δ M c₀ K K' T →
            ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
              entryS0 L ≤ flowTime L β → flowTime L β ≤ T →
              let Site := Fin 6 → ℤ
              let G := flowG L β
              let χ := chiReal L β
              let E (f : Set Site → Set Site → ℝ≥0∞) : ℝ≥0∞ :=
                rootBracket L β (fun ω A =>
                  ∑' C : {C : Set Site // C ∈ clusters ω ∧ C ≠ A},
                    (A.encard : ℝ≥0∞) * ((C : Set Site).encard : ℝ≥0∞) * mergeRate L A C * f A C) /
                  ENNReal.ofReal (G * χ ^ 2)
              let Y (A C : Set Site) := mergeRate L A C / ENNReal.ofReal (G * χ)
              let ratio (A C : Set Site) := (A.encard : ℝ≥0∞) / (C.encard : ℝ≥0∞)
              let ell (m : ℕ) (A C : Finset Site) :=
                ∑' x : Site, ENNReal.ofReal (attachWeight L A x) *
                  (offMoment L β A m x - offMoment L β (A ∪ C) m x)
              let loss (m : ℕ) (A C : Set Site) := finLift (fun A' => finLift (fun C' =>
                ell m A' C' / ENNReal.ofReal (G * (volumeMoment L β m).toReal * A'.card)) C) A
              let n₂ := finLift (centredD2 L β)
              let Z := normalizedVolume L β
              let near₂ := E (fun A C => ENNReal.ofReal (Z C * |n₂ A|) * Y A C)
              let far₂ := E (fun A C => ENNReal.ofReal |n₂ C| * loss 2 A C)
              let far₁ := E (fun A C => ENNReal.ofReal (Z A * |n₂ C|) * loss 1 A C)
              let sq₂ := E (fun A C => ratio A C * loss 2 A C ^ 2)
              let rem₂ := 2 * near₂ + 4 * far₂ + 4 * far₁ + 2 * sq₂
              let n₁ := finLift (fun A => attachRate L β 1 A - 1)
              let Tn₂ := fun A => (contactOperator L β (fun C => (n₂ C : ℂ)) A).re
              let cross₁ := fun A => n₂ A * n₁ A
              let quad := fun A => n₂ A * Tn₂ A
              let cross₂ := fun A => Tn₂ A * (Z A * n₁ A)
              let eta := fun b : ℝ => (eta2 L b.toNNReal).toReal
              ContDiffOn ℝ 1 eta {b : ℝ | 0 ≤ b ∧ ENNReal.ofReal b < criticalIntensity L} ∧
              eta2 L β < ⊤ ∧ rem₂ < ⊤ ∧
              (∀ f ∈ ({cross₁, quad, cross₂} : Set (Set Site → ℝ)),
                Integrable (fun ω => ((cluster ω 0).encard : ℝ≥0∞).toReal * f (cluster ω 0))
                  (percolationMeasure L β)) ∧
              timeDeriv L eta β + (3 + 2 * gRate L β + 2 * vRate L β) * eta β ≤
                2 * (1 + vRate L β / 3) * volumeBiasedReal L β cross₁ +
                  3 * volumeBiasedReal L β quad + 4 * volumeBiasedReal L β cross₂ + rem₂.toReal)
    (h_centered_contact_contraction : ∀ (τ C₀ : ℝ) (_hτ : 0 < τ) (_hC₀ : 0 < C₀) (Cb CopAbs : ℝ)
        (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (_hδ : δ ≤ 1e-8)
        (_hc₀ : 0 < c₀) (_hc₀₁ : c₀ ≤ 1) (rowLoss rowDecay rowWindow rowPower rowWidth : ℝ),
        ∃ τe₀ > (0 : ℝ), ∀ τe : ℝ, 0 < τe → τe ≤ τe₀ →
        ∀ (Klook : ℝ) (profileOrder rowContactOrder rowMomentOrder rowTailOrder : ℕ)
          (Re ae rowRadius rowThreshold rowCut CI Cweak Cop Cprofile Cmark : ℝ) (Cform : ℕ → ℝ)
          (rowCutConst rowPairConst rowTailConst rowPivotalConst rowSourceConst rowTraceConst
            rowSplitConst rowEnvelopeConst : ℝ),
        ∃ C : ℝ, 0 < C ∧ ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → ∀ T : ℝ,
          EntryStanding L δ M c₀ K K' T
          Cb CopAbs Klook profileOrder Cop Cprofile Cmark Cform CI Cweak τe Re ae
          rowLoss rowDecay rowWindow rowPower rowWidth rowContactOrder rowMomentOrder rowTailOrder
          rowRadius rowThreshold rowCut rowCutConst rowPairConst rowTailConst rowPivotalConst
          rowSourceConst rowTraceConst rowSplitConst rowEnvelopeConst →
          ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L → entryS0 L ≤ flowTime L β →
            flowTime L β ≤ T →
            let d := flowLambda L β
            ∀ θ : UnitAddTorus (Fin 6),
            ∀ N : Set (Fin 6 → ℤ) → ℂ,
              IsCovariant θ N →
              eLpNorm (fun p : Set (Fin 6 → ℤ) × (Fin 6 → ℤ) => N p.1) ⊤
                (rootedLaw L β) ≤ ENNReal.ofReal (C₀ / flowG L β) →
              clusterInner L β (fourierMark θ) N = 0 →
              let A := volumeBiased L β (fun B => (‖N B‖₊ : ℝ≥0∞) ^ 2)
              A ≤ ENNReal.ofReal d →
              volumeBiased L β (fun B => (‖contactOperator L β N B‖₊ : ℝ≥0∞) ^ 2) ≤
                ENNReal.ofReal τ * A + ENNReal.ofReal (C * d ^ (1 + 1/40 : ℝ)))
    (h_attachment_row_marginal_and_loss_bounds :
        ∃ C : ℝ, 0 < C ∧ ∀ (δ M c₀ : ℝ) (K K' : ℕ → ℝ), δ ≤ 1e-8 → 0 < c₀ → c₀ ≤ 1 →
        ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → ∀ T : ℝ,
          EntryHistory L δ M c₀ K K' T →
          ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L → entryS0 L ≤ flowTime L β →
            flowTime L β ≤ T →
            let G := flowG L β
            let χ := chiReal L β
            let pair (F : Set (Fin 6 → ℤ) → Set (Fin 6 → ℤ) → ℝ≥0∞) : ℝ≥0∞ :=
              rootBracket L β (fun ω A =>
                ∑' C : {C : Set (Fin 6 → ℤ) // C ∈ clusters ω ∧ C ≠ A},
                  (A.encard : ℝ≥0∞) * ((C : Set (Fin 6 → ℤ)).encard : ℝ≥0∞) *
                    mergeRate L A C * F A C) / ENNReal.ofReal (G * χ ^ 2)
            (∀ A : Finset (Fin 6 → ℤ), A.Nonempty →
              attachmentRow L β (fun _ _ => 1) A = ENNReal.ofReal (attachRate L β 1 A)) ∧
            (∀ f : Set (Fin 6 → ℤ) → Set (Fin 6 → ℤ) → ℝ≥0∞,
              volumeBiased L β (attachmentRow L β f) = pair f) ∧
            ∀ (A B : Finset (Fin 6 → ℤ)) (m : ℕ), A.Nonempty → Disjoint A B → m = 1 ∨ m = 2 →
              attachRate L β m A ≤ G⁻¹ ∧ 0 ≤ contactLoss L β m A B ∧ contactLoss L β m A B ≤ C / G)
    (h_weighted_first_attachment_variance_bound : ∀ (p : ℕ) (Cb CopAbs : ℝ)
        (δ M c₀ Ce : ℝ) (K K' : ℕ → ℝ) (_hc₀ : 0 < c₀) (_hc₀₁ : c₀ ≤ 1)
        (_hδ : δ ≤ 1e-8) (rowLoss rowDecay rowWindow rowPower rowWidth : ℝ),
        ∃ τe₀ > (0 : ℝ), ∀ τe : ℝ, 0 < τe → τe ≤ τe₀ →
        ∀ (Klook : ℝ) (profileOrder rowContactOrder rowMomentOrder rowTailOrder : ℕ)
          (Re ae rowRadius rowThreshold rowCut CI Cweak Cop Cprofile Cmark : ℝ) (Cform : ℕ → ℝ)
          (rowCutConst rowPairConst rowTailConst rowPivotalConst rowSourceConst rowTraceConst
            rowSplitConst rowEnvelopeConst : ℝ),
        let ca : ℝ := ((1 / 250 : ℝ) / 8) / 4
        2 * (1 + ca + 2 * (2 / 7 + 8 * δ)) / ca ≤ (p : ℝ) →
        ∃ C₁ > (0 : ℝ), ∃ C₂ > (0 : ℝ), ∃ L₀ : ℕ,
          ∀ L : ℕ, L₀ ≤ L → ∀ T : ℝ, EntryStanding L δ M c₀ K K' T
          Cb CopAbs Klook profileOrder Cop Cprofile Cmark Cform CI Cweak τe Re ae
          rowLoss rowDecay rowWindow rowPower rowWidth rowContactOrder rowMomentOrder rowTailOrder
          rowRadius rowThreshold rowCut rowCutConst rowPairConst rowTailConst rowPivotalConst
          rowSourceConst rowTraceConst rowSplitConst rowEnvelopeConst →
            EntryStrictVariance Ce L →
            ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
              entryS0 L ≤ flowTime L β → flowTime L β ≤ T →
              let lam := flowLambda L β
              let ca : ℝ := ((1 / 250 : ℝ) / 8) / 4
              let θ : ℝ := (2 / 7 + 8 * δ)
              let n₁ := finLift (fun A => attachRate L β 1 A - 1)
              let moment := volumeBiased L β (fun A =>
                ENNReal.ofReal ((normalizedVolume L β A) ^ 2 * n₁ A ^ 2))
              let holder := C₁ * flowG L β ^ (-(2 / (p : ℝ))) *
                (eta1 L β).toReal ^ (1 - 1 / (p : ℝ))
              let power := C₂ * lam ^ (1 + ca - (1 + ca + 2 * θ) / (p : ℝ))
              moment ≤ ENNReal.ofReal holder ∧ holder ≤ power ∧ power ≤ C₂ * lam ^ (1 + ca / 2))
    (h_integrated_active_variance_bound : ∀ (Cb CopAbs : ℝ) (δ M c₀ Ce : ℝ) (K K' : ℕ → ℝ)
        (_hc₀ : 0 < c₀) (_hc₀₁ : c₀ ≤ 1) (_hδ : δ ≤ 1e-8)
        (rowLoss rowDecay rowWindow rowPower rowWidth : ℝ),
        ∃ τe₀ > (0 : ℝ), ∀ τe : ℝ, 0 < τe → τe ≤ τe₀ →
        ∀ (Klook : ℝ) (profileOrder rowContactOrder rowMomentOrder rowTailOrder : ℕ)
          (Re ae rowRadius rowThreshold rowCut CI Cweak Cop Cprofile Cmark : ℝ) (Cform : ℕ → ℝ)
          (rowCutConst rowPairConst rowTailConst rowPivotalConst rowSourceConst rowTraceConst
            rowSplitConst rowEnvelopeConst : ℝ),
        ∃ K₀ > (0 : ℝ), ∃ C > (0 : ℝ), ∃ L₀ : ℕ,
          ∀ L : ℕ, L₀ ≤ L → ∀ T : ℝ, EntryStanding L δ M c₀ K K' T
          Cb CopAbs Klook profileOrder Cop Cprofile Cmark Cform CI Cweak τe Re ae
          rowLoss rowDecay rowWindow rowPower rowWidth rowContactOrder rowMomentOrder rowTailOrder
          rowRadius rowThreshold rowCut rowCutConst rowPairConst rowTailConst rowPivotalConst
          rowSourceConst rowTraceConst rowSplitConst rowEnvelopeConst →
            EntryStrictVariance Ce L →
            ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
              entryS0 L ≤ flowTime L β → flowTime L β ≤ T →
              let lam := flowLambda L β
              let ca : ℝ := ((1 / 250 : ℝ) / 8) / 4
              let a (b : ℝ) :=
                ⨆ θ : UnitAddTorus (Fin 6),
                  max ((markVariance L b.toNNReal θ).toReal - K₀ * flowLambda L b ^ 2) 0
              (∀ θ : UnitAddTorus (Fin 6), phi L β θ < lam ^ 2 →
                markVariance L β θ ≤ ENNReal.ofReal ((K₀ / 2) * lam ^ 2)) ∧
              a β ≤ C * lam ^ (1 + ca) ∧
              eta1 L β + (⨆ θ : UnitAddTorus (Fin 6), markVariance L β θ) ≤
                ENNReal.ofReal (C * lam ^ (1 + ca)))
    (h_pair_forcing_controls_variance_deletion_terms : ∀ (Cb CopAbs : ℝ) (δ M c₀ : ℝ)
        (K K' : ℕ → ℝ) (_hc₀ : 0 < c₀) (_hc₀₁ : c₀ ≤ 1) (_hδ : δ ≤ 1e-8)
        (rowLoss rowDecay rowWindow rowPower rowWidth : ℝ),
        ∃ τe₀ > (0 : ℝ), ∀ τe : ℝ, 0 < τe → τe ≤ τe₀ →
        ∀ (Klook : ℝ) (profileOrder rowContactOrder rowMomentOrder rowTailOrder : ℕ)
          (Re ae rowRadius rowThreshold rowCut CI Cweak Cop Cprofile Cmark : ℝ) (Cform : ℕ → ℝ)
          (rowCutConst rowPairConst rowTailConst rowPivotalConst rowSourceConst rowTraceConst
            rowSplitConst rowEnvelopeConst : ℝ),
        ∃ C > (0 : ℝ), ∃ L₀ : ℕ,
          ∀ L : ℕ, L₀ ≤ L → ∀ T : ℝ, EntryStanding L δ M c₀ K K' T
          Cb CopAbs Klook profileOrder Cop Cprofile Cmark Cform CI Cweak τe Re ae
          rowLoss rowDecay rowWindow rowPower rowWidth rowContactOrder rowMomentOrder rowTailOrder
          rowRadius rowThreshold rowCut rowCutConst rowPairConst rowTailConst rowPivotalConst
          rowSourceConst rowTraceConst rowSplitConst rowEnvelopeConst →
            ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
              entryS0 L ≤ flowTime L β → flowTime L β ≤ T →
              let Site := Fin 6 → ℤ
              let G := flowG L β
              let χ := chiReal L β
              let lam := flowLambda L β
              let E (f : Set Site → Set Site → ℝ≥0∞) : ℝ≥0∞ :=
                rootBracket L β (fun ω A =>
                  ∑' C : {C : Set Site // C ∈ clusters ω ∧ C ≠ A},
                    (A.encard : ℝ≥0∞) * ((C : Set Site).encard : ℝ≥0∞) * mergeRate L A C * f A C) /
                  ENNReal.ofReal (G * χ ^ 2)
              let Y (A C : Set Site) := mergeRate L A C / ENNReal.ofReal (G * χ)
              let ratio (A C : Set Site) := (A.encard : ℝ≥0∞) / (C.encard : ℝ≥0∞)
              let ell (m : ℕ) (A C : Finset Site) :=
                ∑' x : Site, ENNReal.ofReal (attachWeight L A x) *
                  (offMoment L β A m x - offMoment L β (A ∪ C) m x)
              let loss (m : ℕ) (A C : Set Site) := finLift (fun A' => finLift (fun C' =>
                ell m A' C' / ENNReal.ofReal (G * (volumeMoment L β m).toReal * A'.card)) C) A
              let n₂ := finLift (centredD2 L β)
              let Z := normalizedVolume L β
              let near₂ := E (fun A C => ENNReal.ofReal (Z C * |n₂ A|) * Y A C)
              let far₂ := E (fun A C => ENNReal.ofReal |n₂ C| * loss 2 A C)
              let far₁ := E (fun A C => ENNReal.ofReal (Z A * |n₂ C|) * loss 1 A C)
              let sq₂ := E (fun A C => ratio A C * loss 2 A C ^ 2)
              let rem₂ := 2 * near₂ + 4 * far₂ + 4 * far₁ + 2 * sq₂
              let ca : ℝ := ((1 / 250 : ℝ) / 8) / 4
              rem₂ ≤ ENNReal.ofReal (C * lam ^ (1 + ca)) ∧
              ∀ θ : UnitAddTorus (Fin 6), lam ^ 2 ≤ phi L β θ →
                let N := markResidual L β θ
                let far := E (fun A C => ‖N C‖ₑ * loss 1 A C)
                let near := E (fun A C => ‖N A‖ₑ * Y A C)
                let sq := E (fun A C => ratio A C * loss 1 A C ^ 2)
                let remK := 4 * far + 2 * near + 2 * sq
                remK ≤ ENNReal.ofReal (C * lam ^ (1 + ca)))
    (h_stopped_scale_window : ∀ (W a : ℝ) (_hW : 0 ≤ W) (_ha : 0 < a)
        (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (_hc₀ : 0 < c₀) (_hc₀1 : c₀ ≤ 1),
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
          nχ⁻¹ + ((rangeCount L : ℝ) * flowG L β * chiReal L β)⁻¹ ≤ Ca * flowLambda L β ^ a)) :
    ∃ d > (0 : ℝ),
    ∀ (δ M c₀ Ce : ℝ) (K K' : ℕ → ℝ),
      0 < c₀ → c₀ ≤ 1 → δ ≤ 1e-8 →
    ∀ (Cb CopAbs rowLoss rowDecay rowWindow rowPower rowWidth : ℝ),
    ∃ τe₀ > (0 : ℝ), ∀ τe : ℝ, 0 < τe → τe ≤ τe₀ →
    ∀ (Klook : ℝ) (profileOrder rowContactOrder rowMomentOrder rowTailOrder : ℕ)
      (Re ae rowRadius rowThreshold rowCut CI Cweak Cop Cprofile Cmark : ℝ) (Cform : ℕ → ℝ)
      (rowCutConst rowPairConst rowTailConst rowPivotalConst rowSourceConst rowTraceConst
        rowSplitConst rowEnvelopeConst : ℝ),
    ∃ C > (0 : ℝ), ∃ L₀ : ℕ,
      ∀ L : ℕ, L₀ ≤ L → ∀ T : ℝ, EntryStanding L δ M c₀ K K' T
          Cb CopAbs Klook profileOrder Cop Cprofile Cmark Cform CI Cweak τe Re ae
          rowLoss rowDecay rowWindow rowPower rowWidth rowContactOrder rowMomentOrder rowTailOrder
          rowRadius rowThreshold rowCut rowCutConst rowPairConst rowTailConst rowPivotalConst
          rowSourceConst rowTraceConst rowSplitConst rowEnvelopeConst →
        EntryStrictVariance Ce L →
        ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
          entryS0 L ≤ flowTime L β → flowTime L β ≤ T →
          let lam := flowLambda L β
          let ca : ℝ := ((1 / 250 : ℝ) / 8) / 4
          let eta := fun b : ℝ => (eta2 L b.toNNReal).toReal
          ∀ ε : ℝ, 0 < ε → ∀ᶠ b in 𝓝[>] (β : ℝ),
            (eta b - eta β) / (flowTime L b - flowTime L β) + d * eta β ≤
              C * lam ^ (1 + ca / 2) + ε := by
  refine ⟨1, one_pos, ?_⟩
  intro δ M c₀ Ce K K' hc₀ hc₀₁ hδ Cb CopAbs rowLoss rowDecay rowWindow rowPower rowWidth
  obtain ⟨L₁, hdel⟩ :=
    h_second_attachment_variance_deletion_inequality δ M c₀ K K' hc₀ hc₀₁ hδ
  obtain ⟨τ₁, hτ₁, hcontr⟩ := h_centered_contact_contraction
    (1 / 100) 3 (by norm_num) (by norm_num) Cb CopAbs δ M c₀ K K' hδ hc₀ hc₀₁
    rowLoss rowDecay rowWindow rowPower rowWidth
  obtain ⟨_, -, hrows⟩ := h_attachment_row_marginal_and_loss_bounds
  obtain ⟨L₃, hrow⟩ := hrows δ M c₀ K K' hδ hc₀ hc₀₁
  let c : ℝ := ((1 / 250 : ℝ) / 8) / 4
  obtain ⟨p, hp⟩ := exists_nat_ge (2 * (1 + c + 2 * (2 / 7 + 8 * δ)) / c)
  obtain ⟨τ₂, hτ₂, hweighted⟩ :=
    h_weighted_first_attachment_variance_bound p Cb CopAbs δ M c₀ Ce K K' hc₀ hc₀₁ hδ
      rowLoss rowDecay rowWindow rowPower rowWidth
  obtain ⟨τ₃, hτ₃, hactive⟩ :=
    h_integrated_active_variance_bound Cb CopAbs δ M c₀ Ce K K' hc₀ hc₀₁ hδ
      rowLoss rowDecay rowWindow rowPower rowWidth
  obtain ⟨τ₄, hτ₄, hpair⟩ :=
    h_pair_forcing_controls_variance_deletion_terms Cb CopAbs δ M c₀ K K' hc₀ hc₀₁ hδ
      rowLoss rowDecay rowWindow rowPower rowWidth
  obtain ⟨_, -, _, -, _, -, _, -, L₇, hwin⟩ :=
    h_stopped_scale_window 0 1 le_rfl one_pos δ M c₀ K K' hc₀ hc₀₁
  obtain ⟨n, hn, hsmall⟩ := Auxiliary265.exists_entryJ_small c₀ (1 / 100) (by norm_num)
  refine ⟨min (min τ₁ τ₂) (min τ₃ τ₄), lt_min (lt_min hτ₁ hτ₂) (lt_min hτ₃ hτ₄), ?_⟩
  intro τe hτe hτe'
  have e₁ : τe ≤ τ₁ := hτe'.trans ((min_le_left _ _).trans (min_le_left _ _))
  have e₂ : τe ≤ τ₂ := hτe'.trans ((min_le_left _ _).trans (min_le_right _ _))
  have e₃ : τe ≤ τ₃ := hτe'.trans ((min_le_right _ _).trans (min_le_left _ _))
  have e₄ : τe ≤ τ₄ := hτe'.trans ((min_le_right _ _).trans (min_le_right _ _))
  intro Klook profileOrder rowContactOrder rowMomentOrder rowTailOrder Re ae rowRadius rowThreshold rowCut CI Cweak Cop Cprofile Cmark Cform rowCutConst rowPairConst rowTailConst rowPivotalConst rowSourceConst rowTraceConst rowSplitConst rowEnvelopeConst
  obtain ⟨B, hB, L₂, hcontr⟩ := hcontr τe hτe e₁ Klook profileOrder rowContactOrder rowMomentOrder rowTailOrder Re ae rowRadius rowThreshold rowCut CI Cweak Cop Cprofile Cmark Cform rowCutConst rowPairConst rowTailConst rowPivotalConst rowSourceConst rowTraceConst rowSplitConst rowEnvelopeConst
  obtain ⟨C₁, -, C₂, hC₂, L₄, hweighted⟩ := hweighted τe hτe e₂ Klook profileOrder rowContactOrder rowMomentOrder rowTailOrder Re ae rowRadius rowThreshold rowCut CI Cweak Cop Cprofile Cmark Cform rowCutConst rowPairConst rowTailConst rowPivotalConst rowSourceConst rowTraceConst rowSplitConst rowEnvelopeConst hp
  obtain ⟨K₀, -, A, hA, L₅, hactive⟩ := hactive τe hτe e₃ Klook profileOrder rowContactOrder rowMomentOrder rowTailOrder Re ae rowRadius rowThreshold rowCut CI Cweak Cop Cprofile Cmark Cform rowCutConst rowPairConst rowTailConst rowPivotalConst rowSourceConst rowTraceConst rowSplitConst rowEnvelopeConst
  obtain ⟨R, hR, L₆, hpair⟩ := hpair τe hτe e₄ Klook profileOrder rowContactOrder rowMomentOrder rowTailOrder Re ae rowRadius rowThreshold rowCut CI Cweak Cop Cprofile Cmark Cform rowCutConst rowPairConst rowTailConst rowPivotalConst rowSourceConst rowTraceConst rowSplitConst rowEnvelopeConst
  refine ⟨6 * A + 14 * B + C₂ + R, by positivity,
    max (max (max L₁ L₂) (max L₃ L₄)) (max (max L₅ L₆) (max L₇ n)), ?_⟩
  intro L hL T Hs Hstrict β hβ hs hT lam ca eta
  have H := Hs.1
  simp only [max_le_iff] at hL
  obtain ⟨⟨⟨h₁, h₂⟩, h₃, h₄⟩, ⟨h₅, h₆⟩, h₇, hnL⟩ := hL
  have hL1 := hn.trans hnL
  obtain ⟨hb, hlam⟩ := Auxiliary269.lambda_le_of_stopped hL1 H hβ hs hT
  have hd : 0 < lam := (Auxiliary269.stopped_facts hL1 hβ hb).2.1
  have hd' : lam ≤ 1 / 100 := hlam.trans (hsmall L hnL)
  have hrates : |gRate L β| + |vRate L β| ≤ 1 / 10 := by
    have h := ((hwin L h₇ T H).2.1 β hβ hs hT).2.1
    linarith only [h, abs_nonneg (uRate L β), hd']
  have hv : |vRate L β| ≤ 1 := by linarith only [hrates, abs_nonneg (gRate L β)]
  let n₂ := finLift (centredD2 L β)
  let N := fun F => (n₂ F : ℂ)
  have he : Auxiliary265.nsq L β N = eta2 L β := lift_sq _
  have hvar : Auxiliary265.nsq L β N ≤ ENNReal.ofReal lam := by
    have hs' : entryS0 L / 2 ≤ flowTime L β := by
      linarith only [Auxiliary269.one_le_entryS0 hL1, hs]
    have h := (H.1.2.2.2 β β.coe_nonneg (by simpa using hβ) hs' hT).2.2.2.1
    rw [Real.toNNReal_coe] at h
    rw [he]
    exact le_trans le_add_self (le_trans le_self_add h)
  have hsup := sup_bound hL1 hβ hv (fun F hf =>
    ((hrow L h₃ T H β hβ hs hT).2.2 F ∅ 2 hf (by simp) (.inr rfl)).1)
  have ht : Auxiliary265.nsq L β (contactOperator L β N) ≤
      ENNReal.ofReal (1 / 100) * Auxiliary265.nsq L β N +
        ENNReal.ofReal (B * lam ^ (1 + 1 / 40 : ℝ)) :=
    hcontr L h₂ T Hs β hβ hs hT 0 N (covariance L β) hsup (orthogonal hL1 hβ hv) hvar
  rw [he] at ht
  have ha := (hactive L h₅ T Hs Hstrict β hβ hs hT).2.2
  have hw := hweighted L h₄ T Hs Hstrict β hβ hs hT
  have hr := (hpair L h₆ T Hs β hβ hs hT).1
  have hraw := hdel L h₁ T H β hβ hs hT
  apply dini hL1 hβ (by linarith only [hb]) hraw.1
  have hD := hraw.2.2.2.2
  simp only [Real.toNNReal_coe] at hD ⊢
  exact damped hL1 hβ hA hB hC₂ hR hd (by linarith only [hd']) hrates hraw.2.1.ne
    (le_trans le_self_add ha) ht
    (hw.1.trans (ENNReal.ofReal_le_ofReal (hw.2.1.trans hw.2.2))) hr hD

end Z6
