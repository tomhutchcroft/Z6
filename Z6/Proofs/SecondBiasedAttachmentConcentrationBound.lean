module

public import Mathlib
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.Defs.Frontier
public import Z6.Defs.Sec3
public import Z6.Foundations.EntryParameters
public import Z6.Defs.Sec5
public import Z6.Defs.Sec6
public import Z6.Defs.Sec7
public import Z6.Defs.Sec9
public import Z6.Defs.Sec10
public import Z6.Combinatorics.PivotalMonotone
public import Z6.External.Russo
public import Z6.Foundations.SquareDiagram
public import Z6.Defs.EntryStanding
import Z6.Assembly.AttachmentNormalization
import Z6.Assembly.FirstSecondAttachRateBounds
import Z6.Evolution.MarkedAttachmentMeansAux
import Z6.Evolution.StoppedLowNormalizedVolumeMomentsAux
import Z6.Proofs.TripleContactPairMoments
import Z6.Proofs.VolumeForcingIdentityAux

/-! # Two-volume concentration of the attachment rates -/

public section

open MeasureTheory UnitAddTorus Filter Classical
open scoped NNReal ENNReal Topology ComplexConjugate

namespace Z6
namespace Auxiliary2977

private theorem rate_bounds {L : ℕ} (hL : 1 ≤ L) {β : ℝ≥0}
    (hβ : (β : ℝ≥0∞) < criticalIntensity L) (hG : 0 < flowG L β) :
    (∀ A, |attachRate L β 1 A| ≤ (flowG L β)⁻¹) ∧
    (∀ A, |attachRate L β 2 A| ≤ (flowG L β)⁻¹) := by
  suffices ∀ A, |attachRate L β 1 A| ≤ (flowG L β)⁻¹ ∧
      |attachRate L β 2 A| ≤ (flowG L β)⁻¹ from
    ⟨fun A => (this A).1, fun A => (this A).2⟩
  intro A
  rcases A.eq_empty_or_nonempty with rfl | hA
  · simp [attachRate, hG.le]
  obtain ⟨h₁, -, h₂⟩ := first_second_attach_rate_bounds hL hβ A hA
  rw [abs_of_nonneg (Auxiliary818.attachRate_nonneg hβ 1 A),
    abs_of_nonneg (Auxiliary818.attachRate_nonneg hβ 2 A)]
  exact ⟨h₁, h₂⟩

private theorem centered_product_bound {f g : Finset (Fin 6 → ℤ) → ℝ} {B : ℝ}
    (hf : ∀ A, |f A| ≤ B) (hg : ∀ A, |g A| ≤ B) (c d : ℝ) (A : Finset (Fin 6 → ℤ)) :
    |(f A - c) * (g A - d)| ≤ (B + |c|) * (B + |d|) := by
  rw [abs_mul]
  exact mul_le_mul ((abs_sub _ _).trans (add_le_add_left (hf A) _))
    ((abs_sub _ _).trans (add_le_add_left (hg A) _)) (abs_nonneg _)
    (add_nonneg ((abs_nonneg _).trans (hf A)) (abs_nonneg _))

private theorem abs_vb_le_sum {L : ℕ} {β : ℝ≥0}
    (hβ : (β : ℝ≥0∞) < criticalIntensity L) (f : Set (Fin 6 → ℤ) → ℝ)
    (g r : Set (Fin 6 → ℤ) → ℝ≥0∞) {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v)
    (hg : volumeBiased L β g ≤ ENNReal.ofReal u)
    (hr : volumeBiased L β r ≤ ENNReal.ofReal v)
    (h : ∀ A : Finset (Fin 6 → ℤ), ENNReal.ofReal |f A| ≤ g A + r A) :
    |volumeBiasedReal L β f| ≤ u + v := by
  have hχ : 0 < chiReal L β := chiReal_pos (by simpa using hβ)
  calc
    _ ≤ volumeBiasedReal L β (fun A => |f A|) := by
      rw [volumeBiasedReal, volumeBiasedReal, abs_div, abs_of_pos hχ]
      apply div_le_div_of_nonneg_right _ hχ.le
      refine abs_integral_le_integral_abs.trans_eq (integral_congr_ae ?_)
      filter_upwards [] with ω
      rw [abs_mul, abs_of_nonneg ENNReal.toReal_nonneg]
    _ ≤ u + v := by
      rw [Auxiliary49.volumeBiasedReal_eq_toReal hβ _ (fun _ => abs_nonneg _)]
      have H : volumeBiased L β (fun A => ENNReal.ofReal |f A|) ≤ ENNReal.ofReal (u + v) := by
        rw [ENNReal.ofReal_add hu hv]
        refine le_trans ?_ (add_le_add hg hr)
        simpa only [one_mul] using Auxiliary2967.vb_linear_bound hβ (fun A => ENNReal.ofReal |f A|)
          g r 1 1 ENNReal.one_ne_top ENNReal.one_ne_top (fun A _ => by simpa using h A)
      simpa only [ENNReal.toReal_ofReal (add_nonneg hu hv)] using
        ENNReal.toReal_mono ENNReal.ofReal_ne_top H

private theorem second_integral (L : ℕ) (β : ℝ≥0) (f : Finset (Fin 6 → ℤ) → ℝ) :
    secondBiasedMean L β f =
      (∫ ω, Auxiliary818.aReal ω ^ 2 * finLift f (cluster ω 0) ∂percolationMeasure L β) /
        (volumeMoment L β 2).toReal := by
  unfold secondBiasedMean clusterAverageReal
  congr 1
  apply integral_congr_ae
  filter_upwards [] with ω
  change Auxiliary818.aReal ω ^ 3 * _ / Auxiliary818.aReal ω = _
  by_cases hn : Auxiliary818.aReal ω = 0
  · simp [hn]
  field_simp

private theorem quad_min (m x y : ℝ) :
    (y - (x / m) * x - (x / m) * x + (x / m) * (x / m) * m) / m ≤
      (y - 1 * x - 1 * x + 1 * 1 * m) / m := by
  by_cases hm : m = 0
  · simp [hm]
  have e : (y - 1 * x - 1 * x + 1 * 1 * m) / m =
      (y - (x / m) * x - (x / m) * x + (x / m) * (x / m) * m) / m +
      (x / m - 1) ^ 2 := by
    field_simp
    ring
  rw [e]
  exact le_add_of_nonneg_right (sq_nonneg _)

private theorem variance_le_at_one {L : ℕ} {β : ℝ≥0}
    (hβ : (β : ℝ≥0∞) < criticalIntensity L) (f : Finset (Fin 6 → ℤ) → ℝ)
    {B : ℝ} (hf : ∀ A, |f A| ≤ B) :
    secondBiasedVar L β f ≤ secondBiasedMean L β (fun A => (f A - 1) ^ 2) := by
  simp only [secondBiasedVar, pow_two]
  simp only [second_integral]
  rw [Auxiliary820.centered_weighted_integral hβ 2 f f hf hf,
    Auxiliary820.centered_weighted_integral hβ 2 f f hf hf 1 1]
  exact quad_min _ _ _

private theorem variance_bound {L : ℕ} {β : ℝ≥0}
    (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (hm : volumeBiasedReal L β (finLift (attachRate L β 1)) = 1)
    {B : ℝ} (hf : ∀ A, |attachRate L β 1 A| ≤ B)
    {u w : ℝ} (hu : 0 ≤ u) (hw : 0 ≤ w)
    (h₁ : eta1 L β ≤ ENNReal.ofReal u)
    (hZ : volumeBiased L β (fun A => ENNReal.ofReal
      (normalizedVolume L β A ^ 2 * finLift (fun S => attachRate L β 1 S - 1) A ^ 2)) ≤
        ENNReal.ofReal w) :
    secondBiasedVar L β (attachRate L β 1) ≤ u + w := by
  have hζ : 0 < zetaReal L β := zero_lt_one.trans_le (one_le_zetaReal (by simpa using hβ))
  refine (variance_le_at_one hβ _ hf).trans ?_
  rw [Auxiliary49.secondBiasedMean_eq_volumeBiasedReal_mul hβ]
  unfold eta1 at h₁
  refine (le_abs_self _).trans (abs_vb_le_sum hβ _ _ _ hu hw h₁ hZ ?_)
  intro A
  rw [finLift_coe, finLift_coe, finLift_coe, hm]
  have hz : 0 ≤ normalizedVolume L β A := div_nonneg ENNReal.toReal_nonneg hζ.le
  rw [abs_of_nonneg (mul_nonneg hz (sq_nonneg _)),
    ← ENNReal.ofReal_add (sq_nonneg _) (mul_nonneg (sq_nonneg _) (sq_nonneg _))]
  apply ENNReal.ofReal_le_ofReal
  have hz' : normalizedVolume L β A ≤ 1 + normalizedVolume L β A ^ 2 := by
    nlinarith [sq_nonneg (normalizedVolume L β A - 1)]
  simpa only [add_mul, one_mul] using
    mul_le_mul_of_nonneg_right hz' (sq_nonneg (attachRate L β 1 A - 1))

private theorem covariance_bound {L : ℕ} {β : ℝ≥0}
    (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v)
    (h₁ : eta1 L β ≤ ENNReal.ofReal u) (h₂ : eta2 L β ≤ ENNReal.ofReal v) :
    |vbCov L β (attachRate L β 1) (attachRate L β 2)| ≤ u + v := by
  unfold eta1 at h₁
  unfold eta2 at h₂
  unfold vbCov
  refine abs_vb_le_sum hβ _ _ _ hu hv h₁ h₂ ?_
  intro A
  rw [finLift_coe, finLift_coe, finLift_coe, centredD2,
    ← ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _)]
  apply ENNReal.ofReal_le_ofReal
  suffices ∀ x y : ℝ, |x * y| ≤ x ^ 2 + y ^ 2 from this _ _
  intro x y
  exact abs_le.mpr ⟨by nlinarith [sq_nonneg (x + y)], by nlinarith [sq_nonneg (x - y)]⟩

private theorem concentration_at {L : ℕ} (hL : 1 ≤ L) {β : ℝ≥0}
    (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    {u v w : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (hw : 0 ≤ w)
    (h₁ : eta1 L β ≤ ENNReal.ofReal u) (h₂ : eta2 L β ≤ ENNReal.ofReal v)
    (hZ : volumeBiased L β (fun A => ENNReal.ofReal
      (normalizedVolume L β A ^ 2 * finLift (fun S => attachRate L β 1 S - 1) A ^ 2)) ≤
        ENNReal.ofReal w) :
    let D₁ := attachRate L β 1
    let D₂ := attachRate L β 2
    let mean₁ := secondBiasedMean L β D₁
    let n₁ := fun A => D₁ A - volumeBiasedReal L β (finLift D₁)
    let n₂ := fun A => D₂ A - volumeBiasedReal L β (finLift D₂)
    let root (ω : Bond → Bool) := cluster ω (0 : Fin 6 → ℤ)
    let b (f : Finset (Fin 6 → ℤ) → ℝ) := fun ω =>
      ((root ω).encard : ℝ≥0∞).toReal ^ 2 * finLift f (root ω)
    let p (f : Finset (Fin 6 → ℤ) → ℝ) := fun ω =>
      ((root ω).encard : ℝ≥0∞).toReal * finLift f (root ω)
    Integrable (b D₁) (percolationMeasure L β) ∧
    Integrable (b (fun A => (D₁ A - mean₁) ^ 2)) (percolationMeasure L β) ∧
    Integrable (p D₁) (percolationMeasure L β) ∧ Integrable (p D₂) (percolationMeasure L β) ∧
    Integrable (p (fun A => n₁ A * n₂ A)) (percolationMeasure L β) ∧
    secondBiasedVar L β D₁ + |vbCov L β D₁ D₂| ≤ (u + w) + (u + v) := by
  intro D₁ D₂ mean₁ n₁ n₂ root b p
  have hm := (attachment_normalization hL hβ).2.2.2.1
  have hG := Auxiliary49.flowG_pos_of_mean_one hβ hm
  obtain ⟨hf, hg⟩ := rate_bounds hL hβ hG
  have hp {f : Finset (Fin 6 → ℤ) → ℝ} {B : ℝ} (h : ∀ A, |f A| ≤ B) :
      Integrable (p f) (percolationMeasure L β) := by
    simpa only [pow_one, p, root, Auxiliary818.aReal] using Auxiliary820.integrable_weighted_finLift hβ 1 f h
  refine ⟨Auxiliary820.integrable_weighted_finLift hβ 2 D₁ hf, ?_, hp hf, hp hg, ?_, ?_⟩
  · simp only [pow_two (D₁ _ - mean₁)]
    exact Auxiliary820.integrable_weighted_finLift hβ 2 _ (centered_product_bound hf hf mean₁ mean₁)
  · exact hp (centered_product_bound hf hg (volumeBiasedReal L β (finLift D₁))
      (volumeBiasedReal L β (finLift D₂)))
  · exact add_le_add (variance_bound hβ hm hf hu hw h₁ hZ) (covariance_bound hβ hu hv h₁ h₂)

end Auxiliary2977

open Auxiliary2977

/-- C is the same displayed witness as in the main concentration bound. -/
theorem second_biased_attachment_concentration_bound_of_inputs
    (h_weighted_first_attachment_variance_bound :
      ∀ (p : ℕ) (Cb CopAbs : ℝ) (δ M c₀ Ce : ℝ) (K K' : ℕ → ℝ) (_hc₀ : 0 < c₀) (_hc₀₁ : c₀ ≤ 1) (_hδ : δ ≤ 1e-8)
        (rowLoss rowDecay rowWindow rowPower rowWidth : ℝ),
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
    (h_integrated_active_variance_bound :
      ∀ (Cb CopAbs : ℝ) (δ M c₀ Ce : ℝ) (K K' : ℕ → ℝ) (_hc₀ : 0 < c₀) (_hc₀₁ : c₀ ≤ 1) (_hδ : δ ≤ 1e-8)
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
    (h_integrated_second_attachment_variance_bound :
      ∀ (Cb CopAbs : ℝ) (δ M c₀ Ce : ℝ) (K K' : ℕ → ℝ) (_hc₀ : 0 < c₀) (_hc₀₁ : c₀ ≤ 1) (_hδ : δ ≤ 1e-8)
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
            EntryStrictVariance Ce L →
            ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
              entryS0 L ≤ flowTime L β → flowTime L β ≤ T →
              let lam := flowLambda L β
              let ca : ℝ := ((1 / 250 : ℝ) / 8) / 4
              eta2 L β ≤ ENNReal.ofReal (C * lam ^ (1 + ca / 2)))
    (Cb CopAbs : ℝ) (δ M c₀ Ce : ℝ) (K K' : ℕ → ℝ) (hc₀ : 0 < c₀) (hc₀₁ : c₀ ≤ 1) (hδ : δ ≤ 1e-8)
    (rowLoss rowDecay rowWindow rowPower rowWidth : ℝ) :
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
          let c : ℝ := ((1 / 250 : ℝ) / 8) / 32
          let D₁ := attachRate L β 1
          let D₂ := attachRate L β 2
          let mean₁ := secondBiasedMean L β D₁
          let n₁ := fun A => D₁ A - volumeBiasedReal L β (finLift D₁)
          let n₂ := fun A => D₂ A - volumeBiasedReal L β (finLift D₂)
          let root (ω : Bond → Bool) := cluster ω (0 : Fin 6 → ℤ)
          let b (f : Finset (Fin 6 → ℤ) → ℝ) := fun ω =>
            ((root ω).encard : ℝ≥0∞).toReal ^ 2 * finLift f (root ω)
          let p (f : Finset (Fin 6 → ℤ) → ℝ) := fun ω =>
            ((root ω).encard : ℝ≥0∞).toReal * finLift f (root ω)
          Integrable (b D₁) (percolationMeasure L β) ∧
          Integrable (b (fun A => (D₁ A - mean₁) ^ 2)) (percolationMeasure L β) ∧
          Integrable (p D₁) (percolationMeasure L β) ∧ Integrable (p D₂) (percolationMeasure L β) ∧
          Integrable (p (fun A => n₁ A * n₂ A)) (percolationMeasure L β) ∧
          secondBiasedVar L β D₁ + |vbCov L β D₁ D₂| ≤ C * lam ^ (1 + c) := by
  let ca : ℝ := ((1 / 250 : ℝ) / 8) / 4
  let c : ℝ := ((1 / 250 : ℝ) / 8) / 32
  obtain ⟨p, hp⟩ := exists_nat_ge (2 * (1 + ca + 2 * (2 / 7 + 8 * δ)) / ca)
  obtain ⟨t₁, ht₁, W1⟩ := h_weighted_first_attachment_variance_bound p Cb CopAbs δ M c₀ Ce K K' hc₀ hc₀₁ hδ rowLoss rowDecay rowWindow rowPower rowWidth
  obtain ⟨t₂, ht₂, W2⟩ := h_integrated_active_variance_bound Cb CopAbs δ M c₀ Ce K K' hc₀ hc₀₁ hδ rowLoss rowDecay rowWindow rowPower rowWidth
  obtain ⟨t₃, ht₃, W3⟩ := h_integrated_second_attachment_variance_bound Cb CopAbs δ M c₀ Ce K K' hc₀ hc₀₁ hδ rowLoss rowDecay rowWindow rowPower rowWidth
  refine ⟨min t₁ (min t₂ t₃), lt_min ht₁ (lt_min ht₂ ht₃), ?_⟩
  intro τe hτ hle Klook profileOrder rowContactOrder rowMomentOrder rowTailOrder Re ae rowRadius
    rowThreshold rowCut CI Cweak Cop Cprofile Cmark Cform rowCutConst rowPairConst rowTailConst
    rowPivotalConst rowSourceConst rowTraceConst rowSplitConst rowEnvelopeConst
  have hle₁ : τe ≤ t₁ := hle.trans (min_le_left _ _)
  have hle₂ : τe ≤ t₂ := hle.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hle₃ : τe ≤ t₃ := hle.trans ((min_le_right _ _).trans (min_le_right _ _))
  obtain ⟨_, -, W, hW, Lw, weighted⟩ := W1 τe hτ hle₁ Klook profileOrder rowContactOrder
    rowMomentOrder rowTailOrder Re ae rowRadius rowThreshold rowCut CI Cweak Cop Cprofile Cmark
    Cform rowCutConst rowPairConst rowTailConst rowPivotalConst rowSourceConst rowTraceConst
    rowSplitConst rowEnvelopeConst hp
  obtain ⟨_, -, A, hA, La, active⟩ := W2 τe hτ hle₂ Klook profileOrder rowContactOrder
    rowMomentOrder rowTailOrder Re ae rowRadius rowThreshold rowCut CI Cweak Cop Cprofile Cmark
    Cform rowCutConst rowPairConst rowTailConst rowPivotalConst rowSourceConst rowTraceConst
    rowSplitConst rowEnvelopeConst
  obtain ⟨B, hB, Lb, second⟩ := W3 τe hτ hle₃ Klook profileOrder rowContactOrder
    rowMomentOrder rowTailOrder Re ae rowRadius rowThreshold rowCut CI Cweak Cop Cprofile Cmark
    Cform rowCutConst rowPairConst rowTailConst rowPivotalConst rowSourceConst rowTraceConst
    rowSplitConst rowEnvelopeConst
  refine ⟨(A + W) + (A + B), by positivity, max (max 1 ⌈c₀⁻¹⌉₊) (max Lw (max La Lb)), ?_⟩
  intro L hL T HS Hvar β hβ hs ht
  have H := HS.1
  simp only [max_le_iff] at hL
  obtain ⟨⟨hL₁, hLc⟩, hLw, hLa, hLb⟩ := hL
  obtain ⟨hpos, hsmall⟩ := Auxiliary242.lambda_le_one hL₁ hLc H hβ hs ht
  let t := flowLambda L β ^ (1 + c)
  have ht₀ : 0 ≤ t := Real.rpow_nonneg hpos.le _
  have hq : flowLambda L β ^ (1 + ca / 2) ≤ t :=
    Real.rpow_le_rpow_of_exponent_ge hpos hsmall (by norm_num [c, ca])
  have hr : flowLambda L β ^ (1 + ca) ≤ t :=
    Real.rpow_le_rpow_of_exponent_ge hpos hsmall (by norm_num [c, ca])
  -- The active estimate bounds the first variance, used in both summands.
  have ha : eta1 L β ≤ ENNReal.ofReal (A * t) :=
    (le_add_right le_rfl).trans (((active L hLa T HS Hvar β hβ hs ht).2.2).trans
      (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hr hA.le)))
  -- The second variance controls the other factor of the covariance.
  have hb : eta2 L β ≤ ENNReal.ofReal (B * t) :=
    (second L hLb T HS Hvar β hβ hs ht).trans
      (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hq hB.le))
  -- Use the full chain of the weighted estimate for the Z² term.
  obtain ⟨hm, hh, hw⟩ := weighted L hLw T HS Hvar β hβ hs ht
  have hz := hm.trans (ENNReal.ofReal_le_ofReal
    (hh.trans (hw.trans (mul_le_mul_of_nonneg_left hq hW.le))))
  have result := concentration_at hL₁ hβ (mul_nonneg hA.le ht₀) (mul_nonneg hB.le ht₀)
    (mul_nonneg hW.le ht₀) ha hb hz
  rw [← add_mul, ← add_mul, ← add_mul] at result
  exact result

end Z6
