module

public import Mathlib
public import Z6.Defs.Sec6
public import Z6.Defs.Sec9
public import Z6.Defs.Sec10
public import Z6.Defs.Frontier
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.Foundations.EntryParameters
public import Z6.Foundations.SquareDiagram
public import Z6.Combinatorics.PivotalOrder
public import Z6.Defs.EntryStanding
import Z6.Evolution.PhiBounds
import Z6.Foundations.FourierMarkNorm
import Z6.Proofs.CycleProfilesOnInitialHistoryAux
import Z6.Proofs.SeparatedTripleContactInitialValue
import Z6.Proofs.StoppedFourierSusceptibilityDifference

/-!
# Intensity derivative profile of the Fourier two-point function

The product rule converts the normalized Fourier flow into the intensity derivative. The
reciprocal and attachment-ratio bounds then give the squared radial profile.
-/

public section

open MeasureTheory UnitAddTorus Classical
open MeasureTheory UnitAddTorus Filter
open Z6.TreeWitnesses (Site)
open scoped NNReal ENNReal Topology ComplexConjugate

namespace Z6

private theorem normalized_intensity_derivative {L : ℕ} (hL : 1 ≤ L) {β : ℝ≥0}
    (hβ : (β : ℝ≥0∞) < criticalIntensity L) (hβ₀ : 0 < (β : ℝ))
    {f : ℝ → ℝ} {ω : ℝ} (hfd : DifferentiableWithinAt ℝ f (Set.Ici 0) β)
    (hft : timeDeriv L f β = ω - f β) :
    DifferentiableAt ℝ (fun b => chiReal L b * f b) (β : ℝ) ∧
      deriv (fun b => chiReal L b * f b) (β : ℝ) /
        (flowG L β * chiReal L β ^ 2) = ω := by
  have hsub : ENNReal.ofReal (β : ℝ) < criticalIntensity L := by
    simpa only [ENNReal.ofReal_coe_nnreal] using hβ
  have hχ := chiReal_pos hsub
  have hG := Auxiliary243.flowG_pos hL hβ
  have hχ' : deriv (chiReal L) (β : ℝ) = flowG L β * chiReal L β ^ 2 :=
    (div_eq_iff (pow_ne_zero 2 hχ.ne')).mp (flowG_eq_deriv L hβ₀).symm
  have hχd := differentiableAt_of_deriv_ne_zero (hχ'.trans_ne
    (mul_ne_zero hG.ne' (pow_ne_zero 2 hχ.ne')))
  have hnhds := Ici_mem_nhds hβ₀
  have hfd' := hfd.differentiableAt hnhds
  rw [timeDeriv_eq f hβ₀.le hsub, derivWithin_of_mem_nhds hnhds] at hft
  have hf' := (div_eq_iff (mul_ne_zero hG.ne' hχ.ne')).mp hft
  refine ⟨hχd.mul hfd', ?_⟩
  change deriv (chiReal L * f) (β : ℝ) / (flowG L β * chiReal L β ^ 2) = ω
  rw [deriv_mul hχd hfd', hχ', hf']
  apply (div_eq_iff (mul_ne_zero hG.ne' (pow_ne_zero 2 hχ.ne'))).2
  ring

private theorem attachment_profile_error {φ ψ ω : ℝ} (hφ : 0 < φ) (hφ₁ : φ ≤ 1)
    (hψ : 0 < ψ) (hψ₁ : ψ ≤ 1) :
    |ω - ψ ^ 2| ≤ |ω / φ ^ 2 - 1| + 2 * |φ⁻¹ - ψ⁻¹| := by
  have hinv : φ - ψ = (φ * ψ) * (ψ⁻¹ - φ⁻¹) := by
    field_simp
  have hdist : |φ - ψ| ≤ |φ⁻¹ - ψ⁻¹| := calc
    _ = (φ * ψ) * |φ⁻¹ - ψ⁻¹| := by
      rw [hinv, abs_mul, abs_of_nonneg (mul_nonneg hφ.le hψ.le), abs_sub_comm ψ⁻¹ φ⁻¹]
    _ ≤ _ := mul_le_of_le_one_left (abs_nonneg _)
      ((mul_le_of_le_one_left hψ.le hφ₁).trans hψ₁)
  have hsq : |φ ^ 2 - ψ ^ 2| ≤ 2 * |φ⁻¹ - ψ⁻¹| := calc
    _ = (φ + ψ) * |φ - ψ| := by
      rw [show φ ^ 2 - ψ ^ 2 = (φ + ψ) * (φ - ψ) by ring, abs_mul,
        abs_of_nonneg (add_nonneg hφ.le hψ.le)]
    _ ≤ _ := mul_le_mul (by linarith) hdist (abs_nonneg _) (by norm_num)
  have hratio : ω - φ ^ 2 = (ω / φ ^ 2 - 1) * φ ^ 2 := by
    field_simp
  have hω : |ω - φ ^ 2| ≤ |ω / φ ^ 2 - 1| := by
    rw [hratio, abs_mul, abs_of_nonneg (sq_nonneg φ)]
    exact mul_le_of_le_one_right (abs_nonneg _) (pow_le_one₀ hφ.le hφ₁)
  calc
    |ω - ψ ^ 2| = |(ω - φ ^ 2) + (φ ^ 2 - ψ ^ 2)| := by ring_nf
    _ ≤ |ω - φ ^ 2| + |φ ^ 2 - ψ ^ 2| := abs_add_le _ _
    _ ≤ _ := add_le_add hω hsq

set_option linter.unusedVariables false in
/-- The scalar profiles already control the attachment ratio. -/
theorem clock_two_point_intensity_derivative_profile_of_inputs
    (h_stopped_cycle_attachment_profiles : ∀ (Cb CopAbs : ℝ) (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (hδ : δ ≤ 1e-8) (hc₀ : 0 < c₀) (hc₀₁ : c₀ ≤ 1)
    (rowLoss rowDecay rowWindow rowPower rowWidth : ℝ),
      ∃ τe₀ > (0 : ℝ), ∀ τe : ℝ, 0 < τe → τe ≤ τe₀ →
      ∀ (Klook : ℝ) (profileOrder rowContactOrder rowMomentOrder rowTailOrder : ℕ)
        (Re ae rowRadius rowThreshold rowCut CI Cweak Cop Cprofile Cmark : ℝ) (Cform : ℕ → ℝ)
        (rowCutConst rowPairConst rowTailConst rowPivotalConst rowSourceConst rowTraceConst
          rowSplitConst rowEnvelopeConst : ℝ),
      1 ≤ profileOrder →
      ∃ C > (0 : ℝ), ∃ L₀ : ℕ, ∀ L ≥ L₀, ∀ T : ℝ,
      EntryStanding L δ M c₀ K K' T
          Cb CopAbs Klook profileOrder Cop Cprofile Cmark Cform CI Cweak τe Re ae
          rowLoss rowDecay rowWindow rowPower rowWidth rowContactOrder rowMomentOrder rowTailOrder
          rowRadius rowThreshold rowCut rowCutConst rowPairConst rowTailConst rowPivotalConst
          rowSourceConst rowTraceConst rowSplitConst rowEnvelopeConst →
      ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
      entryS0 L ≤ flowTime L β → flowTime L β ≤ T →
      open Classical in
      let Mark := Set (Fin 6 → ℤ) → ℂ
      let size (b : ℝ≥0) (f : Mark) := (volumeBiased L b (fun A => ‖f A‖ₑ ^ 2)) ^ (1 / 2 : ℝ)
      let op (b : ℝ≥0) (k : UnitAddTorus (Fin 6)) (F : Mark → Mark) : ℝ≥0∞ :=
        ⨆ f : clusterHilbert L b k, ⨆ (_ : size b f.1 ≤ 1), size b (F f.1)
      let B (b : ℝ≥0) := markedBlock L b (fun _ _ _ _ => 1)
      let ψ (b : ℝ≥0) (k : UnitAddTorus (Fin 6)) := profilePsi
        (WithLp.toLp 2 (Pi.single (0 : Fin 6) (torusFreqNorm k * corrLength L b)))
      let err (b : ℝ≥0) k := op b k (fun f => B b f - (ψ b k ^ 2) • markProjection L b k f)
      let d := flowLambda L β
      let Ω := d ^ (-(1 / 1000000 : ℝ))
      (∀ θ : UnitAddTorus (Fin 6), torusFreqNorm θ * corrLength L β ≤ 2 * Ω →
      let ω (b : ℝ) := (∑' z, (sigmaLaw L b z : ℂ) • mFourier z θ).re
      let a (b : ℝ) := ω b / phi L b.toNNReal θ ^ 2
      let Φ (b : ℝ) := volumeBiased L b.toNNReal fun A =>
        ENNReal.ofReal (normalizedVolume L b.toNNReal A ^ 2 * ‖fourierMark θ A‖ ^ 2)
      let u := normalizedMark L β θ
      let p (n : ℕ) := clusterInner L β u (fun A => (normalizedVolume L β A ^ n : ℂ) * u A)
      (∀ n ∈ [1, 2], Integrable (fun q => conj (u q.1) * (normalizedVolume L β q.1 ^ n : ℂ) * u q.1)
        (rootedLaw L β)) ∧
      Summable (fun z => (sigmaLaw L β z : ℂ) • mFourier z θ) ∧
      err β θ < ⊤ ∧ Φ β < ⊤ ∧ |(phi L β θ)⁻¹ - 1 - (torusFreqNorm θ * corrLength L β) ^ 2 / 12| + |a β - 1| +
         |(markedKernelHat L β θ).re / phi L β θ ^ 2 - 1| +
         |(Φ β).toReal / phi L β θ ^ 2 - 1 - 2 * ψ β θ| + (err β θ).toReal ≤ C * d ^ (2 / 100000 : ℝ) ∧
      ‖p 1 - (ψ β θ : ℂ)‖ + ‖p 2 - (ψ β θ * (1 + 2 * ψ β θ) : ℝ)‖ ≤ C * d ^ (2 / 100000 : ℝ) ∧
      markVariance L β θ ≤ ENNReal.ofReal (C * d ^ (3 / 5 - 4 / 1000000 : ℝ))) ∧
      (∀ k : Fin 3 → UnitAddTorus (Fin 6), ∑ i, k i = 0 →
      (∀ i, torusFreqNorm (k i) * corrLength L β ≤ 2 * Ω) →
      let Q (b : ℝ≥0) := volumeBiasedComplex L b (fun _ A =>
        (normalizedVolume L b A : ℂ) * ∏ i, fourierMark (k i) A)
      Integrable (fun q => (normalizedVolume L β q.1 : ℂ) * ∏ i, fourierMark (k i) q.1)
        (rootedLaw L β) ∧
      ‖Q β - (∏ i, ψ β (k i) : ℝ)‖ ≤ C * d ^ (2 / 100000 : ℝ)) ∧
      let square (b : ℝ≥0) := ∑' (x : Fin 6 → ℤ) (y : Fin 6 → ℤ) (z : Fin 6 → ℤ),
        twoPoint L b x * twoPoint L b (y - x) * twoPoint L b (z - y) * twoPoint L b (-z)
      let Δ (b : ℝ≥0) := flowV L b ^ 2 * (square b).toReal / chiReal L b
      square β < ⊤ ∧ |Δ β / flowLambda L β - 1| ≤ C * d ^ (1 / 4000000 : ℝ))
    (h_fourier_attachment_second_evolution : ∀ (L : ℕ) (hL : 1 ≤ L) (β : ℝ≥0)
    (hβ : (β : ℝ≥0∞) < criticalIntensity L) (θ : UnitAddTorus (Fin 6)),
      let ω (b : ℝ) := (∑' z, (sigmaLaw L b z : ℂ) • mFourier z θ).re
      let R (k : UnitAddTorus (Fin 6)) := (∑' z, (lossRDisp L β z : ℂ) • mFourier z k).re /
        (flowG L β ^ 2 * chiReal L β ^ 3)
      let N := volumeBiased L β fun A => (‖contactOperator L β (fourierMark θ) A‖₊ : ℝ≥0∞) ^ 2
      Summable (fun z => (sigmaLaw L β z : ℂ) • mFourier z θ) ∧
      (∀ k, Summable (fun z => (lossRDisp L β z : ℂ) • mFourier z k)) ∧ N < ⊤ ∧
      DifferentiableWithinAt ℝ (fun b : ℝ => phi L b.toNNReal θ) (Set.Ici 0) β ∧
      DifferentiableWithinAt ℝ ω (Set.Ici 0) β ∧
      timeDeriv L (fun b => phi L b.toNNReal θ) β = ω β - phi L β θ ∧
      timeDeriv L ω β = 2 * N.toReal - R θ - (2 + gRate L β) * ω β ∧
      |R θ| ≤ R 0 ∧ R 0 = 2 * (eta1 L β).toReal - gRate L β)
    (h_fourier_attachment_reciprocal_evolution : ∀ (L : ℕ) (hL : 1 ≤ L) (β : ℝ≥0)
    (hβ : (β : ℝ≥0∞) < criticalIntensity L) (θ : UnitAddTorus (Fin 6)),
      let ω (b : ℝ) := (∑' z, (sigmaLaw L b z : ℂ) • mFourier z θ).re
      let a (b : ℝ) := ω b / phi L b.toNNReal θ ^ 2
      let R (k : UnitAddTorus (Fin 6)) := (∑' z, (lossRDisp L β z : ℂ) • mFourier z k).re /
        (flowG L β ^ 2 * chiReal L β ^ 3)
      let reciprocal (b : ℝ) := (phi L b.toNNReal θ)⁻¹ - 1
      Summable (fun z => (sigmaLaw L β z : ℂ) • mFourier z θ) ∧
      Summable (fun z => (lossRDisp L β z : ℂ) • mFourier z θ) ∧ markVariance L β θ < ⊤ ∧
      DifferentiableWithinAt ℝ a (Set.Ici 0) β ∧
      DifferentiableWithinAt ℝ reciprocal (Set.Ici 0) β ∧
      timeDeriv L a β =
        (2 * (markVariance L β θ).toReal - R θ - gRate L β * ω β) / phi L β θ ^ 2 ∧
      timeDeriv L reciprocal β = reciprocal β + (1 - a β))
    (Cb CopAbs : ℝ) (δ c₀ : ℝ) (K K' : ℕ → ℝ) (hδ : δ ≤ 1e-8) (hc₀ : 0 < c₀) (hc₀₁ : c₀ ≤ 1)
    (rowLoss rowDecay rowWindow rowPower rowWidth : ℝ) :
    ∃ c > (0 : ℝ), ∀ M_B : ℝ,
    ∃ τe₀ > (0 : ℝ), ∀ τe : ℝ, 0 < τe → τe ≤ τe₀ →
    ∀ (Klook : ℝ) (profileOrder rowContactOrder rowMomentOrder rowTailOrder : ℕ)
      (Re ae rowRadius rowThreshold rowCut CI Cweak Cop Cprofile Cmark : ℝ) (Cform : ℕ → ℝ)
      (rowCutConst rowPairConst rowTailConst rowPivotalConst rowSourceConst rowTraceConst
        rowSplitConst rowEnvelopeConst : ℝ),
    1 ≤ profileOrder →
    ∃ C > (0 : ℝ), ∃ L₀ : ℕ, ∀ L ≥ L₀, ∀ T : ℝ,
      EntryStanding L δ (max 2 M_B) c₀ K K' T
          Cb CopAbs Klook profileOrder Cop Cprofile Cmark Cform CI Cweak τe Re ae
          rowLoss rowDecay rowWindow rowPower rowWidth rowContactOrder rowMomentOrder rowTailOrder
          rowRadius rowThreshold rowCut rowCutConst rowPairConst rowTailConst rowPivotalConst
          rowSourceConst rowTraceConst rowSplitConst rowEnvelopeConst →
      ClockStoppedBounds L δ M_B (entryS0 L) T →
      ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
        entryS0 L ≤ flowTime L β → flowTime L β ≤ T →
      ∀ θ : UnitAddTorus (Fin 6),
        torusFreqNorm θ * corrLength L β ≤ flowLambda L β ^ (-(1 / 1000000 : ℝ)) →
        let τhat (b : ℝ) := chiReal L b * phi L b.toNNReal θ
        DifferentiableAt ℝ τhat (β : ℝ) ∧
        |deriv τhat (β : ℝ) / (flowG L β * chiReal L β ^ 2) -
          F22.psiAtFrequency L β θ ^ 2| ≤ C * flowLambda L β ^ c := by
  refine ⟨2 / 100000, by norm_num, ?_⟩
  intro M_B
  obtain ⟨τe₀, hτe₀, hprofiles⟩ :=
    h_stopped_cycle_attachment_profiles Cb CopAbs δ (max 2 M_B) c₀ K K' hδ hc₀ hc₀₁
      rowLoss rowDecay rowWindow rowPower rowWidth
  refine ⟨τe₀, hτe₀, ?_⟩
  intro τe hτe hτe_le Klook profileOrder rowContactOrder rowMomentOrder rowTailOrder
    Re ae rowRadius rowThreshold rowCut CI Cweak Cop Cprofile Cmark Cform
    rowCutConst rowPairConst rowTailConst rowPivotalConst rowSourceConst rowTraceConst
    rowSplitConst rowEnvelopeConst horder
  obtain ⟨C, hC, L₀, hprofiles⟩ :=
    hprofiles τe hτe hτe_le Klook profileOrder rowContactOrder rowMomentOrder rowTailOrder
      Re ae rowRadius rowThreshold rowCut CI Cweak Cop Cprofile Cmark Cform
      rowCutConst rowPairConst rowTailConst rowPivotalConst rowSourceConst rowTraceConst
      rowSplitConst rowEnvelopeConst horder
  refine ⟨2 * C, by positivity, max L₀ 1, ?_⟩
  intro L hL T hstanding _ β hβ hstart hstop θ hθ
  have hL₀ := (le_max_left L₀ 1).trans hL
  have hL₁ := (le_max_right L₀ 1).trans hL
  have hs : 0 ≤ entryS0 L := sq_nonneg _
  have hβ₀ := Auxiliary501.pos_of_entry hL₁ (by linarith : entryS0 L / 2 ≤ flowTime L β)
    β.coe_nonneg
  have hLambda := flowLambda_pos hL₁ hβ₀ (by simpa only [ENNReal.ofReal_coe_nnreal] using hβ)
  have hΩ := Real.rpow_nonneg hLambda.le (-(1 / 1000000 : ℝ))
  have hθ' : torusFreqNorm θ * corrLength L β ≤ 2 * flowLambda L β ^ (-(1 / 1000000 : ℝ)) :=
    hθ.trans (by linarith only [hΩ])
  have hscalar := ((hprofiles L hL₀ T hstanding β hβ hstart hstop).1 θ hθ').2.2.2.2.1
  simp only [Real.toNNReal_coe] at hscalar
  let ω : ℝ := (∑' z, (sigmaLaw L β z : ℂ) • mFourier z θ).re
  let ψ := F22.psiAtFrequency L β θ
  have hψeq : ψ = (1 + (torusFreqNorm θ * corrLength L β) ^ 2 / 12)⁻¹ :=
    Auxiliary138.point_profile _
  have hx : 1 ≤ 1 + (torusFreqNorm θ * corrLength L β) ^ 2 / 12 :=
    le_add_of_nonneg_right (by positivity)
  have hψpos : 0 < ψ := by rw [hψeq]; positivity
  have hψ₁ : ψ ≤ 1 := by
    rw [hψeq]
    exact (inv_le_one₀ (zero_lt_one.trans_le hx)).2 hx
  obtain ⟨_, hφ₁, hφlower, hφle⟩ :=
    phi_bounds_of_inputs (fun _ _ hb k => fourier_mark_norm hb k) hL₁ hβ θ
  have hφpos := hφlower.trans_le hφle
  have herrors :
      |(phi L β θ)⁻¹ - ψ⁻¹| + |ω / phi L β θ ^ 2 - 1| ≤
        C * flowLambda L β ^ (2 / 100000 : ℝ) := by
    rw [hψeq, inv_inv, sub_add_eq_sub_sub]
    exact le_trans (le_add_of_nonneg_right (abs_nonneg _)) <|
      le_trans (le_add_of_nonneg_right (abs_nonneg _)) <|
      le_trans (le_add_of_nonneg_right ENNReal.toReal_nonneg) hscalar
  obtain ⟨_, _, _, hφd, _, hφt, _, _, _⟩ :=
    h_fourier_attachment_second_evolution L hL₁ β hβ θ
  have hφt' : timeDeriv L (fun b : ℝ => phi L b.toNNReal θ) β = ω - phi L (β : ℝ).toNNReal θ := by
    simpa only [Real.toNNReal_coe] using hφt
  obtain ⟨hd, hder⟩ := normalized_intensity_derivative hL₁ hβ hβ₀ hφd hφt'
  dsimp only
  refine ⟨hd, ?_⟩
  rw [hder]
  change |ω - ψ ^ 2| ≤ 2 * C * flowLambda L β ^ (2 / 100000 : ℝ)
  have herr := attachment_profile_error hφpos hφ₁ hψpos hψ₁ (ω := ω)
  linarith only [herr, herrors, abs_nonneg (ω / phi L β θ ^ 2 - 1)]

end Z6
