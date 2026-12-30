module

public import Mathlib
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.Defs.EntryStanding
public import Z6.Defs.Frontier
public import Z6.Defs.Sec3
public import Z6.Foundations.EntryParameters
public import Z6.Combinatorics.PivotalMonotone
public import Z6.Defs.Sec5
public import Z6.Defs.Sec6
public import Z6.Defs.Sec7
public import Z6.Defs.Sec9
public import Z6.Defs.Sec10
public import Z6.External.Russo
public import Z6.Foundations.SquareDiagram

/-!
# Stopped attachment and Fourier concentration

We combine their constants and spread thresholds before choosing the stopped endpoint.
-/

public section

open MeasureTheory UnitAddTorus Filter Classical
open scoped NNReal ENNReal Topology ComplexConjugate

namespace Z6

/-- The first premise supplies the Fourier bound and the second supplies the five integrability
statements and the bound on variance and covariance. -/
theorem stopped_attachment_and_fourier_concentration_of_inputs
    (h_stopped_attachment_fourier_variance_bound :
      ∀ (Cb CopAbs : ℝ) (δ M c₀ Ce : ℝ) (K K' : ℕ → ℝ)
      (_hc₀ : 0 < c₀) (_hc₀₁ : c₀ ≤ 1) (_hδ : δ ≤ 1e-8)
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
            let c : ℝ := ((1 / 250 : ℝ) / 8) / 32
            eta1 L β + eta2 L β + (⨆ θ : UnitAddTorus (Fin 6), markVariance L β θ) ≤
              ENNReal.ofReal (C * lam ^ (1 + c)))
    (h_second_biased_attachment_concentration_bound :
      ∀ (Cb CopAbs : ℝ) (δ M c₀ Ce : ℝ) (K K' : ℕ → ℝ)
      (_hc₀ : 0 < c₀) (_hc₀₁ : c₀ ≤ 1) (_hδ : δ ≤ 1e-8)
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
            secondBiasedVar L β D₁ + |vbCov L β D₁ D₂| ≤ C * lam ^ (1 + c)) :
    ∀ (δ c₀ Ce : ℝ) (K K' : ℕ → ℝ),
      0 < c₀ → c₀ ≤ 1 → δ ≤ 1e-8 →
    ∀ (Cb CopAbs rowLoss rowDecay rowWindow rowPower rowWidth : ℝ),
    ∃ c > (0 : ℝ), c = ((1 / 250 : ℝ) / 8) / 32 ∧
    ∀ M : ℝ,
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
          (eta1 L β + eta2 L β + (⨆ θ : UnitAddTorus (Fin 6), markVariance L β θ) ≤
            ENNReal.ofReal (C * lam ^ (1 + c))) ∧
          Integrable (b D₁) (percolationMeasure L β) ∧
          Integrable (b (fun A => (D₁ A - mean₁) ^ 2)) (percolationMeasure L β) ∧
          Integrable (p D₁) (percolationMeasure L β) ∧ Integrable (p D₂) (percolationMeasure L β) ∧
          Integrable (p (fun A => n₁ A * n₂ A)) (percolationMeasure L β) ∧
          secondBiasedVar L β D₁ + |vbCov L β D₁ D₂| ≤ C * lam ^ (1 + c) := by
  intro δ c₀ Ce K K' hc₀ hc₀₁ hδ Cb CopAbs rowLoss rowDecay rowWindow rowPower rowWidth
  let c : ℝ := ((1 / 250 : ℝ) / 8) / 32
  refine ⟨c, by unfold c; norm_num, rfl, ?_⟩
  intro M
  obtain ⟨τ₁, hτ₁, hFourier⟩ :=
    h_stopped_attachment_fourier_variance_bound Cb CopAbs δ M c₀ Ce K K' hc₀ hc₀₁ hδ
      rowLoss rowDecay rowWindow rowPower rowWidth
  obtain ⟨τ₂, hτ₂, hVolume⟩ :=
    h_second_biased_attachment_concentration_bound Cb CopAbs δ M c₀ Ce K K' hc₀ hc₀₁ hδ
      rowLoss rowDecay rowWindow rowPower rowWidth
  refine ⟨min τ₁ τ₂, lt_min hτ₁ hτ₂, ?_⟩
  intro τe hτe hτele Klook profileOrder rowContactOrder rowMomentOrder rowTailOrder Re ae
    rowRadius rowThreshold rowCut CI Cweak Cop Cprofile Cmark Cform rowCutConst rowPairConst
    rowTailConst rowPivotalConst rowSourceConst rowTraceConst rowSplitConst rowEnvelopeConst
  obtain ⟨hle₁, hle₂⟩ := le_min_iff.mp hτele
  obtain ⟨Cf, hCf, Lf, hF⟩ := hFourier τe hτe hle₁ Klook profileOrder rowContactOrder
    rowMomentOrder rowTailOrder Re ae rowRadius rowThreshold rowCut CI Cweak Cop Cprofile Cmark
    Cform rowCutConst rowPairConst rowTailConst rowPivotalConst rowSourceConst rowTraceConst
    rowSplitConst rowEnvelopeConst
  obtain ⟨Cv, hCv, Lv, hV⟩ := hVolume τe hτe hle₂ Klook profileOrder rowContactOrder
    rowMomentOrder rowTailOrder Re ae rowRadius rowThreshold rowCut CI Cweak Cop Cprofile Cmark
    Cform rowCutConst rowPairConst rowTailConst rowPivotalConst rowSourceConst rowTraceConst
    rowSplitConst rowEnvelopeConst
  refine ⟨max Cf Cv, hCf.trans_le (le_max_left _ _), max Lf Lv, ?_⟩
  intro L hL T hStanding hStrict β hβ hs hT
  obtain ⟨hLf, hLv⟩ := max_le_iff.mp hL
  have hf := hF L hLf T hStanding hStrict β hβ hs hT
  obtain ⟨hb₁, hb₂, hp₁, hp₂, hp₁₂, hv⟩ := hV L hLv T hStanding hStrict β hβ hs hT
  have hlam : 0 ≤ flowLambda L β := by
    unfold flowLambda continuumC4
    have := flowS_nonneg L β
    have := Real.pi_pos
    positivity
  have hpow : 0 ≤ flowLambda L β ^ (1 + c) := Real.rpow_nonneg hlam _
  refine ⟨?_, hb₁, hb₂, hp₁, hp₂, hp₁₂, ?_⟩
  · exact hf.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (le_max_left _ _) hpow))
  · exact hv.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hpow)

end Z6
