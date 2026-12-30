module

public import Mathlib
public import Z6.Combinatorics.PivotalMonotone
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.Defs.Frontier
public import Z6.Defs.Sec3
public import Z6.Defs.Sec5
public import Z6.Defs.Sec6
public import Z6.External.Russo
public import Z6.Foundations.EntryParameters
public import Z6.Foundations.SquareDiagram
public import Z6.Defs.EntryStanding
public import Z6.Defs.Sec7
public import Z6.Defs.Sec9
public import Z6.Defs.Sec10
import Z6.Foundations.FlowVariables
import Z6.Foundations.TwoPoint
import Z6.Proofs.LargeContactLowFrequencyCap
import Z6.Proofs.FourierEnvelopesExponentTwoAux
import Z6.Proofs.FourierEnvelopesExponentTwoAux2
import Z6.Proofs.FourierEnvelopesExponentTwoAux4

/-!
# Fourier envelopes at exponent two

Conditional assembly of the three inputs (the envelope lemma with a free contraction hypothesis, the
refined boundary form, the stopped operator approximation). The contraction hypothesis at `κ = 2` is
proved on `[s₀/2, T]` in `aux25_contraction` (early rows below `s₀`, boundary form with the operator
approximation above `s₀`); the lookback of length `k log (1/λ)` stays above `s₀/2` by the reciprocal
coupling (`aux25_window`).
-/

public section

open Classical
open MeasureTheory UnitAddTorus Filter
open scoped NNReal ENNReal Topology ComplexConjugate

namespace Z6

open Auxiliary2977.FourierEnvelopesExponentTwo in
theorem fourier_envelopes_exponent_two_alt_of_inputs
    (h_marked_and_two_point_fourier_envelopes : ∀ (Cb CopAbs : ℝ) (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (_hδ : δ ≤ 1e-8)
        (_hc₀ : 0 < c₀) (_hc₀1 : c₀ ≤ 1) (rowLoss rowDecay rowWindow rowPower rowWidth : ℝ),
        (∀ ε > (0 : ℝ), ∃ τ₀ > (0 : ℝ), ∃ τe₀ > (0 : ℝ), ∀ τe : ℝ, 0 < τe → τe ≤ τe₀ →
        ∀ (Klook : ℝ) (profileOrder rowContactOrder rowMomentOrder rowTailOrder : ℕ)
          (Re ae rowRadius rowThreshold rowCut CI Cweak Cop Cprofile Cmark : ℝ) (Cform : ℕ → ℝ)
          (rowCutConst rowPairConst rowTailConst rowPivotalConst rowSourceConst rowTraceConst
            rowSplitConst rowEnvelopeConst : ℝ),
        ∀ (κ R a : ℝ),
        0 < κ → 0 < R → 0 < a → ∃ C > (0 : ℝ), ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → ∀ T : ℝ,
          EntryStanding L δ M c₀ K K' T
              Cb CopAbs Klook profileOrder Cop Cprofile Cmark Cform CI Cweak τe Re ae
              rowLoss rowDecay rowWindow rowPower rowWidth rowContactOrder rowMomentOrder rowTailOrder
              rowRadius rowThreshold rowCut rowCutConst rowPairConst rowTailConst rowPivotalConst
              rowSourceConst rowTraceConst rowSplitConst rowEnvelopeConst →
        ∀ τ : ℝ, 0 < τ → τ ≤ τ₀ →
        (∀ (β : ℝ≥0), (β : ℝ≥0∞) < criticalIntensity L → entryS0 L ≤ flowTime L β →
          flowTime L β ≤ T → ∀ θ : UnitAddTorus (Fin 6), ∀ s : ℝ≥0, s ≤ β →
          entryS0 L / 2 ≤ flowTime L s →
          flowTime L β - 2 * Real.log
            (max 1 (min (torusFreqNorm θ * corrLength L β) (flowLambda L β ^ (-1 / 4 : ℝ)) / R)) ≤ flowTime L s →
          R ≤ torusFreqNorm θ * corrLength L s → a * flowLambda L s ^ κ ≤ phi L s θ →
              ‖markRayleigh L s θ‖ ≤ τ) →
        ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
          entryS0 L ≤ flowTime L β → flowTime L β ≤ T → ∀ θ : UnitAddTorus (Fin 6),
          ((markedKernelHat L β θ).re ≤ C * ((1 + torusFreqNorm θ * corrLength L β) ^ (-4 + ε) + flowLambda L β ^ (min κ 1 - ε))) ∧
          phi L β θ ≤ C * ((1 + min (torusFreqNorm θ * corrLength L β) (flowLambda L β ^ (-1 / 4 : ℝ))) ^
              (-2 + ε) + flowLambda L β ^ κ)) ∧
        (∀ ε > (0 : ℝ), ∃ τe₀ > (0 : ℝ), ∀ τe : ℝ, 0 < τe → τe ≤ τe₀ →
        ∀ (Klook : ℝ) (profileOrder rowContactOrder rowMomentOrder rowTailOrder : ℕ)
          (Re ae rowRadius rowThreshold rowCut CI Cweak Cop Cprofile Cmark : ℝ) (Cform : ℕ → ℝ)
          (rowCutConst rowPairConst rowTailConst rowPivotalConst rowSourceConst rowTraceConst
            rowSplitConst rowEnvelopeConst : ℝ),
        ∃ C > (0 : ℝ), ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → ∀ T : ℝ,
          EntryStanding L δ M c₀ K K' T
              Cb CopAbs Klook profileOrder Cop Cprofile Cmark Cform CI Cweak τe Re ae
              rowLoss rowDecay rowWindow rowPower rowWidth rowContactOrder rowMomentOrder rowTailOrder
              rowRadius rowThreshold rowCut rowCutConst rowPairConst rowTailConst rowPivotalConst
              rowSourceConst rowTraceConst rowSplitConst rowEnvelopeConst →
        ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
          entryS0 L ≤ flowTime L β → flowTime L β ≤ T → ∀ θ : UnitAddTorus (Fin 6),
          ((markedKernelHat L β θ).re ≤ C * ((1 + torusFreqNorm θ * corrLength L β) ^ (-4 + ε) + flowLambda L β ^ (min (3 / 5 : ℝ) 1 - ε))) ∧
          phi L β θ ≤ C * ((1 + min (torusFreqNorm θ * corrLength L β) (flowLambda L β ^ (-1 / 4 : ℝ))) ^
              (-2 + ε) + flowLambda L β ^ (3 / 5 : ℝ))))
    (h_fourier_mark_refined_boundary_form : ∀ (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (_hδ : δ ≤ 1e-8) (_hc₀ : 0 < c₀) (_hc₀₁ : c₀ ≤ 1),
        ∃ C : ℝ, 0 < C ∧ ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → ∀ T : ℝ,
          EntryHistory L δ M c₀ K K' T →
          ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L → entryS0 L ≤ flowTime L β →
            flowTime L β ≤ T →
            let d := flowLambda L β
            ∀ θ : UnitAddTorus (Fin 6),
            let f := fourierMark θ
            let 𝓑 := markedBlock L β (fun _ _ _ _ => 1) f
            let product (ω : Bond → Bool) :=
              let A := cluster ω 0
              (((A.encard : ℝ≥0∞).toReal : ℂ) * (conj (f A) * 𝓑 A))
            let energy := volumeBiased L β (fun A => (‖contactOperator L β f A‖₊ : ℝ≥0∞) ^ 2)
            Integrable product (percolationMeasure L β) ∧ energy < ⊤ ∧
            energy.toReal ≤ (clusterInner L β f 𝓑).re +
              C * d ^ (1/20 : ℝ) * (phi L β θ) ^ (99/100 : ℝ))
    (h_stopped_attachment_operator_approximation : ∀ (Cb CopAbs : ℝ) (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (_hδ : δ ≤ 1e-8) (_hc₀ : 0 < c₀) (_hc₀₁ : c₀ ≤ 1)
        (rowLoss rowDecay rowWindow rowPower rowWidth : ℝ),
        ∃ τe₀ > (0 : ℝ), ∀ τe : ℝ, 0 < τe → τe ≤ τe₀ →
        ∀ (Klook : ℝ) (profileOrder rowContactOrder rowMomentOrder rowTailOrder : ℕ)
          (Re ae rowRadius rowThreshold rowCut CI Cweak Cop Cprofile Cmark : ℝ) (Cform : ℕ → ℝ)
          (rowCutConst rowPairConst rowTailConst rowPivotalConst rowSourceConst rowTraceConst
            rowSplitConst rowEnvelopeConst : ℝ),
        ∃ C > (0 : ℝ), ∃ L₁ : ℕ, ∀ τ > (0 : ℝ), ∃ L₀ ≥ L₁, ∀ L : ℕ,
        open Classical in
        let Mark := Set (Fin 6 → ℤ) → ℂ
        let size (b : ℝ≥0) (f : Mark) := (volumeBiased L b (fun A => ‖f A‖ₑ ^ 2)) ^ (1 / 2 : ℝ)
        let op (b : ℝ≥0) (k : UnitAddTorus (Fin 6)) (F : Mark → Mark) : ℝ≥0∞ :=
          ⨆ f : clusterHilbert L b k, ⨆ (_ : size b f.1 ≤ 1), size b (F f.1)
        let B (b : ℝ≥0) := markedBlock L b (fun _ _ _ _ => 1)
        let hsB (b : ℝ≥0) (k : UnitAddTorus (Fin 6)) := volumeBiased L b (finLift fun A =>
          volumeBiased L b (finLift fun C =>
            ‖(∑' z : Fin 6 → ℤ, mFourier z k * markedContactKernel L b (fun _ _ _ _ => 1) A (C.image (· + z))) /
              ((flowG L b ^ 2 * chiReal L b * A.card * C.card : ℝ) : ℂ)‖ₑ ^ 2))
        let ψ (b : ℝ≥0) (k : UnitAddTorus (Fin 6)) := profilePsi
          (WithLp.toLp 2 (Pi.single (0 : Fin 6) (torusFreqNorm k * corrLength L b)))
        let err (b : ℝ≥0) k := op b k (fun f => B b f - (ψ b k ^ 2) • markProjection L b k f)
        let square (b : ℝ≥0) := ∑' (x : Fin 6 → ℤ) (y : Fin 6 → ℤ) (z : Fin 6 → ℤ),
          twoPoint L b x * twoPoint L b (y - x) * twoPoint L b (z - y) * twoPoint L b (-z)
        let ratio (b : ℝ≥0) := flowV L b ^ 2 * (square b).toReal / chiReal L b / flowLambda L b
        (L₀ ≤ L → ∀ T : ℝ, EntryStanding L δ M c₀ K K' T
            Cb CopAbs Klook profileOrder Cop Cprofile Cmark Cform CI Cweak τe Re ae
            rowLoss rowDecay rowWindow rowPower rowWidth rowContactOrder rowMomentOrder rowTailOrder
            rowRadius rowThreshold rowCut rowCutConst rowPairConst rowTailConst rowPivotalConst
            rowSourceConst rowTraceConst rowSplitConst rowEnvelopeConst → ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L → entryS0 L ≤ flowTime L β → flowTime L β ≤ T →
        square β < ⊤ ∧ Integrable (fun k => phi L β k ^ 4) (nuMeasure L β) ∧
        |ratio β - 1| ≤ τ ∧ ∀ k, err β k ≤ ENNReal.ofReal τ) ∧
        (L₁ ≤ L → (∀ T : ℝ, EntryStanding L δ M c₀ K K' T
            Cb CopAbs Klook profileOrder Cop Cprofile Cmark Cform CI Cweak τe Re ae
            rowLoss rowDecay rowWindow rowPower rowWidth rowContactOrder rowMomentOrder rowTailOrder
            rowRadius rowThreshold rowCut rowCutConst rowPairConst rowTailConst rowPivotalConst
            rowSourceConst rowTraceConst rowSplitConst rowEnvelopeConst) → ∀ ε > (0 : ℝ), ∃ t₀ : ℝ, ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
          t₀ ≤ flowTime L β → square β < ⊤ ∧ Integrable (fun k => phi L β k ^ 4) (nuMeasure L β) ∧
          |ratio β - 1| < ε ∧ ∀ k, err β k ≤ ENNReal.ofReal (ε / 2)) ∧
        (L₁ ≤ L → ∀ T : ℝ, EntryStanding L δ M c₀ K K' T
            Cb CopAbs Klook profileOrder Cop Cprofile Cmark Cform CI Cweak τe Re ae
            rowLoss rowDecay rowWindow rowPower rowWidth rowContactOrder rowMomentOrder rowTailOrder
            rowRadius rowThreshold rowCut rowCutConst rowPairConst rowTailConst rowPivotalConst
            rowSourceConst rowTraceConst rowSplitConst rowEnvelopeConst → ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L → entryS0 L ≤ flowTime L β → flowTime L β ≤ T →
        (∀ k, torusFreqNorm k * corrLength L β ≤ 2 * (flowLambda L β) ^ (-(1 / 128 : ℝ)) →
          err β k ≤ ENNReal.ofReal (C * (flowLambda L β) ^ (1 / 288 : ℝ))) ∧
        (∀ k, (flowLambda L β) ^ (-(1 / 128 : ℝ)) < torusFreqNorm k * corrLength L β →
          op β k (B β) ≤ ENNReal.ofReal (C * (flowLambda L β) ^ (1 / 288 : ℝ))) ∧
        (∀ k, op β k (B β) ≤ 33 / 32) ∧
        (∫⁻ k, hsB β k ∂nuMeasure L β) ≤ ENNReal.ofReal (C / flowG L β ^ 4)))
    (ς R : ℝ) (hς : 0 < ς) (hR : 0 < R) (τ k : ℝ) (hτ : 0 < τ) (hk : 0 < k) (Cb CopAbs : ℝ) (δ M c₀ : ℝ)
    (K K' : ℕ → ℝ) (hδ : δ ≤ 1e-8) (hc₀ : 0 < c₀) (hc₀₁ : c₀ ≤ 1)
    (rowLoss rowDecay rowWindow rowPower rowWidth : ℝ) :
    ∃ τe₀ > (0 : ℝ), ∀ τe : ℝ, 0 < τe → τe ≤ τe₀ →
    ∀ (Klook : ℝ) (profileOrder rowContactOrder rowMomentOrder rowTailOrder : ℕ)
      (Re ae rowRadius rowThreshold rowCut CI Cweak Cop Cprofile Cmark : ℝ) (Cform : ℕ → ℝ)
      (rowCutConst rowPairConst rowTailConst rowPivotalConst rowSourceConst rowTraceConst
        rowSplitConst rowEnvelopeConst : ℝ),
    ∃ C R₀ : ℝ, 0 < C ∧ 0 < R₀ ∧ ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → ∀ T : ℝ,
      EntryStanding L δ M c₀ K K' T
          Cb CopAbs Klook profileOrder Cop Cprofile Cmark Cform CI Cweak τe Re ae
          rowLoss rowDecay rowWindow rowPower rowWidth rowContactOrder rowMomentOrder rowTailOrder
          rowRadius rowThreshold rowCut rowCutConst rowPairConst rowTailConst rowPivotalConst
          rowSourceConst rowTraceConst rowSplitConst rowEnvelopeConst →
      ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L → entryS0 L ≤ flowTime L β →
        flowTime L β ≤ T →
        let d := flowLambda L β
        ∀ θ : UnitAddTorus (Fin 6),
        (∀ b : ℝ≥0, b ≤ β → flowTime L β - k * Real.log (1/d) ≤ flowTime L b →
          R₀ ≤ torusFreqNorm θ * corrLength L b → C * flowLambda L b ^ 2 ≤ phi L b θ →
          ‖markRayleigh L b θ‖ ≤ τ) ∧
        let w := torusFreqNorm θ * corrLength L β
        let q := (markedKernelHat L β θ).re
        let φ := phi L β θ
        (q ≤ C * ((1 + w) ^ (-4 + ς) + d ^ (1 - ς))) ∧
        (φ ≤ C * ((1 + min w (d ^ (-(1/4) : ℝ))) ^ (-2 + ς) + d ^ 2)) ∧
        (w ≤ R * d ^ (-(9/40) : ℝ) →
          q ≤ C * (1 + w) ^ (-4 + ς) ∧ φ ≤ C * (1 + w) ^ (-2 + ς)) := by
  obtain ⟨τ₀, hτ₀, τa, hτa, HA⟩ := (h_marked_and_two_point_fourier_envelopes Cb CopAbs δ M c₀ K K'
    hδ hc₀ hc₀₁ rowLoss rowDecay rowWindow rowPower rowWidth).1 (min ς (1 / 100))
    (lt_min hς (by norm_num))
  obtain ⟨τc, hτc, HC⟩ := aux25_contraction h_fourier_mark_refined_boundary_form
    h_stopped_attachment_operator_approximation Cb CopAbs δ M c₀ K K' hδ hc₀ hc₀₁ rowLoss rowDecay
    rowWindow rowPower rowWidth (min τ τ₀) (lt_min hτ hτ₀)
  refine ⟨min τa τc, lt_min hτa hτc, ?_⟩
  intro τe hτe0 hτe Klook profileOrder rowContactOrder rowMomentOrder rowTailOrder Re ae rowRadius
    rowThreshold rowCut CI Cweak Cop Cprofile Cmark Cform rowCutConst rowPairConst rowTailConst
    rowPivotalConst rowSourceConst rowTraceConst rowSplitConst rowEnvelopeConst
  obtain ⟨Cc, Rc, hCc, hRc, Lc, HCc⟩ := HC τe hτe0 (hτe.trans (min_le_right _ _)) Klook
    profileOrder rowContactOrder rowMomentOrder rowTailOrder Re ae rowRadius rowThreshold rowCut CI
    Cweak Cop Cprofile Cmark Cform rowCutConst rowPairConst rowTailConst rowPivotalConst
    rowSourceConst rowTraceConst rowSplitConst rowEnvelopeConst
  have hR'pos : 0 < max Rc 1 := lt_max_of_lt_right one_pos
  obtain ⟨C₁, hC₁, L₁, H1⟩ := HA τe hτe0 (hτe.trans (min_le_left _ _)) Klook profileOrder
    rowContactOrder rowMomentOrder rowTailOrder Re ae rowRadius rowThreshold rowCut CI Cweak Cop
    Cprofile Cmark Cform rowCutConst rowPairConst rowTailConst rowPivotalConst rowSourceConst
    rowTraceConst rowSplitConst rowEnvelopeConst 2 (max Rc 1) Cc two_pos hR'pos
    (lt_of_lt_of_le one_pos hCc)
  obtain ⟨Lw, Hw⟩ := aux25_window (M := M) (K := K) (K' := K') hδ hc₀ hc₀₁ hk
  obtain ⟨Ls, hLs⟩ := Auxiliary269.exists_entryJ_small hc₀ (one_pos : (0 : ℝ) < 1)
  have hCpos : 0 < Cc + C₁ * (2 + (1 + R) ^ 4 + 2 * (1 + R) ^ 2) := by
    have : 0 ≤ C₁ * (2 + (1 + R) ^ 4 + 2 * (1 + R) ^ 2) := by positivity
    linarith
  refine ⟨Cc + C₁ * (2 + (1 + R) ^ 4 + 2 * (1 + R) ^ 2), max Rc 1, hCpos, hR'pos,
    max (max Lc L₁) (max (max Lw Ls) 1), ?_⟩
  intro L hL T hES β hβ hs hT
  have hLc : Lc ≤ L := (le_max_left _ _).trans ((le_max_left _ _).trans hL)
  have hL1' : L₁ ≤ L := (le_max_right _ _).trans ((le_max_left _ _).trans hL)
  have hLw : Lw ≤ L := (le_max_left _ _).trans ((le_max_left _ _).trans
    ((le_max_right _ _).trans hL))
  have hLs' : Ls ≤ L := (le_max_right _ _).trans ((le_max_left _ _).trans
    ((le_max_right _ _).trans hL))
  have hL1 : 1 ≤ L := (le_max_right _ _).trans ((le_max_right _ _).trans hL)
  have hβ' : ENNReal.ofReal (β : ℝ) < criticalIntensity L := by simpa using hβ
  obtain ⟨hb1, hlam⟩ := Auxiliary269.lambda_le_of_stopped hL1 hES.1 hβ hs hT
  obtain ⟨-, hdpos, -, -⟩ := Auxiliary269.stopped_facts hL1 hβ hb1
  have hd1 : flowLambda L β ≤ 1 := hlam.trans (hLs L hLs' hL1)
  dsimp only
  intro θ
  refine ⟨?_, ?_⟩
  · intro b hbβ hwin hRb hφb
    have hbc : (b : ℝ≥0∞) < criticalIntensity L :=
      lt_of_le_of_lt (ENNReal.coe_le_coe.2 hbβ) hβ
    have hfb : flowTime L b ≤ flowTime L β :=
      Auxiliary269.flowTime_mono_real b.coe_nonneg (NNReal.coe_le_coe.2 hbβ) hβ'
    have hs2 := Hw L hLw T hES.1 β hβ hs hT b hwin
    have hCle : Cc ≤ Cc + C₁ * (2 + (1 + R) ^ 4 + 2 * (1 + R) ^ 2) :=
      le_add_of_nonneg_right (by positivity)
    have := HCc L hLc T hES b hbc hs2 (hfb.trans hT) θ ((le_max_left _ _).trans hRb)
      ((mul_le_mul_of_nonneg_right hCle (sq_nonneg _)).trans hφb)
    exact this.trans (min_le_left _ _)
  · have hprem : ∀ β' : ℝ≥0, (β' : ℝ≥0∞) < criticalIntensity L → entryS0 L ≤ flowTime L β' →
        flowTime L β' ≤ T → ∀ θ' : UnitAddTorus (Fin 6), ∀ s : ℝ≥0, s ≤ β' →
        entryS0 L / 2 ≤ flowTime L s →
        flowTime L β' - 2 * Real.log
          (max 1 (min (torusFreqNorm θ' * corrLength L β') (flowLambda L β' ^ (-1 / 4 : ℝ)) /
            max Rc 1)) ≤ flowTime L s →
        max Rc 1 ≤ torusFreqNorm θ' * corrLength L s →
        Cc * flowLambda L s ^ (2 : ℝ) ≤ phi L s θ' → ‖markRayleigh L s θ'‖ ≤ τ₀ := by
      intro β' hβ2 _ hT' θ' s hsβ hs2 _ hRs hφs
      have hsc : (s : ℝ≥0∞) < criticalIntensity L := lt_of_le_of_lt (ENNReal.coe_le_coe.2 hsβ) hβ2
      have hβ2' : ENNReal.ofReal (β' : ℝ) < criticalIntensity L := by simpa using hβ2
      have hfs : flowTime L s ≤ flowTime L β' :=
        Auxiliary269.flowTime_mono_real s.coe_nonneg (NNReal.coe_le_coe.2 hsβ) hβ2'
      rw [Real.rpow_two] at hφs
      exact (HCc L hLc T hES s hsc hs2 (hfs.trans hT') θ' ((le_max_left _ _).trans hRs)
        hφs).trans (min_le_right _ _)
    have H := H1 L hL1' T hES τ₀ hτ₀ le_rfl hprem β hβ hs hT θ
    obtain ⟨hq, hφ⟩ := H
    have e1 : min (2 : ℝ) 1 = 1 := by norm_num
    have e2 : (-1 / 4 : ℝ) = -(1 / 4) := by norm_num
    rw [e1] at hq
    rw [e2, Real.rpow_two] at hφ
    have hC : C₁ * (2 + (1 + R) ^ 4 + 2 * (1 + R) ^ 2) ≤
        Cc + C₁ * (2 + (1 + R) ^ 4 + 2 * (1 + R) ^ 2) := le_add_of_nonneg_left (by linarith)
    have hw0 : 0 ≤ torusFreqNorm θ * corrLength L β :=
      mul_nonneg (by unfold torusFreqNorm; positivity) (corrLength_nonneg _ _)
    exact aux25_envelopes_real hdpos hd1 hR.le hw0 (lt_min hς (by norm_num)) (min_le_left _ _)
      (min_le_right _ _) hC₁.le hC hq hφ

end Z6

end
