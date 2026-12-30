module

public import Mathlib
public import Z6.Defs.Frontier
public import Z6.Defs.Sec6
public import Z6.Foundations.EntryParameters
public import Z6.Defs.Sec3
public import Z6.Defs.Sec5
public import Z6.Defs.Sec7
public import Z6.Defs.Sec9
public import Z6.Defs.Sec10
public import Z6.Combinatorics.PivotalMonotone
public import Z6.External.Russo
public import Z6.Foundations.SquareDiagram
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.Defs.EntryStanding
import Z6.Foundations.FlowVariables
import Z6.Foundations.TwoPoint
import Z6.Bridge.Sharpness

/-!
# Final Fourier envelopes and contraction

Assembles the three inputs (exponent-two envelopes, variance thresholds, centered contraction)
with a common tolerance and a common constant.
-/

public section

open Classical
open MeasureTheory UnitAddTorus Filter
open scoped NNReal ENNReal Topology ComplexConjugate

namespace Z6

private theorem aux25_final_env_intensity_pos {L : ℕ} (hL : 1 ≤ L) {b : ℝ≥0}
    (hs : entryS0 L ≤ flowTime L b) : 0 < b := by
  by_contra! h
  have hz : b = 0 := le_antisymm h zero_le
  have ht : flowTime L 0 = 0 := by
    simp [flowTime, chiReal, Bridge.susceptibility_eq_chi,
      PercLib.Percolation.Bond.chi_intensity_zero]
  have hspos : 0 < entryS0 L := by
    rw [entryS0]
    exact pow_pos (zero_lt_one.trans_le (one_le_entryR hL)) _
  subst hz
  have hs' : entryS0 L ≤ flowTime L 0 := by simpa using hs
  rw [ht] at hs'
  exact hspos.not_ge hs'

private theorem aux25_final_env_scale {a X C₁ C : ℝ} (hX : 0 ≤ X) (h : a ≤ C₁ * X) (hC : C₁ ≤ C) :
    a ≤ C * X :=
  h.trans (mul_le_mul_of_nonneg_right hC hX)

theorem final_fourier_envelopes_and_contraction_of_inputs
    (h_fourier_envelopes_exponent_two : ∀ (ς R : ℝ) (_ : 0 < ς) (_ : 0 < R) (τ k : ℝ) (_ : 0 < τ) (_ : 0 < k) (Cb CopAbs : ℝ) (δ M c₀ : ℝ)
    (K K' : ℕ → ℝ) (_ : δ ≤ 1e-8) (_ : 0 < c₀) (_ : c₀ ≤ 1)
    (rowLoss rowDecay rowWindow rowPower rowWidth : ℝ),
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
          q ≤ C * (1 + w) ^ (-4 + ς) ∧ φ ≤ C * (1 + w) ^ (-2 + ς)))
    (h_fourier_variance_thresholds : ∀ (Cb CopAbs : ℝ) (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (_ : δ ≤ 1e-8) (_ : 0 < c₀) (_ : c₀ ≤ 1)
    (rowLoss rowDecay rowWindow rowPower rowWidth : ℝ),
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
        (d ^ 2 ≤ phi L β θ → ‖markRayleigh L β θ‖ ≤ 1 + δ) ∧
        (phi L β θ < d ^ 2 → markVariance L β θ ≤ ENNReal.ofReal (C * d ^ 2)))
    (h_centered_contact_contraction : ∀ (τ C₀ : ℝ) (_ : 0 < τ) (_ : 0 < C₀) (Cb CopAbs : ℝ) (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (_ : δ ≤ 1e-8)
    (_ : 0 < c₀) (_ : c₀ ≤ 1) (rowLoss rowDecay rowWindow rowPower rowWidth : ℝ),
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
    (ς R : ℝ) (hς : 0 < ς) (hR : 0 < R) (τ C₀ : ℝ) (hτ : 0 < τ) (hC₀ : 0 < C₀) (Cb CopAbs : ℝ)
    (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (hδ : δ ≤ 1e-8) (hc₀ : 0 < c₀) (hc₀₁ : c₀ ≤ 1)
    (rowLoss rowDecay rowWindow rowPower rowWidth : ℝ) :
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
        let w := torusFreqNorm θ * corrLength L β
        let q := (markedKernelHat L β θ).re
        let φ := phi L β θ
        (q ≤ C * ((1 + w) ^ (-4 + ς) + d ^ (1 - ς))) ∧
        (φ ≤ C * ((1 + min w (d ^ (-(1/4) : ℝ))) ^ (-2 + ς) + d ^ 2)) ∧
        (w ≤ R * d ^ (-(9/40) : ℝ) →
          q ≤ C * (1 + w) ^ (-4 + ς) ∧ φ ≤ C * (1 + w) ^ (-2 + ς)) ∧
        (d ^ 2 ≤ phi L β θ → ‖markRayleigh L β θ‖ ≤ 1 + δ) ∧
        (phi L β θ < d ^ 2 → markVariance L β θ ≤ ENNReal.ofReal (C * d ^ 2)) ∧
        ∀ N : Set (Fin 6 → ℤ) → ℂ,
          IsCovariant θ N →
          eLpNorm (fun p : Set (Fin 6 → ℤ) × (Fin 6 → ℤ) => N p.1) ⊤
            (rootedLaw L β) ≤ ENNReal.ofReal (C₀ / flowG L β) →
          clusterInner L β (fourierMark θ) N = 0 →
          let A := volumeBiased L β (fun B => (‖N B‖₊ : ℝ≥0∞) ^ 2)
          A ≤ ENNReal.ofReal d →
          volumeBiased L β (fun B => (‖contactOperator L β N B‖₊ : ℝ≥0∞) ^ 2) ≤
            ENNReal.ofReal τ * A + ENNReal.ofReal (C * d ^ (1 + 1/40 : ℝ)) := by
  obtain ⟨t1, ht1, H1⟩ := h_fourier_envelopes_exponent_two ς R hς hR τ 1 hτ one_pos Cb CopAbs δ M c₀
    K K' hδ hc₀ hc₀₁ rowLoss rowDecay rowWindow rowPower rowWidth
  obtain ⟨t2, ht2, H2⟩ := h_fourier_variance_thresholds Cb CopAbs δ M c₀ K K' hδ hc₀ hc₀₁
    rowLoss rowDecay rowWindow rowPower rowWidth
  obtain ⟨t3, ht3, H3⟩ := h_centered_contact_contraction τ C₀ hτ hC₀ Cb CopAbs δ M c₀ K K' hδ hc₀
    hc₀₁ rowLoss rowDecay rowWindow rowPower rowWidth
  refine ⟨min (min t1 t2) t3, lt_min (lt_min ht1 ht2) ht3, ?_⟩
  intro τe hτe0 hτe Klook profileOrder rowContactOrder rowMomentOrder rowTailOrder Re ae rowRadius
    rowThreshold rowCut CI Cweak Cop Cprofile Cmark Cform rowCutConst rowPairConst rowTailConst
    rowPivotalConst rowSourceConst rowTraceConst rowSplitConst rowEnvelopeConst
  have e1 : τe ≤ t1 := hτe.trans ((min_le_left _ _).trans (min_le_left _ _))
  have e2 : τe ≤ t2 := hτe.trans ((min_le_left _ _).trans (min_le_right _ _))
  have e3 : τe ≤ t3 := hτe.trans (min_le_right _ _)
  obtain ⟨C1, R₀, hC1, -, L1, K1⟩ := H1 τe hτe0 e1 Klook profileOrder rowContactOrder rowMomentOrder
    rowTailOrder Re ae rowRadius rowThreshold rowCut CI Cweak Cop Cprofile Cmark Cform rowCutConst
    rowPairConst rowTailConst rowPivotalConst rowSourceConst rowTraceConst rowSplitConst
    rowEnvelopeConst
  obtain ⟨C2, hC2, L2, K2⟩ := H2 τe hτe0 e2 Klook profileOrder rowContactOrder rowMomentOrder
    rowTailOrder Re ae rowRadius rowThreshold rowCut CI Cweak Cop Cprofile Cmark Cform rowCutConst
    rowPairConst rowTailConst rowPivotalConst rowSourceConst rowTraceConst rowSplitConst
    rowEnvelopeConst
  obtain ⟨C3, hC3, L3, K3⟩ := H3 τe hτe0 e3 Klook profileOrder rowContactOrder rowMomentOrder
    rowTailOrder Re ae rowRadius rowThreshold rowCut CI Cweak Cop Cprofile Cmark Cform rowCutConst
    rowPairConst rowTailConst rowPivotalConst rowSourceConst rowTraceConst rowSplitConst
    rowEnvelopeConst
  refine ⟨max (max C1 C2) C3, lt_max_of_lt_left (lt_max_of_lt_left hC1),
    max (max (max L1 L2) L3) 1, ?_⟩
  intro L hL T hT β hβ hs hT'
  have hL1 : L1 ≤ L := le_trans (le_trans (le_max_left _ _) (le_max_left _ _))
    (le_trans (le_max_left _ _) hL)
  have hL2 : L2 ≤ L := le_trans (le_trans (le_max_right _ _) (le_max_left _ _))
    (le_trans (le_max_left _ _) hL)
  have hL3 : L3 ≤ L := le_trans (le_max_right _ _) (le_trans (le_max_left _ _) hL)
  have hL0 : 1 ≤ L := le_trans (le_max_right _ _) hL
  have hbpos := aux25_final_env_intensity_pos hL0 hs
  have hd : 0 < flowLambda L β :=
    flowLambda_pos hL0 (NNReal.coe_pos.2 hbpos) (by rwa [ENNReal.ofReal_coe_nnreal])
  have hc1 : C1 ≤ max (max C1 C2) C3 := le_trans (le_max_left _ _) (le_max_left _ _)
  have hc2 : C2 ≤ max (max C1 C2) C3 := le_trans (le_max_right _ _) (le_max_left _ _)
  have hc3 : C3 ≤ max (max C1 C2) C3 := le_max_right _ _
  have A1 := K1 L hL1 T hT β hβ hs hT'
  have A2 := K2 L hL2 T hT β hβ hs hT'
  have A3 := K3 L hL3 T hT β hβ hs hT'
  dsimp only at A1 A2 A3 ⊢
  intro θ
  have B1 := A1 θ
  have B2 := A2 θ
  have B3 := A3 θ
  obtain ⟨-, hq, hφ, hw⟩ := B1
  obtain ⟨hr, hv⟩ := B2
  set C := max (max C1 C2) C3 with hCdef
  have hw0 : 0 ≤ torusFreqNorm θ * corrLength L β :=
    mul_nonneg (by unfold torusFreqNorm; positivity) (corrLength_nonneg _ _)
  have hdp : ∀ r : ℝ, 0 ≤ flowLambda L β ^ r := fun r => Real.rpow_nonneg hd.le r
  have hC0 : 0 ≤ C := (hC1.le.trans hc1)
  refine ⟨aux25_final_env_scale (by have := hdp (1 - ς); positivity) hq hc1, ?_, ?_, hr, ?_, ?_⟩
  · refine aux25_final_env_scale ?_ hφ hc1
    have : 0 ≤ min (torusFreqNorm θ * corrLength L β) (flowLambda L β ^ (-(1/4) : ℝ)) :=
      le_min hw0 (hdp _)
    positivity
  · intro h
    obtain ⟨a, b⟩ := hw h
    exact ⟨aux25_final_env_scale (by positivity) a hc1, aux25_final_env_scale (by positivity) b hc1⟩
  · intro h
    refine (hv h).trans (ENNReal.ofReal_le_ofReal ?_)
    exact mul_le_mul_of_nonneg_right hc2 (by positivity)
  · intro N hN hnorm hcl hA
    have h3 := B3 N hN hnorm hcl hA
    refine h3.trans (add_le_add_right (ENNReal.ofReal_le_ofReal ?_) _)
    exact mul_le_mul_of_nonneg_right hc3 (hdp _)

end Z6
