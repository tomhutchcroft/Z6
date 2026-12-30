module

public import Mathlib
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.Defs.Frontier
public import Z6.Defs.Sec6
public import Z6.Foundations.EntryParameters
public import Z6.Foundations.SquareDiagram
public import Z6.Defs.Sec3
public import Z6.Defs.Sec5
public import Z6.Combinatorics.PivotalMonotone
public import Z6.Defs.EntryStanding

/-!
# Stopped attachment operator approximation

The cycle profiles at order 0 follow from those at any order.
-/

public section

open MeasureTheory UnitAddTorus Filter
open scoped NNReal ENNReal Topology ComplexConjugate

namespace Z6

namespace StoppedAttachmentOperatorApproximationAlt

theorem aux22_cycle_profiles_zero {Klook : ℝ} {m : ℕ} {C Cmark : ℝ} {Cform : ℕ → ℝ} {L : ℕ}
    (h : EntryCycleProfiles Klook m C Cmark Cform L) :
    EntryCycleProfiles Klook 0 C Cmark Cform L := by
  intro β hβ hs ht
  have H := h β hβ hs ht
  exact ⟨H.1, H.2.1, H.2.2.1, H.2.2.2.1, H.2.2.2.2.1, H.2.2.2.2.2.1, H.2.2.2.2.2.2.1,
    fun m' hm => H.2.2.2.2.2.2.2 m' (hm.trans (Nat.zero_le _))⟩

theorem aux22_flowLambda_nonneg (L : ℕ) (β : ℝ) : 0 ≤ flowLambda L β := by
  unfold flowLambda continuumC4 flowV flowS xiSqReal zetaReal chiReal
  positivity

end StoppedAttachmentOperatorApproximationAlt

/-- Conditional form of `stopped_attachment_operator_approximation`: one hypothesis per input. -/
theorem stopped_attachment_operator_approximation_alt_of_inputs
    (h_stopped_coarse_operator_profile : ∀ (τ : ℝ) (_hτ : 0 < τ)
      (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (_hδ : δ ≤ 1e-8) (_hc₀ : 0 < c₀) (_hc₀₁ : c₀ ≤ 1)
      (Cb CopAbs Klook Cop : ℝ) (Cprofile Cmark : ℝ) (Cform : ℕ → ℝ),
    ∃ L₀ : ℕ, ∀ L ≥ L₀, ∀ T : ℝ,
      EntryHistory L δ M c₀ K K' T →
      EntryOperatorProfiles Cb CopAbs Klook Cop L →
      EntryCycleProfiles Klook 0 Cprofile Cmark Cform L →
      ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
      entryS0 L ≤ flowTime L β → flowTime L β ≤ T →
      open Classical in
      let err := F22.operatorProfileError L
      let square (b : ℝ≥0) := ∑' (x : Fin 6 → ℤ) (y : Fin 6 → ℤ) (z : Fin 6 → ℤ),
        twoPoint L b x * twoPoint L b (y - x) * twoPoint L b (z - y) * twoPoint L b (-z)
      let ratio (b : ℝ≥0) := flowV L b ^ 2 * (square b).toReal / chiReal L b / flowLambda L b
      square β < ⊤ ∧ Integrable (fun k => phi L β k ^ 4) (nuMeasure L β) ∧
      |ratio β - 1| ≤ τ ∧ ∀ k, err β k ≤ ENNReal.ofReal τ)
    (h_fixed_range_operator_profile_limit : ∀ (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (_hδ : δ ≤ 1e-8) (_hc₀ : 0 < c₀) (_hc₀₁ : c₀ ≤ 1)
      (Cb CopAbs Klook Cop : ℝ) (Cprofile Cmark : ℝ) (Cform : ℕ → ℝ),
    ∃ L₀ : ℕ, ∀ L ≥ L₀, (∀ T : ℝ, EntryHistory L δ M c₀ K K' T) →
      EntryOperatorProfiles Cb CopAbs Klook Cop L →
      EntryCycleProfiles Klook 0 Cprofile Cmark Cform L →
      open Classical in
      let err := F22.operatorProfileError L
      let square (b : ℝ≥0) := ∑' (x : Fin 6 → ℤ) (y : Fin 6 → ℤ) (z : Fin 6 → ℤ),
        twoPoint L b x * twoPoint L b (y - x) * twoPoint L b (z - y) * twoPoint L b (-z)
      let ratio (b : ℝ≥0) := flowV L b ^ 2 * (square b).toReal / chiReal L b / flowLambda L b
      ∀ ε > (0 : ℝ), ∃ t₀ : ℝ, ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
        t₀ ≤ flowTime L β → square β < ⊤ ∧ Integrable (fun k => phi L β k ^ 4) (nuMeasure L β) ∧
        |ratio β - 1| < ε ∧ ∀ k, err β k ≤ ENNReal.ofReal (ε / 2))
    (h_wide_ball_operator_profile : ∀ (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (_hδ : δ ≤ 1e-8) (_hc₀ : 0 < c₀) (_hc₀₁ : c₀ ≤ 1)
      (Cb CopAbs Klook Cop : ℝ) (Cprofile Cmark : ℝ) (Cform : ℕ → ℝ),
    ∃ C > (0 : ℝ), ∃ L₀ : ℕ, ∀ L ≥ L₀, ∀ T : ℝ,
      EntryHistory L δ M c₀ K K' T →
      EntryOperatorProfiles Cb CopAbs Klook Cop L →
      EntryCycleProfiles Klook 0 Cprofile Cmark Cform L →
      ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
      entryS0 L ≤ flowTime L β → flowTime L β ≤ T →
      open Classical in
      let err := F22.operatorProfileError L
      ∀ k, torusFreqNorm k * corrLength L β ≤ 2 * (flowLambda L β) ^ (-(1 / 128 : ℝ)) →
        err β k ≤ ENNReal.ofReal (C * (flowLambda L β) ^ (1 / 288 : ℝ)))
    (h_wide_ball_operator_tail : ∀ (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (_hδ : δ ≤ 1e-8) (_hc₀ : 0 < c₀) (_hc₀₁ : c₀ ≤ 1)
      (Cb CopAbs Klook Cop : ℝ) (Cprofile Cmark : ℝ) (Cform : ℕ → ℝ),
    ∃ C > (0 : ℝ), ∃ L₀ : ℕ, ∀ L ≥ L₀, ∀ T : ℝ,
      EntryHistory L δ M c₀ K K' T →
      EntryOperatorProfiles Cb CopAbs Klook Cop L →
      EntryCycleProfiles Klook 0 Cprofile Cmark Cform L →
      ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
      entryS0 L ≤ flowTime L β → flowTime L β ≤ T →
      open Classical in
      let op := F22.clusterOperatorNorm L
      let B (b : ℝ≥0) := markedBlock L b (fun _ _ _ _ => 1)
      ∀ k, (flowLambda L β) ^ (-(1 / 128 : ℝ)) < torusFreqNorm k * corrLength L β →
        op β k (B β) ≤ ENNReal.ofReal (C * (flowLambda L β) ^ (1 / 288 : ℝ)))
    (h_global_operator_norm_and_square_integral : ∀ (Cb CopAbs : ℝ) (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (_hδ : δ ≤ 1e-8) (_hc₀ : 0 < c₀) (_hc₀₁ : c₀ ≤ 1)
      (rowLoss rowDecay rowWindow rowPower rowWidth : ℝ),
      ∃ τe₀ > (0 : ℝ), ∀ τe : ℝ, 0 < τe → τe ≤ τe₀ →
      ∀ (Klook : ℝ) (profileOrder rowContactOrder rowMomentOrder rowTailOrder : ℕ)
        (Re ae rowRadius rowThreshold rowCut CI Cweak Cop Cprofile Cmark : ℝ) (Cform : ℕ → ℝ)
        (rowCutConst rowPairConst rowTailConst rowPivotalConst rowSourceConst rowTraceConst
          rowSplitConst rowEnvelopeConst : ℝ),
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
      let hsB (b : ℝ≥0) (k : UnitAddTorus (Fin 6)) := volumeBiased L b (finLift fun A =>
        volumeBiased L b (finLift fun C =>
          ‖(∑' z : Fin 6 → ℤ, mFourier z k * markedContactKernel L b (fun _ _ _ _ => 1) A (C.image (· + z))) /
            ((flowG L b ^ 2 * chiReal L b * A.card * C.card : ℝ) : ℂ)‖ₑ ^ 2))
      (∀ k, op β k (B β) ≤ 33 / 32) ∧
      (∫⁻ k, hsB β k ∂nuMeasure L β) ≤ ENNReal.ofReal (C / flowG L β ^ 4))
(Cb CopAbs : ℝ) (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (hδ : δ ≤ 1e-8) (hc₀ : 0 < c₀) (hc₀₁ : c₀ ≤ 1)
    (rowLoss rowDecay rowWindow rowPower rowWidth : ℝ) :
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
    (∫⁻ k, hsB β k ∂nuMeasure L β) ≤ ENNReal.ofReal (C / flowG L β ^ 4)) := by
  obtain ⟨τe₀, hτe₀, hG⟩ := h_global_operator_norm_and_square_integral Cb CopAbs δ M c₀ K K' hδ hc₀ hc₀₁
    rowLoss rowDecay rowWindow rowPower rowWidth
  refine ⟨τe₀, hτe₀, ?_⟩
  intro τe hτe hτele Klook profileOrder rowContactOrder rowMomentOrder rowTailOrder
    Re ae rowRadius rowThreshold rowCut CI Cweak Cop Cprofile Cmark Cform
    rowCutConst rowPairConst rowTailConst rowPivotalConst rowSourceConst rowTraceConst
    rowSplitConst rowEnvelopeConst
  obtain ⟨CG, hCG, LG, hLG⟩ := hG τe hτe hτele Klook profileOrder rowContactOrder rowMomentOrder
    rowTailOrder Re ae rowRadius rowThreshold rowCut CI Cweak Cop Cprofile Cmark Cform
    rowCutConst rowPairConst rowTailConst rowPivotalConst rowSourceConst rowTraceConst
    rowSplitConst rowEnvelopeConst
  obtain ⟨Cw, hCw, Lw, hLw⟩ := h_wide_ball_operator_profile δ M c₀ K K' hδ hc₀ hc₀₁ Cb CopAbs Klook Cop Cprofile Cmark Cform
  obtain ⟨Ct, hCt, Lt, hLt⟩ := h_wide_ball_operator_tail δ M c₀ K K' hδ hc₀ hc₀₁ Cb CopAbs Klook Cop Cprofile Cmark Cform
  obtain ⟨Lf, hLf⟩ := h_fixed_range_operator_profile_limit δ M c₀ K K' hδ hc₀ hc₀₁ Cb CopAbs Klook Cop Cprofile Cmark Cform
  refine ⟨max (max Cw Ct) CG, lt_of_lt_of_le hCG (le_max_right _ _),
    max (max Lw Lt) (max LG Lf), ?_⟩
  intro τ hτ
  obtain ⟨Lc, hLc⟩ := h_stopped_coarse_operator_profile τ hτ δ M c₀ K K' hδ hc₀ hc₀₁ Cb CopAbs Klook Cop Cprofile Cmark Cform
  refine ⟨max (max (max Lw Lt) (max LG Lf)) Lc, le_max_left _ _, ?_⟩
  intro L Mark size op B hsB ψ err square ratio
  refine ⟨?_, ?_, ?_⟩
  · intro hL T hES β hβ h1 h2
    have hLc' : Lc ≤ L := (le_max_right _ _).trans hL
    exact hLc L hLc' T hES.1 hES.2.2.2.2.1
      (StoppedAttachmentOperatorApproximationAlt.aux22_cycle_profiles_zero hES.2.2.2.2.2.2.2)
      β hβ h1 h2
  · intro hL hES ε hε
    have hLf' : Lf ≤ L :=
      ((le_max_right _ _).trans (le_max_right _ _)).trans hL
    have hES0 := hES 0
    exact hLf L hLf' (fun T => (hES T).1) hES0.2.2.2.2.1
      (StoppedAttachmentOperatorApproximationAlt.aux22_cycle_profiles_zero hES0.2.2.2.2.2.2.2)
      ε hε
  · intro hL T hES β hβ h1 h2
    have hL' : max (max Lw Lt) (max LG Lf) ≤ L := hL
    have hwL : Lw ≤ L := ((le_max_left _ _).trans (le_max_left _ _)).trans hL'
    have htL : Lt ≤ L := ((le_max_right _ _).trans (le_max_left _ _)).trans hL'
    have hgL : LG ≤ L := ((le_max_left _ _).trans (le_max_right _ _)).trans hL'
    have hcyc := StoppedAttachmentOperatorApproximationAlt.aux22_cycle_profiles_zero
      hES.2.2.2.2.2.2.2
    have hlam := StoppedAttachmentOperatorApproximationAlt.aux22_flowLambda_nonneg L (β : ℝ)
    have hpow : 0 ≤ (flowLambda L β) ^ (1 / 288 : ℝ) := Real.rpow_nonneg hlam _
    have hC1 : Cw ≤ max (max Cw Ct) CG := (le_max_left _ _).trans (le_max_left _ _)
    have hC2 : Ct ≤ max (max Cw Ct) CG := (le_max_right _ _).trans (le_max_left _ _)
    have hC3 : CG ≤ max (max Cw Ct) CG := le_max_right _ _
    have hg := hLG L hgL T hES β hβ h1 h2
    refine ⟨?_, ?_, hg.1, ?_⟩
    · intro k hk
      exact (hLw L hwL T hES.1 hES.2.2.2.2.1 hcyc β hβ h1 h2 k hk).trans
        (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hC1 hpow))
    · intro k hk
      exact (hLt L htL T hES.1 hES.2.2.2.2.1 hcyc β hβ h1 h2 k hk).trans
        (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hC2 hpow))
    · refine hg.2.trans (ENNReal.ofReal_le_ofReal ?_)
      exact div_le_div_of_nonneg_right hC3 (by positivity)

end Z6
