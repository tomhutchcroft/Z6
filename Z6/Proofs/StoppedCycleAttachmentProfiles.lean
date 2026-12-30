module

public import Mathlib
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.Defs.Frontier
public import Z6.Defs.Sec6
public import Z6.Foundations.EntryParameters
public import Z6.Foundations.SquareDiagram
public import Z6.Defs.Sec9
public import Z6.Defs.Sec10
public import Z6.Combinatorics.PivotalOrder
public import Z6.Defs.EntryStanding
public import Z6.Defs.Sec3
public import Z6.Defs.Sec5
public import Z6.Defs.Sec7
public import Z6.Combinatorics.PivotalMonotone
public import Z6.External.Russo
public import Z6.Defs.Sec8
import Z6.Foundations.FlowVariables
import Z6.Proofs.LargeContactLowFrequencyCap

/-! # Stopped cycle attachment profiles -/

public section

open MeasureTheory UnitAddTorus Filter Classical
open scoped NNReal ENNReal Topology ComplexConjugate

namespace Z6

-- The polynomial order only limits the tests in the last entry clause.
private theorem aux26_cycleProfiles_of_le {Klook Cprofile Cmark : ℝ} {Cform : ℕ → ℝ}
    {L m n : ℕ} (hmn : m ≤ n)
    (h : EntryCycleProfiles Klook n Cprofile Cmark Cform L) :
    EntryCycleProfiles Klook m Cprofile Cmark Cform L := by
  intro β hβ hstart hstop
  obtain ⟨hlook, hfin, hint, hrate, hone, hthree, herr, hforms⟩ := h β hβ hstart hstop
  exact ⟨hlook, hfin, hint, hrate, hone, hthree, herr, fun k hk => hforms k (hk.trans hmn)⟩

/-- The contraction tolerance is fixed small before the entry constants: ∃ τe₀ precedes them, as in
the continuation.
The hypothesis `1 ≤ profileOrder` is needed because the order-one Phi-ratio uses `EntryCycleProfiles
Klook 1`, which `EntryCycleProfiles Klook profileOrder` gives only for `1 ≤ profileOrder`. -/
theorem stopped_cycle_attachment_profiles_of_inputs
    (h_unmarked_cycle_attachment_profiles :
      ∀ (Cb CopAbs : ℝ) (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (_hδ : δ ≤ 1e-8) (_hc₀ : 0 < c₀) (_hc₀₁ : c₀ ≤ 1)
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
          let ψ (b : ℝ≥0) (k : UnitAddTorus (Fin 6)) := profilePsi
            (WithLp.toLp 2 (Pi.single (0 : Fin 6) (torusFreqNorm k * corrLength L b)))
          let err (b : ℝ≥0) k := op b k (fun f => B b f - (ψ b k ^ 2) • markProjection L b k f)
          let d := flowLambda L β
          let Ω := d ^ (-(1 / 1000000 : ℝ))
          (∀ θ : UnitAddTorus (Fin 6), torusFreqNorm θ * corrLength L β ≤ 2 * Ω →
          let ω (b : ℝ) := (∑' z, (sigmaLaw L b z : ℂ) • mFourier z θ).re
          let a (b : ℝ) := ω b / phi L b.toNNReal θ ^ 2
          Summable (fun z => (sigmaLaw L β z : ℂ) • mFourier z θ) ∧
          err β θ < ⊤ ∧ |(phi L β θ)⁻¹ - 1 - (torusFreqNorm θ * corrLength L β) ^ 2 / 12| + |a β - 1| + (err β θ).toReal ≤ C * d ^ (2 / 100000 : ℝ) ∧
          markVariance L β θ ≤ ENNReal.ofReal (C * d ^ (3 / 5 - 4 / 1000000 : ℝ))))
    (h_marked_kernel_ratio_profile :
      ∀ (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (_hδ : δ ≤ 1e-8) (_hc₀ : 0 < c₀) (_hc₀₁ : c₀ ≤ 1)
          (Cb CopAbs Klook Cop : ℝ) (Cprofile Cmark : ℝ) (Cform : ℕ → ℝ),
        ∃ C > (0 : ℝ), ∃ L₀ : ℕ, ∀ L ≥ L₀, ∀ T : ℝ,
          EntryHistory L δ M c₀ K K' T →
          EntryOperatorProfiles Cb CopAbs Klook Cop L →
          EntryCycleProfiles Klook 0 Cprofile Cmark Cform L →
          ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
          entryS0 L ≤ flowTime L β → flowTime L β ≤ T →
          let d := flowLambda L β
          let Ω := d ^ (-(1 / 1000000 : ℝ))
          let H := Real.log (1 / d)
          ∀ θ : UnitAddTorus (Fin 6), torusFreqNorm θ * corrLength L β ≤ 2 * Ω →
          let R (b : ℝ) := (markedKernelHat L b.toNNReal θ).re / phi L b.toNNReal θ ^ 2
          (∀ b : ℝ≥0, b ≤ β → flowTime L β - H ≤ flowTime L b →
              Ω ^ (-2 : ℤ) / C ≤ phi L b θ ∧ |timeDeriv L R b| ≤ C * Ω ^ 4 * Real.sqrt d) ∧
          (∀ y : ℝ≥0, y ≤ β → flowTime L y = flowTime L β - H →
              |R y - 1| ≤ C * Ω ^ 2 * d / flowG L β ^ 2) ∧
          |R β - 1| ≤ C * d ^ (1 / 32 : ℝ))
    (h_twice_volume_marked_ratio_profile :
      ∀ (Cb CopAbs : ℝ) (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (_hδ : δ ≤ 1e-8) (_hc₀ : 0 < c₀) (_hc₀₁ : c₀ ≤ 1)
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
          let d := flowLambda L β
          let Ω := d ^ (-(1 / 1000000 : ℝ))
          let H := Real.log (1 / d)
          ∀ θ : UnitAddTorus (Fin 6), torusFreqNorm θ * corrLength L β ≤ 2 * Ω →
          let ψ := F22.psiAtFrequency L β
          let Φ (b : ℝ) := volumeBiased L b.toNNReal fun A =>
            ENNReal.ofReal (normalizedVolume L b.toNNReal A ^ 2 * ‖fourierMark θ A‖ ^ 2)
          let Y (b : ℝ) := (Φ b).toReal / phi L b.toNNReal θ ^ 2
          let u := normalizedMark L β θ
          let p (n : ℕ) := clusterInner L β u (fun A => (normalizedVolume L β A ^ n : ℂ) * u A)
          (∀ n ∈ [1, 2], Integrable (fun q => conj (u q.1) * (normalizedVolume L β q.1 ^ n : ℂ) * u q.1)
            (rootedLaw L β)) ∧
          (∀ b : ℝ≥0, b ≤ β → flowTime L β - H ≤ flowTime L b → Φ b < ⊤ ∧
            |timeDeriv L Y b + Y b - 1 - 2 * phi L b θ ^ 2| ≤
              C * (Ω ^ 6 * d ^ (1 / 600 : ℝ) + d ^ (1 / 32 : ℝ))) ∧
          |Y β - 1 - 2 * ψ θ| ≤ C * d ^ (2 / 100000 : ℝ) ∧
          ‖p 1 - (ψ θ : ℂ)‖ + ‖p 2 - (ψ θ * (1 + 2 * ψ θ) : ℝ)‖ ≤
            C * d ^ (2 / 100000 : ℝ))
    (h_three_mark_product_profile :
      ∀ (Cb CopAbs : ℝ) (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (_hδ : δ ≤ 1e-8) (_hc₀ : 0 < c₀) (_hc₀₁ : c₀ ≤ 1)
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
          let d := flowLambda L β
          let Ω := d ^ (-(1 / 1000000 : ℝ))
          let ψ := F22.psiAtFrequency L β
          ∀ k : Fin 3 → UnitAddTorus (Fin 6), ∑ i, k i = 0 →
          (∀ i, torusFreqNorm (k i) * corrLength L β ≤ 2 * Ω) →
          let Q (b : ℝ≥0) := volumeBiasedComplex L b (fun _ A =>
            (normalizedVolume L b A : ℂ) * ∏ i, fourierMark (k i) A)
          Integrable (fun q => (normalizedVolume L β q.1 : ℂ) * ∏ i, fourierMark (k i) q.1)
            (rootedLaw L β) ∧
          ‖Q β - (∏ i, ψ (k i) : ℝ)‖ ≤ C * d ^ (2 / 100000 : ℝ))
    (h_square_diagram_profile_rate :
      ∀ (Cb CopAbs : ℝ) (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (_hδ : δ ≤ 1e-8) (_hc₀ : 0 < c₀) (_hc₀₁ : c₀ ≤ 1)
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
          let square (b : ℝ≥0) := ∑' (x : Fin 6 → ℤ) (y : Fin 6 → ℤ) (z : Fin 6 → ℤ),
            twoPoint L b x * twoPoint L b (y - x) * twoPoint L b (z - y) * twoPoint L b (-z)
          let Δ (b : ℝ≥0) := flowV L b ^ 2 * (square b).toReal / chiReal L b
          square β < ⊤ ∧ |Δ β / flowLambda L β - 1| ≤ C * flowLambda L β ^ (1 / 4000000 : ℝ))
    (Cb CopAbs : ℝ) (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (hδ : δ ≤ 1e-8) (hc₀ : 0 < c₀) (hc₀₁ : c₀ ≤ 1)
    (rowLoss rowDecay rowWindow rowPower rowWidth : ℝ) :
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
    square β < ⊤ ∧ |Δ β / flowLambda L β - 1| ≤ C * d ^ (1 / 4000000 : ℝ) := by
  obtain ⟨τu, hτu, hu⟩ := h_unmarked_cycle_attachment_profiles Cb CopAbs δ M c₀ K K' hδ hc₀ hc₀₁
    rowLoss rowDecay rowWindow rowPower rowWidth
  obtain ⟨τΦ, hτΦ, hΦ⟩ := h_twice_volume_marked_ratio_profile Cb CopAbs δ M c₀ K K' hδ hc₀ hc₀₁
    rowLoss rowDecay rowWindow rowPower rowWidth
  obtain ⟨τ₃, hτ₃, h₃⟩ := h_three_mark_product_profile Cb CopAbs δ M c₀ K K' hδ hc₀ hc₀₁
    rowLoss rowDecay rowWindow rowPower rowWidth
  obtain ⟨τs, hτs, hs⟩ := h_square_diagram_profile_rate Cb CopAbs δ M c₀ K K' hδ hc₀ hc₀₁
    rowLoss rowDecay rowWindow rowPower rowWidth
  refine ⟨min τu (min τΦ (min τ₃ τs)), lt_min hτu (lt_min hτΦ (lt_min hτ₃ hτs)), ?_⟩
  intro τe hτe hτe₀ Klook profileOrder rowContactOrder rowMomentOrder rowTailOrder
    Re ae rowRadius rowThreshold rowCut CI Cweak Cop Cprofile Cmark Cform
    rowCutConst rowPairConst rowTailConst rowPivotalConst rowSourceConst rowTraceConst
    rowSplitConst rowEnvelopeConst hOrder
  simp only [le_min_iff] at hτe₀
  obtain ⟨hτeu, hτeΦ, hτe₃, hτes⟩ := hτe₀
  obtain ⟨Cu, hCu, Lu, hu⟩ := hu τe hτe hτeu Klook profileOrder rowContactOrder rowMomentOrder
    rowTailOrder Re ae rowRadius rowThreshold rowCut CI Cweak Cop Cprofile Cmark Cform
    rowCutConst rowPairConst rowTailConst rowPivotalConst rowSourceConst rowTraceConst
    rowSplitConst rowEnvelopeConst
  obtain ⟨Cq, hCq, Lq, hq⟩ :=
    h_marked_kernel_ratio_profile δ M c₀ K K' hδ hc₀ hc₀₁ Cb CopAbs Klook Cop Cprofile Cmark Cform
  obtain ⟨CΦ, hCΦ, LΦ, hΦ⟩ := hΦ τe hτe hτeΦ Klook profileOrder rowContactOrder rowMomentOrder
    rowTailOrder Re ae rowRadius rowThreshold rowCut CI Cweak Cop Cprofile Cmark Cform
    rowCutConst rowPairConst rowTailConst rowPivotalConst rowSourceConst rowTraceConst
    rowSplitConst rowEnvelopeConst hOrder
  obtain ⟨C₃, hC₃, L₃, h₃⟩ := h₃ τe hτe hτe₃ Klook profileOrder rowContactOrder rowMomentOrder
    rowTailOrder Re ae rowRadius rowThreshold rowCut CI Cweak Cop Cprofile Cmark Cform
    rowCutConst rowPairConst rowTailConst rowPivotalConst rowSourceConst rowTraceConst
    rowSplitConst rowEnvelopeConst
  obtain ⟨Cs, hCs, Ls, hs⟩ := hs τe hτe hτes Klook profileOrder rowContactOrder rowMomentOrder
    rowTailOrder Re ae rowRadius rowThreshold rowCut CI Cweak Cop Cprofile Cmark Cform
    rowCutConst rowPairConst rowTailConst rowPivotalConst rowSourceConst rowTraceConst
    rowSplitConst rowEnvelopeConst
  obtain ⟨N, hN⟩ := exists_nat_ge c₀⁻¹
  let C := Cu + Cq + CΦ + C₃ + Cs
  refine ⟨C, by dsimp [C]; positivity, max 1 (max N (max Lu (max Lq (max LΦ (max L₃ Ls))))), ?_⟩
  intro L hL T hStanding β hβ hstart hstop
  simp only [max_le_iff] at hL
  obtain ⟨hL₁, hLN, hLu, hLq, hLΦ, hL₃, hLs⟩ := hL
  obtain ⟨hHistory, _, _, _, hOperator, _, _, hCycles⟩ := id hStanding
  have hCycles₀ := aux26_cycleProfiles_of_le (Nat.zero_le profileOrder) hCycles
  have hUnmarked := hu L hLu T hStanding β hβ hstart hstop
  have hMarked := hq L hLq T hHistory hOperator hCycles₀ β hβ hstart hstop
  have hTwice := hΦ L hLΦ T hStanding β hβ hstart hstop
  have hThree := h₃ L hL₃ T hStanding β hβ hstart hstop
  have hSquare := hs L hLs T hStanding β hβ hstart hstop
  -- The stopped coupling is bounded by its entry value.
  obtain ⟨hβhalf, hdEntry⟩ := Auxiliary269.lambda_le_of_stopped hL₁ hHistory hβ hstart hstop
  have hd : 0 < flowLambda L β :=
    flowLambda_pos hL₁ (by linarith only [hβhalf]) (by simpa using hβ)
  have hCount : c₀⁻¹ ≤ (rangeCount L : ℝ) := hN.trans (by
    exact_mod_cast hLN.trans ((by omega : L ≤ 2 * L).trans (two_mul_le_rangeCount L)))
  have hd₁ : flowLambda L β ≤ 1 := hdEntry.trans (by
    rw [entryJ, ← div_eq_mul_inv, div_le_iff₀ (by exact_mod_cast rangeCount_pos hL₁), one_mul]
    exact hCount)
  have hH : 0 ≤ Real.log (1 / flowLambda L β) :=
    Real.log_nonneg ((le_div_iff₀ hd).mpr (by simpa using hd₁))
  have hFast : flowLambda L β ^ (1 / 32 : ℝ) ≤ flowLambda L β ^ (2 / 100000 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_ge hd hd₁ (by norm_num)
  have hPower : 0 ≤ flowLambda L β ^ (2 / 100000 : ℝ) := Real.rpow_nonneg hd.le _
  dsimp only
  refine ⟨?_, ?_, ?_⟩
  · intro θ hθ
    obtain ⟨hSum, hErr, hUnmarkedRate, hVar⟩ := hUnmarked θ hθ
    have hMarkedRate := (hMarked θ hθ).2.2
    have hMarkedRate' := hMarkedRate.trans (mul_le_mul_of_nonneg_left hFast hCq.le)
    obtain ⟨hInt, hWindow, hTwiceRate, hMoments⟩ := hTwice θ hθ
    have hFinite := (hWindow β le_rfl (sub_le_self _ hH)).1
    refine ⟨hInt, hSum, hErr, hFinite, ?_, ?_, hVar.trans (ENNReal.ofReal_le_ofReal ?_)⟩
    · dsimp only [C] at hUnmarkedRate hMarkedRate' hTwiceRate ⊢
      simp only [Real.toNNReal_coe] at hUnmarkedRate hMarkedRate' ⊢
      simp only [F22.psiAtFrequency, Real.toNNReal_coe] at hTwiceRate
      linarith only [hUnmarkedRate, hMarkedRate', hTwiceRate,
        mul_nonneg hC₃.le hPower, mul_nonneg hCs.le hPower]
    · exact hMoments.trans (mul_le_mul_of_nonneg_right (by dsimp [C]; linarith) hPower)
    · exact mul_le_mul_of_nonneg_right (by dsimp [C]; linarith) (Real.rpow_nonneg hd.le _)
  · intro k hk hball
    obtain ⟨hInt, hRate⟩ := hThree k hk hball
    exact ⟨hInt, hRate.trans (mul_le_mul_of_nonneg_right (by dsimp [C]; linarith) hPower)⟩
  · exact ⟨hSquare.1, hSquare.2.trans
      (mul_le_mul_of_nonneg_right (by dsimp [C]; linarith) (Real.rpow_nonneg hd.le _))⟩

end Z6
