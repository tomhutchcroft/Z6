module

public import Mathlib
public import Z6.Combinatorics.PivotalMonotone
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.Defs.EntryStanding
public import Z6.Defs.Frontier
public import Z6.Defs.Sec3
public import Z6.Defs.Sec6
public import Z6.Foundations.EntryParameters
public import Z6.Foundations.RootedLaw
public import Z6.Foundations.SquareDiagram
import all Z6.Proofs.UnmarkedRunFrequencyIntegralOfInputsAux
import Z6.Proofs.LargeContactLowFrequencyCap
import Z6.Assembly.StoppedScaleWindow

/-!
# Frequency integral for unmarked runs

The operator profile controls the inner ball, the tail and the integrated Hilbert-Schmidt bound
control its complement, and the stopped scale comparison gives the uniform bound for the
coefficient.
-/

public section

open MeasureTheory UnitAddTorus Filter Classical
open scoped NNReal ENNReal Topology ComplexConjugate Pointwise

namespace Z6
namespace Auxiliary2115
namespace UnmarkedRunFrequencyIntegral

private theorem order_zero {Klook Cprofile Cmark : ℝ} {Cform : ℕ → ℝ} {L m : ℕ}
    (H : EntryCycleProfiles Klook m Cprofile Cmark Cform L) :
    EntryCycleProfiles Klook 0 Cprofile Cmark Cform L := by
  intro b hb hs ht
  obtain ⟨a, b, c, d, e, f, g, p⟩ := H b hb hs ht
  exact ⟨a, b, c, d, e, f, g, fun i hi => p i (hi.trans (Nat.zero_le m))⟩

end UnmarkedRunFrequencyIntegral
end Auxiliary2115

open Auxiliary2115.UnmarkedRunFrequencyIntegral

theorem unmarked_run_frequency_integral_of_inputs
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

    (q : ℕ) (hq : 352 ≤ q) (Cb CopAbs : ℝ) (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (hδ : δ ≤ 1e-8) (hc₀ : 0 < c₀)
    (hc₁ : c₀ ≤ 1) (rowLoss rowDecay rowWindow rowPower rowWidth : ℝ) :
    ∃ τe₀ > (0 : ℝ), ∀ τe : ℝ, 0 < τe → τe ≤ τe₀ →
    ∀ (Klook : ℝ) (profileOrder rowContactOrder rowMomentOrder rowTailOrder : ℕ)
      (Re ae rowRadius rowThreshold rowCut CI Cweak Cop Cprofile Cmark : ℝ) (Cform : ℕ → ℝ)
      (rowCutConst rowPairConst rowTailConst rowPivotalConst rowSourceConst rowTraceConst
        rowSplitConst rowEnvelopeConst : ℝ),
    ∃ C > (0 : ℝ), ∃ C' > (0 : ℝ), ∃ L₀ : ℕ, ∀ L ≥ L₀, ∀ T, EntryStanding L δ M c₀ K K' T
        Cb CopAbs Klook profileOrder Cop Cprofile Cmark Cform CI Cweak τe Re ae
        rowLoss rowDecay rowWindow rowPower rowWidth rowContactOrder rowMomentOrder rowTailOrder
        rowRadius rowThreshold rowCut rowCutConst rowPairConst rowTailConst rowPivotalConst
        rowSourceConst rowTraceConst rowSplitConst rowEnvelopeConst →
      ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L → entryS0 L ≤ flowTime L β →
        flowTime L β ≤ T →
        let G := flowG L β
        let sq := fun (v : Set (Fin 6 → ℤ) → ℂ) => volumeBiased L β (fun A => ‖v A‖ₑ ^ 2)
        let B := markedBlock L β (fun _ _ _ _ => 1)
        let op := fun θ => ⨆ (v : clusterHilbert L β θ) (_ : sq v.val ≤ 1),
          (sq (B v.val)) ^ (1 / 2 : ℝ)
        let lam := flowLambda L β
        let ball := {θ | torusFreqNorm θ * corrLength L β ≤ lam ^ (-1 / 128 : ℝ)}
        let ν := nuMeasure L β
        let h := fun θ => op θ ^ q
        (∫⁻ θ in ball, h θ ∂ν) ≤ ENNReal.ofReal (C * (1 + lam ^ ((q : ℝ) / 288 - 6 / 128))) ∧
        (∫⁻ θ in ballᶜ, h θ ∂ν) ≤ ENNReal.ofReal (C * G ^ (-(4 : ℤ)) * lam ^ (((q : ℝ) - 2) / 288)) ∧
        C * G ^ (-(4 : ℤ)) * lam ^ (((q : ℝ) - 2) / 288) ≤ C' ∧
        (∫⁻ θ, h θ ∂ν) ≤ ENNReal.ofReal C' := by
  obtain ⟨τe₀, hτ, hg⟩ := h_global_operator_norm_and_square_integral Cb CopAbs δ M c₀ K K' hδ hc₀ hc₁
    rowLoss rowDecay rowWindow rowPower rowWidth
  refine ⟨τe₀, hτ, ?_⟩
  intro τe h0 h1 Klook profileOrder rowContactOrder rowMomentOrder rowTailOrder Re ae rowRadius
    rowThreshold rowCut CI Cweak Cop Cprofile Cmark Cform rowCutConst rowPairConst rowTailConst
    rowPivotalConst rowSourceConst rowTraceConst rowSplitConst rowEnvelopeConst
  obtain ⟨D, hD, L₃, hglobal⟩ := hg τe h0 h1 Klook profileOrder rowContactOrder rowMomentOrder
    rowTailOrder Re ae rowRadius rowThreshold rowCut CI Cweak Cop Cprofile Cmark Cform rowCutConst
    rowPairConst rowTailConst rowPivotalConst rowSourceConst rowTraceConst rowSplitConst
    rowEnvelopeConst
  obtain ⟨A, hA, L₁, hwide⟩ := h_wide_ball_operator_profile
    δ M c₀ K K' hδ hc₀ hc₁ Cb CopAbs Klook Cop Cprofile Cmark Cform
  obtain ⟨E, hE, L₂, htail⟩ := h_wide_ball_operator_tail
    δ M c₀ K K' hδ hc₀ hc₁ Cb CopAbs Klook Cop Cprofile Cmark Cform
  obtain ⟨c, hc, _, _, _, _, _, _, L₄, hscale⟩ :=
    stopped_scale_window 0 1 le_rfl one_pos δ M c₀ K K' hc₀ hc₁
  obtain ⟨L₅, hsmall⟩ := Auxiliary269.exists_entryJ_small hc₀ (η := 1) one_pos
  let B := 2 * (1 + A)
  have hB : 0 < B := by unfold B; positivity
  obtain ⟨C, hC, C', hC', hc', hmain⟩ :=
    run_integral_from_frequency_bounds q hq B E D c hB hE hD hc
  refine ⟨C, hC, C', hC', max (max (max L₁ L₂) (max L₃ L₄)) (max L₅ 1), ?_⟩
  intro L hL T Hs β hβ hstart hT G sq block op lam ball ν h
  have H := Hs.1
  have hOp := Hs.2.2.2.2.1
  have hCycle := order_zero Hs.2.2.2.2.2.2.2
  simp only [max_le_iff] at hL
  obtain ⟨⟨⟨hL₁, hL₂⟩, hL₃, hL₄⟩, hL₅, hL₀⟩ := hL
  obtain ⟨hβhalf, hlam⟩ := Auxiliary269.lambda_le_of_stopped hL₀ H hβ hstart hT
  obtain ⟨-, hlam₀, hξ, -⟩ := Auxiliary269.stopped_facts hL₀ hβ hβhalf
  have hβ₀ : 0 < β := NNReal.coe_pos.mp (lt_of_lt_of_le (by norm_num) hβhalf)
  have hG := ((hscale L hL₄ T H).2.2 β hβ (by linarith only [Auxiliary269.one_le_entryS0 hL₀, hstart]) hT).2.2.2.1
  have hd₁ := hlam.trans (hsmall L hL₅ hL₀)
  obtain ⟨-, hhs⟩ := hglobal L hL₃ T Hs β hβ hstart hT
  exact hmain hL₀ hβ₀ hβ hξ hlam₀ hd₁ hG
    (fun θ hθ => by
      have hx := hwide L hL₁ T H hOp hCycle β hβ hstart hT θ
        (by rw [← neg_div]; exact hθ.trans (le_mul_of_one_le_left (by positivity) (by norm_num)))
      have hp := profile_norm_le hL₀ hβ₀ hβ θ (by positivity) hx
      exact of_profile hq hlam₀ hA (le_refl _) hp)
    (fun θ hθ => by
      have ht := htail L hL₂ T H hOp hCycle β hβ hstart hT θ (by rwa [← neg_div])
      exact ht)
    hhs

end Z6
