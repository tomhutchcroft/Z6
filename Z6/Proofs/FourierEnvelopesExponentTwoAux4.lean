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
public import Z6.Proofs.FourierEnvelopesExponentTwoAux
public import Z6.Proofs.FourierEnvelopesExponentTwoAux3
public import Z6.Proofs.FourierEnvelopesExponentTwoAux5
public import Z6.Proofs.FourierVarianceThresholds
import Z6.Foundations.FlowVariables
import Z6.Foundations.TwoPoint
import Z6.Proofs.LargeContactLowFrequencyCap

/-!
# Fourier envelopes at exponent two: the contraction threshold

For `κ = 2`: outside a fixed ball, `φ_k ≥ C λ²` forces `|r_k| ≤ τ`, on the whole range `[s₀/2,
T]`. Below `s₀` this is the early row clause of the entry bundle; above `s₀` it is the refined
boundary form with the operator approximation and Cauchy-Schwarz (Cor. ana:final-envelope, proof).
-/

public section

open Classical
open MeasureTheory UnitAddTorus Filter
open scoped NNReal ENNReal Topology ComplexConjugate

namespace Z6
namespace Auxiliary2977
namespace FourierEnvelopesExponentTwo

theorem aux25_contraction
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
    (Cb CopAbs : ℝ) (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (hδ : δ ≤ 1e-8) (hc₀ : 0 < c₀) (hc₀₁ : c₀ ≤ 1)
    (rowLoss rowDecay rowWindow rowPower rowWidth : ℝ) (τ' : ℝ) (hτ' : 0 < τ') :
    ∃ τe₀ > (0 : ℝ), ∀ τe : ℝ, 0 < τe → τe ≤ τe₀ →
    ∀ (Klook : ℝ) (profileOrder rowContactOrder rowMomentOrder rowTailOrder : ℕ)
      (Re ae rowRadius rowThreshold rowCut CI Cweak Cop Cprofile Cmark : ℝ) (Cform : ℕ → ℝ)
      (rowCutConst rowPairConst rowTailConst rowPivotalConst rowSourceConst rowTraceConst
        rowSplitConst rowEnvelopeConst : ℝ),
    ∃ Cc Rc : ℝ, 1 ≤ Cc ∧ 0 < Rc ∧ ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → ∀ T : ℝ,
      EntryStanding L δ M c₀ K K' T
          Cb CopAbs Klook profileOrder Cop Cprofile Cmark Cform CI Cweak τe Re ae
          rowLoss rowDecay rowWindow rowPower rowWidth rowContactOrder rowMomentOrder rowTailOrder
          rowRadius rowThreshold rowCut rowCutConst rowPairConst rowTailConst rowPivotalConst
          rowSourceConst rowTraceConst rowSplitConst rowEnvelopeConst →
      ∀ b : ℝ≥0, (b : ℝ≥0∞) < criticalIntensity L → entryS0 L / 2 ≤ flowTime L b →
        flowTime L b ≤ T → ∀ θ : UnitAddTorus (Fin 6),
        Rc ≤ torusFreqNorm θ * corrLength L b → Cc * flowLambda L b ^ 2 ≤ phi L b θ →
        ‖markRayleigh L b θ‖ ≤ τ' := by
  obtain ⟨C₁, hC₁, L₁, hrefined⟩ := h_fourier_mark_refined_boundary_form δ M c₀ K K' hδ hc₀ hc₀₁
  obtain ⟨τs, hτs, hS⟩ := h_stopped_attachment_operator_approximation Cb CopAbs δ M c₀ K K' hδ hc₀
    hc₀₁ rowLoss rowDecay rowWindow rowPower rowWidth
  refine ⟨min τ' τs, lt_min hτ' hτs, ?_⟩
  intro τe hτe0 hτe Klook profileOrder rowContactOrder rowMomentOrder rowTailOrder Re ae rowRadius
    rowThreshold rowCut CI Cweak Cop Cprofile Cmark Cform rowCutConst rowPairConst rowTailConst
    rowPivotalConst rowSourceConst rowTraceConst rowSplitConst rowEnvelopeConst
  have hτe' : τe ≤ τ' := hτe.trans (min_le_left _ _)
  obtain ⟨C₂, hC₂, L₂, hL₂⟩ := hS τe hτe0 (hτe.trans (min_le_right _ _)) Klook profileOrder
    rowContactOrder rowMomentOrder rowTailOrder Re ae rowRadius rowThreshold rowCut CI Cweak Cop
    Cprofile Cmark Cform rowCutConst rowPairConst rowTailConst rowPivotalConst rowSourceConst
    rowTraceConst rowSplitConst rowEnvelopeConst
  have he : 0 < τ' ^ 2 / 3 := by positivity
  obtain ⟨L₃, hL₃, hA⟩ := hL₂ (τ' ^ 2 / 3) he
  set η : ℝ := (τ' ^ 2 / 3 / (C₁ + 1)) ^ (1 / (3 / 100 : ℝ)) with hη
  have hη0 : 0 < η := by positivity
  obtain ⟨L₄, hL₄⟩ := Auxiliary269.exists_entryJ_small hc₀ hη0
  refine ⟨max 1 (|rowThreshold| / c₀ ^ 2), max (max 1 (432 / τ' ^ 2)) rowRadius,
    le_max_left _ _, lt_of_lt_of_le one_pos ((le_max_left _ _).trans (le_max_left _ _)),
    max (max L₁ L₃) (max L₄ 1), ?_⟩
  intro L hL T hES b hb hs2 hT θ hw hφ
  have hLa : L₁ ≤ L := (le_max_left _ _).trans ((le_max_left _ _).trans hL)
  have hLb : L₃ ≤ L := (le_max_right _ _).trans ((le_max_left _ _).trans hL)
  have hLc : L₄ ≤ L := (le_max_left _ _).trans ((le_max_right _ _).trans hL)
  have hL1 : 1 ≤ L := (le_max_right _ _).trans ((le_max_right _ _).trans hL)
  have hCc1 : (1 : ℝ) ≤ max 1 (|rowThreshold| / c₀ ^ 2) := le_max_left _ _
  have hs0 : 1 ≤ entryS0 L := Auxiliary269.one_le_entryS0 hL1
  rcases le_total (flowTime L b) (entryS0 L) with hle | hge
  · -- the entry zone: early rows
    have hhent := hES.1.2 b hb hs2 hle
    have hlam : c₀ * entryJ L ≤ flowLambda L b := hhent.2.1
    have hjpos : 0 < entryJ L := by
      unfold entryJ
      have h2L : (2 * L : ℝ) ≤ rangeCount L := by exact_mod_cast two_mul_le_rangeCount L
      have : (0 : ℝ) < L := by exact_mod_cast hL1
      have : (0 : ℝ) < rangeCount L := by linarith
      positivity
    have hcj : 0 < c₀ * entryJ L := mul_pos hc₀ hjpos
    obtain ⟨-, -, -, -, -, -, hth, -⟩ := hES.2.2.2.2.2.2.1 b hb (by linarith) hle
    have hrad : rowRadius ≤ torusFreqNorm θ * corrLength L b := (le_max_right _ _).trans hw
    have hthr : rowThreshold * entryJ L ^ 2 ≤ phi L b θ := by
      have h1 : (c₀ * entryJ L) ^ 2 ≤ flowLambda L b ^ 2 := pow_le_pow_left₀ hcj.le hlam 2
      have h2 : |rowThreshold| * entryJ L ^ 2 =
          (|rowThreshold| / c₀ ^ 2) * (c₀ * entryJ L) ^ 2 := by field_simp
      calc rowThreshold * entryJ L ^ 2 ≤ |rowThreshold| * entryJ L ^ 2 := by
            gcongr; exact le_abs_self _
        _ = (|rowThreshold| / c₀ ^ 2) * (c₀ * entryJ L) ^ 2 := h2
        _ ≤ max 1 (|rowThreshold| / c₀ ^ 2) * (c₀ * entryJ L) ^ 2 := by
            gcongr; exact le_max_right _ _
        _ ≤ max 1 (|rowThreshold| / c₀ ^ 2) * flowLambda L b ^ 2 := by gcongr
        _ ≤ phi L b θ := hφ
    exact ((hth θ).1 hrad hthr).trans hτe'
  · -- the stopped zone
    obtain ⟨hb1, hlam⟩ := Auxiliary269.lambda_le_of_stopped hL1 hES.1 hb hge hT
    obtain ⟨-, hdpos, -, -⟩ := Auxiliary269.stopped_facts hL1 hb hb1
    have hdη : flowLambda L b ≤ η := hlam.trans (hL₄ L hLc hL1)
    have hdφ : flowLambda L b ^ 2 ≤ phi L b θ :=
      le_trans (le_mul_of_one_le_left (sq_nonneg _) hCc1) hφ
    obtain ⟨-, hen, hE⟩ := hrefined L hLa T hES.1 b hb hge hT θ
    have hφpos : 0 < phi L b θ := lt_of_lt_of_le (by positivity) hdφ
    obtain ⟨-, -, -, herrAll⟩ := (hA L).1 hLb T hES b hb hge hT
    have herr : (w19nsq L b (fun K => markedBlock L b (fun _ _ _ _ => 1) (normalizedMark L b θ) K -
        ((profilePsi (WithLp.toLp 2 (Pi.single (0 : Fin 6)
          (torusFreqNorm θ * corrLength L b))) ^ 2 : ℝ) : ℂ) *
          markProjection L b θ (normalizedMark L b θ) K)) ^ (1 / 2 : ℝ) ≤
        ENNReal.ofReal (τ' ^ 2 / 3) := by
      have hu := Auxiliary265.normalizedMark_mem hb θ hφpos
      have hsize : ((volumeBiased L b fun A => ‖normalizedMark L b θ A‖ₑ ^ 2) ^ (1 / 2 : ℝ)) ≤ 1 := by
        have := aux25_nsq_normalizedMark hb θ hφpos
        change (w19nsq L b (normalizedMark L b θ)) ^ (1 / 2 : ℝ) ≤ 1
        rw [this]; simp
      refine le_trans ?_ (herrAll θ)
      refine le_trans ?_ (le_iSup_of_le ⟨normalizedMark L b θ, hu⟩ (le_iSup_of_le hsize le_rfl))
      refine le_of_eq ?_
      unfold w19nsq
      congr 2
    have hR1 : (1 : ℝ) ≤ max (max 1 (432 / τ' ^ 2)) rowRadius :=
      (le_max_left _ _).trans (le_max_left _ _)
    have hR432 : 432 / τ' ^ 2 ≤ max (max 1 (432 / τ' ^ 2)) rowRadius :=
      (le_max_right _ _).trans (le_max_left _ _)
    have hs1 : 144 / (max (max 1 (432 / τ' ^ 2)) rowRadius) ^ 4 ≤ τ' ^ 2 / 3 := by
      set Rc := max (max 1 (432 / τ' ^ 2)) rowRadius with hRc
      have hRc0 : 0 < Rc := lt_of_lt_of_le one_pos hR1
      have h1 : 432 ≤ τ' ^ 2 * Rc := by
        have := (div_le_iff₀ (by positivity : 0 < τ' ^ 2)).1 (hR432.trans_eq' rfl |>.trans_eq rfl)
        linarith
      have h4 : Rc ≤ Rc ^ 4 := by nlinarith [pow_le_pow_left₀ zero_le_one hR1 3]
      rw [div_le_iff₀ (by positivity)]
      nlinarith
    exact aux25_contract_stopped hb θ hC₁.le he.le hdpos hdφ (lt_of_lt_of_le one_pos hR1)
      hw hen.ne hE herr hτ'.le hs1 le_rfl
      (aux25_small_pow hC₁.le he (by norm_num) hdpos.le hdη)

end FourierEnvelopesExponentTwo
end Auxiliary2977
end Z6

end
