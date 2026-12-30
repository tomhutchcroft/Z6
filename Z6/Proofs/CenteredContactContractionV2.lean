module

public import Mathlib
public import Z6.Combinatorics.PivotalMonotone
public import Z6.Defs.Frontier
public import Z6.Defs.Sec3
public import Z6.Defs.Sec6
public import Z6.External.Russo
public import Z6.Foundations.EntryParameters
public import Z6.Foundations.SquareDiagram
public import Z6.Defs.Sec5
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.Defs.EntryStanding
public import Z6.Defs.Sec7
public import Z6.Defs.Sec9
public import Z6.Defs.Sec10
import Z6.Proofs.CenteredContactContractionAux
import Z6.Proofs.CenteredContactContractionAux2
import all Z6.Proofs.FourierVarianceThresholds
import Z6.Proofs.LargeContactLowFrequencyCap
import Z6.Foundations.FlowVariables
import Z6.Foundations.Brackets
import Z6.Foundations.FourierMarkNorm
import Z6.Proofs.SeparatedTripleContactInitialValue
import Z6.Proofs.FourierMarkRefinedBoundaryForm

/-!
# Centered contact contraction (standing-entry version)

The conditional theorem `Z6.centered_contact_contraction_of_inputs_v2` derives the contraction for
a centered mark from the boundary-weight form with `m = 100`, the hundredth moment of the boundary
overlap weight, the operator approximation of the stopped attachment (which supplies the tolerance
`τe₀`) and the scale lower bound `G ≥ c λ^θ`.
-/

public section

open Classical
open MeasureTheory UnitAddTorus Filter
open scoped NNReal ENNReal Topology ComplexConjugate

namespace Z6

private theorem v2_final_real {Ch C₀ cs d G δ : ℝ} (hCh : 0 < Ch) (hC₀ : 0 < C₀) (hcs : 0 < cs)
    (hd : 0 < d) (hd1 : d ≤ 1) (hδ : δ ≤ 1e-8) (hG : cs * d ^ (2 / 7 + 8 * δ) ≤ G) :
    Ch * d ^ (1 / 20 : ℝ) * (C₀ / G) ^ (2 / (100 : ℝ)) * d ^ (1 - 1 / (100 : ℝ)) ≤
      (Ch * (C₀ / cs) ^ (2 / (100 : ℝ))) * d ^ (1 + 1 / 40 : ℝ) := by
  have hdθ : 0 < d ^ (2 / 7 + 8 * δ) := Real.rpow_pos_of_pos hd _
  have hGpos : 0 < G := (mul_pos hcs hdθ).trans_le hG
  have h1 : C₀ / G ≤ C₀ / (cs * d ^ (2 / 7 + 8 * δ)) :=
    div_le_div_of_nonneg_left hC₀.le (mul_pos hcs hdθ) hG
  have h2 : (C₀ / G) ^ (2 / (100 : ℝ)) ≤ (C₀ / (cs * d ^ (2 / 7 + 8 * δ))) ^ (2 / (100 : ℝ)) :=
    Real.rpow_le_rpow (div_nonneg hC₀.le hGpos.le) h1 (by norm_num)
  have h3 : (C₀ / (cs * d ^ (2 / 7 + 8 * δ))) ^ (2 / (100 : ℝ)) =
      (C₀ / cs) ^ (2 / (100 : ℝ)) * d ^ (-((2 / 7 + 8 * δ) * (2 / (100 : ℝ)))) := by
    rw [show C₀ / (cs * d ^ (2 / 7 + 8 * δ)) = (C₀ / cs) * (d ^ (2 / 7 + 8 * δ))⁻¹ by
      field_simp, Real.mul_rpow (div_nonneg hC₀.le hcs.le) (inv_nonneg.2 hdθ.le),
      Real.inv_rpow hdθ.le, ← Real.rpow_mul hd.le, ← Real.rpow_neg hd.le]
  have h4 : (1 + 1 / 40 : ℝ) ≤ 1 / 20 + -((2 / 7 + 8 * δ) * (2 / (100 : ℝ))) +
      (1 - 1 / (100 : ℝ)) := by
    have : δ ≤ 1e-8 := hδ
    norm_num at this ⊢
    linarith
  have h5 : d ^ (1 / 20 + -((2 / 7 + 8 * δ) * (2 / (100 : ℝ))) + (1 - 1 / (100 : ℝ))) ≤
      d ^ (1 + 1 / 40 : ℝ) := Real.rpow_le_rpow_of_exponent_ge hd hd1 h4
  have h6 : d ^ (1 / 20 + -((2 / 7 + 8 * δ) * (2 / (100 : ℝ))) + (1 - 1 / (100 : ℝ))) =
      d ^ (1 / 20 : ℝ) * d ^ (-((2 / 7 + 8 * δ) * (2 / (100 : ℝ)))) *
        d ^ (1 - 1 / (100 : ℝ)) := by
    rw [Real.rpow_add hd, Real.rpow_add hd]
  calc Ch * d ^ (1 / 20 : ℝ) * (C₀ / G) ^ (2 / (100 : ℝ)) * d ^ (1 - 1 / (100 : ℝ))
      ≤ Ch * d ^ (1 / 20 : ℝ) * ((C₀ / cs) ^ (2 / (100 : ℝ)) *
          d ^ (-((2 / 7 + 8 * δ) * (2 / (100 : ℝ))))) * d ^ (1 - 1 / (100 : ℝ)) := by
        rw [← h3]; gcongr
    _ = (Ch * (C₀ / cs) ^ (2 / (100 : ℝ))) * (d ^ (1 / 20 : ℝ) *
          d ^ (-((2 / 7 + 8 * δ) * (2 / (100 : ℝ)))) * d ^ (1 - 1 / (100 : ℝ))) := by ring
    _ = (Ch * (C₀ / cs) ^ (2 / (100 : ℝ))) * d ^ (1 / 20 + -((2 / 7 + 8 * δ) * (2 / (100 : ℝ))) +
          (1 - 1 / (100 : ℝ))) := by rw [h6]
    _ ≤ (Ch * (C₀ / cs) ^ (2 / (100 : ℝ))) * d ^ (1 + 1 / 40 : ℝ) := by
        gcongr

theorem centered_contact_contraction_of_inputs_v2
    (h_common_boundary_weight_form : ∀ (L : ℕ) (_hL : 1 ≤ L) (β : ℝ≥0)
        (_hβ : (β : ℝ≥0∞) < criticalIntensity L) (θ : UnitAddTorus (Fin 6))
        (f : Set (Fin 6 → ℤ) → ℂ)
        (_hf : IsCovariant θ f)
        (_hb : ∃ c : ℝ, ∀ A, ‖f A‖ ≤ c) (m : ℝ) (_hm : 1 ≤ m),
        let κ := boundaryOverlapWeight L β
        let 𝓑 := markedBlock L β (fun _ _ _ _ => 1) f
        let diff (A : Set (Fin 6 → ℤ)) := conj (f A) *
          (contactOperator L β (contactOperator L β f) A - 𝓑 A)
        let middle := volumeBiased L β (fun A => κ A * (‖f A‖₊ : ℝ≥0∞) ^ 2)
        let supNorm := eLpNorm (fun p : Set (Fin 6 → ℤ) × (Fin 6 → ℤ) => f p.1) ⊤ (rootedLaw L β)
        Integrable (fun ω => (((cluster ω 0).encard : ℝ≥0∞).toReal : ℂ) * diff (cluster ω 0))
          (percolationMeasure L β) ∧ middle < ⊤ ∧
        (clusterInner L β f (fun A => contactOperator L β (contactOperator L β f) A - 𝓑 A)).re ≤
          middle.toReal ∧
        middle ≤ volumeBiased L β (fun A => κ A ^ m) ^ (1/m) * supNorm ^ (2/m) *
          volumeBiased L β (fun A => (‖f A‖₊ : ℝ≥0∞) ^ 2) ^ (1-1/m))
    (h_common_boundary_hundredth_moment : ∀ (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (_hδ : δ ≤ 1e-8)
        (_hc₀ : 0 < c₀) (_hc₀₁ : c₀ ≤ 1),
        ∃ C : ℝ, 0 < C ∧ ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → ∀ T : ℝ,
          EntryHistory L δ M c₀ K K' T →
          ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L → entryS0 L ≤ flowTime L β →
            flowTime L β ≤ T →
            let d := flowLambda L β
            let κ := boundaryOverlapWeight L β
            volumeBiased L β (fun A => κ A ^ (100 : ℕ)) ^ (1/100 : ℝ) ≤
              ENNReal.ofReal (C * d ^ (1/20 : ℝ)))
    (h_stopped_attachment_operator_approximation : ∀ (Cb CopAbs : ℝ) (δ M c₀ : ℝ)
        (K K' : ℕ → ℝ) (_hδ : δ ≤ 1e-8) (_hc₀ : 0 < c₀) (_hc₀₁ : c₀ ≤ 1)
        (rowLoss rowDecay rowWindow rowPower rowWidth : ℝ),
        ∃ τe₀ > (0 : ℝ), ∀ τe : ℝ, 0 < τe → τe ≤ τe₀ →
        ∀ (Klook : ℝ) (profileOrder rowContactOrder rowMomentOrder rowTailOrder : ℕ)
          (Re ae rowRadius rowThreshold rowCut CI Cweak Cop Cprofile Cmark : ℝ)
          (Cform : ℕ → ℝ)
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
            ‖(∑' z : Fin 6 → ℤ, mFourier z k *
              markedContactKernel L b (fun _ _ _ _ => 1) A (C.image (· + z))) /
              ((flowG L b ^ 2 * chiReal L b * A.card * C.card : ℝ) : ℂ)‖ₑ ^ 2))
        let ψ (b : ℝ≥0) (k : UnitAddTorus (Fin 6)) := profilePsi
          (WithLp.toLp 2 (Pi.single (0 : Fin 6) (torusFreqNorm k * corrLength L b)))
        let err (b : ℝ≥0) k := op b k (fun f => B b f - (ψ b k ^ 2) • markProjection L b k f)
        let square (b : ℝ≥0) := ∑' (x : Fin 6 → ℤ) (y : Fin 6 → ℤ) (z : Fin 6 → ℤ),
          twoPoint L b x * twoPoint L b (y - x) * twoPoint L b (z - y) * twoPoint L b (-z)
        let ratio (b : ℝ≥0) := flowV L b ^ 2 * (square b).toReal / chiReal L b / flowLambda L b
        (L₀ ≤ L → ∀ T : ℝ, EntryStanding L δ M c₀ K K' T
            Cb CopAbs Klook profileOrder Cop Cprofile Cmark Cform CI Cweak τe Re ae
            rowLoss rowDecay rowWindow rowPower rowWidth rowContactOrder rowMomentOrder
            rowTailOrder rowRadius rowThreshold rowCut rowCutConst rowPairConst rowTailConst
            rowPivotalConst rowSourceConst rowTraceConst rowSplitConst rowEnvelopeConst →
            ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L → entryS0 L ≤ flowTime L β →
            flowTime L β ≤ T →
        square β < ⊤ ∧ Integrable (fun k => phi L β k ^ 4) (nuMeasure L β) ∧
        |ratio β - 1| ≤ τ ∧ ∀ k, err β k ≤ ENNReal.ofReal τ) ∧
        (L₁ ≤ L → (∀ T : ℝ, EntryStanding L δ M c₀ K K' T
            Cb CopAbs Klook profileOrder Cop Cprofile Cmark Cform CI Cweak τe Re ae
            rowLoss rowDecay rowWindow rowPower rowWidth rowContactOrder rowMomentOrder
            rowTailOrder rowRadius rowThreshold rowCut rowCutConst rowPairConst rowTailConst
            rowPivotalConst rowSourceConst rowTraceConst rowSplitConst rowEnvelopeConst) →
          ∀ ε > (0 : ℝ), ∃ t₀ : ℝ, ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
          t₀ ≤ flowTime L β → square β < ⊤ ∧ Integrable (fun k => phi L β k ^ 4) (nuMeasure L β) ∧
          |ratio β - 1| < ε ∧ ∀ k, err β k ≤ ENNReal.ofReal (ε / 2)) ∧
        (L₁ ≤ L → ∀ T : ℝ, EntryStanding L δ M c₀ K K' T
            Cb CopAbs Klook profileOrder Cop Cprofile Cmark Cform CI Cweak τe Re ae
            rowLoss rowDecay rowWindow rowPower rowWidth rowContactOrder rowMomentOrder
            rowTailOrder rowRadius rowThreshold rowCut rowCutConst rowPairConst rowTailConst
            rowPivotalConst rowSourceConst rowTraceConst rowSplitConst rowEnvelopeConst →
            ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L → entryS0 L ≤ flowTime L β →
            flowTime L β ≤ T →
        (∀ k, torusFreqNorm k * corrLength L β ≤ 2 * (flowLambda L β) ^ (-(1 / 128 : ℝ)) →
          err β k ≤ ENNReal.ofReal (C * (flowLambda L β) ^ (1 / 288 : ℝ))) ∧
        (∀ k, (flowLambda L β) ^ (-(1 / 128 : ℝ)) < torusFreqNorm k * corrLength L β →
          op β k (B β) ≤ ENNReal.ofReal (C * (flowLambda L β) ^ (1 / 288 : ℝ))) ∧
        (∀ k, op β k (B β) ≤ 33 / 32) ∧
        (∫⁻ k, hsB β k ∂nuMeasure L β) ≤ ENNReal.ofReal (C / flowG L β ^ 4)))
    (h_scale_exponent_lower_bound : ∀
        (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (_hc₀ : 0 < c₀) (_hc₀1 : c₀ ≤ 1)
        (_hδ : δ ≤ 1e-8),
        ∃ c : ℝ, 0 < c ∧ ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → ∀ T : ℝ,
          EntryHistory L δ M c₀ K K' T →
          ∀ βt : ℝ≥0, (βt : ℝ≥0∞) < criticalIntensity L → entryS0 L ≤ flowTime L βt →
            flowTime L βt ≤ T →
            c * flowLambda L βt ^ (2 / 7 + 8 * δ) ≤ flowG L βt)
    (τ C₀ : ℝ) (hτ : 0 < τ) (hC₀ : 0 < C₀) (Cb CopAbs : ℝ) (δ M c₀ : ℝ) (K K' : ℕ → ℝ)
    (hδ : δ ≤ 1e-8)
    (hc₀ : 0 < c₀) (hc₀₁ : c₀ ≤ 1) (rowLoss rowDecay rowWindow rowPower rowWidth : ℝ) :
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
            ENNReal.ofReal τ * A + ENNReal.ofReal (C * d ^ (1 + 1/40 : ℝ)) := by
  obtain ⟨τe₀, hτe₀, hO⟩ := h_stopped_attachment_operator_approximation Cb CopAbs δ M c₀ K K' hδ
    hc₀ hc₀₁ rowLoss rowDecay rowWindow rowPower rowWidth
  refine ⟨τe₀, hτe₀, fun τe hτe hτele Klook profileOrder rowContactOrder rowMomentOrder
    rowTailOrder Re ae rowRadius rowThreshold rowCut CI Cweak Cop Cprofile Cmark Cform
    rowCutConst rowPairConst rowTailConst rowPivotalConst rowSourceConst rowTraceConst
    rowSplitConst rowEnvelopeConst => ?_⟩
  obtain ⟨Co, hCo, L₁, hO⟩ := hO τe hτe hτele Klook profileOrder rowContactOrder rowMomentOrder
    rowTailOrder Re ae rowRadius rowThreshold rowCut CI Cweak Cop Cprofile Cmark Cform
    rowCutConst rowPairConst rowTailConst rowPivotalConst rowSourceConst rowTraceConst
    rowSplitConst rowEnvelopeConst
  by_cases hδ0 : 0 < δ
  swap
  · refine ⟨1, one_pos, 0, fun L _ T H => ?_⟩
    exact absurd H.1.1.1 hδ0
  obtain ⟨Ch, hCh, Lh, hH⟩ := h_common_boundary_hundredth_moment δ M c₀ K K' hδ hc₀ hc₀₁
  obtain ⟨cs, hcs, Ls, hS⟩ := h_scale_exponent_lower_bound δ M c₀ K K' hc₀ hc₀₁ hδ
  obtain ⟨Lτ, hLτ, hOτ⟩ := hO τ hτ
  obtain ⟨n, hn1, hn⟩ := Auxiliary265.exists_entryJ_small c₀ 1 one_pos
  refine ⟨Ch * (C₀ / cs) ^ (2 / (100 : ℝ)), by positivity,
    max (max (max Lh Ls) (max Lτ n)) 1, fun L hL T H β hβ hs hT => ?_⟩
  intro d θ N hNcov hNbd hcent A hA
  have hLh : Lh ≤ L := le_trans (le_trans (le_max_left _ _) (le_trans (le_max_left _ _)
    (le_max_left _ _))) hL
  have hLs : Ls ≤ L := le_trans (le_trans (le_max_right _ _) (le_trans (le_max_left _ _)
    (le_max_left _ _))) hL
  have hLτ' : Lτ ≤ L := le_trans (le_trans (le_max_left _ _) (le_trans (le_max_right _ _)
    (le_max_left _ _))) hL
  have hLn : n ≤ L := le_trans (le_trans (le_max_right _ _) (le_trans (le_max_right _ _)
    (le_max_left _ _))) hL
  have hL1 : 1 ≤ L := le_trans (le_max_right _ _) hL
  obtain ⟨hb12, hlam⟩ := Auxiliary269.lambda_le_of_stopped hL1 H.1 hβ hs hT
  have hdpos : 0 < d := (Auxiliary269.stopped_facts hL1 hβ hb12).2.1
  have hd1 : d ≤ 1 := hlam.trans (hn L hLn)
  have hG := Auxiliary243.flowG_pos hL1 hβ
  have hGs := hS L hLs T H.1 β hβ hs hT
  have hV := hH L hLh T H.1 β hβ hs hT
  have hopτ := ((hOτ L).1 hLτ' T H β hβ hs hT).2.2.2
  have hc0 : 0 ≤ C₀ / flowG L β := div_nonneg hC₀.le hG.le
  set c := C₀ / flowG L β with hcdef
  -- the truncation of `N`
  set N' := Auxiliary1020.trunc c N with hN'
  have hN'cov : ∀ (x : Fin 6 → ℤ) (A : Set (Fin 6 → ℤ)),
      N' ((· + x) '' A) = mFourier x θ * N' A := Auxiliary1020.trunc_covariant N hNcov c
  have hN'b : ∀ A, ‖N' A‖ ≤ c := Auxiliary1020.norm_trunc_le hc0 N
  have hTT : contactOperator L β N' = contactOperator L β N :=
    Auxiliary1020.contactOperator_trunc hβ N hNcov hc0 hNbd
  have hae : ∀ᵐ ω ∂percolationMeasure L β, N' (cluster ω 0) = N (cluster ω 0) := by
    filter_upwards [Auxiliary1020.ae_cluster_good hβ N hc0 hNbd] with ω hω
    exact Auxiliary1020.trunc_eq_of_good hω.1 hω.2
  have hnsq : volumeBiased L β (fun B => (‖N' B‖₊ : ℝ≥0∞) ^ 2) = A := by
    simp only [A, volumeBiased]
    congr 1
    refine lintegral_congr_ae ?_
    filter_upwards [hae] with ω hω
    rw [hω]
  have hcent' : clusterInner L β (fourierMark θ) N' = 0 := by
    rw [← hcent]
    simp only [clusterInner, volumeBiasedComplex]
    refine congrArg (fun z => z / (chiReal L β : ℂ)) (integral_congr_ae ?_)
    filter_upwards [hae] with ω hω
    rw [hω]
  have hop : ∀ g : Set (Fin 6 → ℤ) → ℂ, IsCovariant θ g →
      volumeBiased L β (fun K => ‖g K‖ₑ ^ 2) ^ (1 / 2 : ℝ) ≤ 1 →
      clusterInner L β (fourierMark θ) g = 0 →
      volumeBiased L β (fun K => ‖markedBlock L β (fun _ _ _ _ => 1) g K‖ₑ ^ 2) ^ (1 / 2 : ℝ) ≤
        ENNReal.ofReal τ := by
    intro g hgcov hsize hgc
    have hfin : volumeBiased L β (fun K => ‖g K‖ₑ ^ 2) < ⊤ := by
      by_contra h
      rw [not_lt, top_le_iff] at h
      rw [h, ENNReal.top_rpow_of_pos (by norm_num)] at hsize
      exact absurd (top_le_iff.1 hsize) (by simp)
    have hmem : g ∈ clusterHilbert L β θ := ⟨hgcov, hfin⟩
    have hproj : markProjection L β θ g = 0 := by
      funext K
      have h0 : clusterInner L β (normalizedMark L β θ) g = 0 := by
        rw [Auxiliary265.normalizedMark_eq, Auxiliary265.inner_const_mul_left, hgc, mul_zero]
      rw [Pi.zero_apply, markProjection, h0, zero_mul]
    refine le_trans ?_ (hopτ θ)
    refine le_trans ?_ (le_iSup_of_le ⟨g, hmem⟩ (le_iSup_of_le hsize le_rfl))
    refine le_of_eq ?_
    simp only [hproj, smul_zero, sub_zero]
  obtain ⟨hen, hE, hmid, hbound⟩ := Auxiliary1020.centered_core hL1 hβ
    (fun θ f hf hb m hm => h_common_boundary_weight_form L hL1 β hβ θ f hf hb m hm)
    hN'cov hN'b hcent' hτ.le hop
  rw [hTT] at hen hE
  rw [hnsq] at hE hbound
  have hAfin : A ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hA
  have hAd : A.toReal ≤ d := by
    have := ENNReal.toReal_mono ENNReal.ofReal_ne_top hA
    rwa [ENNReal.toReal_ofReal hdpos.le] at this
  -- the supremum norm of the truncation
  have hsup : eLpNorm (fun p : Set (Fin 6 → ℤ) × (Fin 6 → ℤ) => N' p.1) ⊤ (rootedLaw L β) ≤
      ENNReal.ofReal c := by
    have hms : AEStronglyMeasurable (fun p : Set (Fin 6 → ℤ) × (Fin 6 → ℤ) => N' p.1)
        (rootedLaw L β) := (Auxiliary1020.aemeasurable_rootedLaw L β _).aestronglyMeasurable
    rw [eLpNorm_exponent_top hms]
    exact eLpNormEssSup_le_of_ae_bound (μ := rootedLaw L β)
      (f := fun p : Set (Fin 6 → ℤ) × (Fin 6 → ℤ) => N' p.1) (C := c)
      (Filter.Eventually.of_forall fun p => hN'b p.1)
  set mid := volumeBiased L β (fun B => boundaryOverlapWeight L β B * (‖N' B‖₊ : ℝ≥0∞) ^ 2)
    with hmiddef
  set M₀ := Ch * d ^ (1 / 20 : ℝ) * c ^ (2 / (100 : ℝ)) * d ^ (1 - 1 / (100 : ℝ)) with hM₀
  have hM₀nn : 0 ≤ M₀ := by positivity
  have hmid2 : mid ≤ ENNReal.ofReal M₀ := by
    refine hbound.trans ?_
    have h1 := mul_le_mul' (mul_le_mul' hV (ENNReal.rpow_le_rpow hsup (by norm_num : (0 : ℝ) ≤
      2 / 100))) (ENNReal.rpow_le_rpow hA (by norm_num : (0 : ℝ) ≤ 1 - 1 / 100))
    refine h1.trans (le_of_eq ?_)
    rw [ENNReal.ofReal_rpow_of_nonneg hc0 (by norm_num), ENNReal.ofReal_rpow_of_nonneg hdpos.le
      (by norm_num), ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
  have hmid3 : mid.toReal ≤ M₀ := by
    have := ENNReal.toReal_mono ENNReal.ofReal_ne_top hmid2
    rwa [ENNReal.toReal_ofReal hM₀nn] at this
  have hfinal := v2_final_real (Ch := Ch) (C₀ := C₀) (cs := cs) (d := d)
    (G := flowG L β) (δ := δ) hCh hC₀ hcs hdpos hd1 hδ hGs
  set X := Ch * (C₀ / cs) ^ (2 / (100 : ℝ)) * d ^ (1 + 1 / 40 : ℝ) with hX
  have hX0 : 0 ≤ X := by positivity
  have hreal : (volumeBiased L β (fun B => (‖contactOperator L β N B‖₊ : ℝ≥0∞) ^ 2)).toReal ≤
      τ * A.toReal + X := by
    linarith [hE, hmid3, hfinal]
  rw [← hTT]
  rw [hTT]
  calc volumeBiased L β (fun B => (‖contactOperator L β N B‖₊ : ℝ≥0∞) ^ 2)
      = ENNReal.ofReal (volumeBiased L β
          (fun B => (‖contactOperator L β N B‖₊ : ℝ≥0∞) ^ 2)).toReal :=
        (ENNReal.ofReal_toReal hen.ne).symm
    _ ≤ ENNReal.ofReal (τ * A.toReal + X) := ENNReal.ofReal_le_ofReal hreal
    _ = ENNReal.ofReal τ * A + ENNReal.ofReal X := by
        rw [ENNReal.ofReal_add (mul_nonneg hτ.le ENNReal.toReal_nonneg) hX0,
          ENNReal.ofReal_mul hτ.le, ENNReal.ofReal_toReal hAfin]

end Z6

end
