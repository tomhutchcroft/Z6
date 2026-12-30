module

public import Mathlib
public import Z6.Combinatorics.PivotalMonotone
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.Defs.EntryStanding
public import Z6.Defs.Frontier
public import Z6.Defs.Sec10
public import Z6.Defs.Sec3
public import Z6.Defs.Sec5
public import Z6.Defs.Sec6
public import Z6.Defs.Sec7
public import Z6.Defs.Sec9
public import Z6.External.Russo
public import Z6.Foundations.EntryParameters
public import Z6.Foundations.SquareDiagram

/-!
# Positive active variance: upper Dini bound from the inputs

Conditional theorem `positive_active_variance_upper_dini_bound_of_inputs`.
-/

public section

open Classical MeasureTheory UnitAddTorus Filter
open scoped NNReal ENNReal Topology ComplexConjugate Pointwise BigOperators

namespace Z6

set_option linter.unusedVariables false in

theorem positive_active_variance_upper_dini_bound_of_inputs
    (h_active_fourier_variance_damped_inequality :
      ∀ (Cb CopAbs : ℝ) (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (hc₀ : 0 < c₀) (hc₀₁ : c₀ ≤ 1) (hδ : δ ≤ 1e-8)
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
          ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
            entryS0 L ≤ flowTime L β → flowTime L β ≤ T →
            let lam := flowLambda L β
            let ca : ℝ := ((1 / 250 : ℝ) / 8) / 4
            ∀ θ : UnitAddTorus (Fin 6), lam ^ 2 ≤ phi L β θ →
              let N := markResidual L β θ
              let prodK := fun A => conj (N A) * contactOperator L β N A
              let Q := volumeBiasedComplex L β (fun _ A => prodK A)
              let Avar := fun b : ℝ => (markVariance L b.toNNReal θ).toReal
              let damping := 3 + 2 * gRate L β - 2 * (markRayleigh L β θ).re
              Integrable (fun ω =>
                let A := cluster ω 0
                (((A.encard : ℝ≥0∞).toReal : ℂ) * prodK A)) (percolationMeasure L β) ∧
              9 / 10 ≤ damping ∧
              3 * ‖Q‖ ≤ Avar β / 8 + C * lam ^ (1 + (1 / 40 : ℝ)) ∧
              timeDeriv L Avar β + Avar β / 2 ≤ C * lam ^ (1 + ca))
    (h_final_fourier_envelopes_and_contraction :
      ∀ (ς R : ℝ) (hς : 0 < ς) (hR : 0 < R) (τ C₀ : ℝ) (hτ : 0 < τ) (hC₀ : 0 < C₀)
        (Cb CopAbs : ℝ)
        (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (hδ : δ ≤ 1e-8) (hc₀ : 0 < c₀) (hc₀₁ : c₀ ≤ 1)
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
              ENNReal.ofReal τ * A + ENNReal.ofReal (C * d ^ (1 + 1/40 : ℝ)))
    (h_dini_sup_via_torus_maximizers :
      ∃ d > (0 : ℝ),
      ∀ (δ M c₀ : ℝ) (K K' : ℕ → ℝ),
        0 < c₀ → c₀ ≤ 1 → δ ≤ 1e-8 →
      ∀ (Cb CopAbs rowLoss rowDecay rowWindow rowPower rowWidth : ℝ),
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
          let A (b : ℝ) (θ : UnitAddTorus (Fin 6)) := (markVariance L b.toNNReal θ).toReal
          (∀ βlo βhi : ℝ≥0, (βhi : ℝ≥0∞) < criticalIntensity L →
            ∀ β ∈ Set.Icc βlo βhi,
              (∀ θ, markVariance L β θ < ⊤ ∧
                DifferentiableWithinAt ℝ (fun b => A b θ) (Set.Ici 0) (β : ℝ)) ∧
              Continuous (A β) ∧
              Continuous (fun θ => timeDeriv L (fun b => A b θ) β)) ∧
          ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
            entryS0 L ≤ flowTime L β → flowTime L β ≤ T →
            let lam := flowLambda L β
            let ca : ℝ := ((1 / 250 : ℝ) / 8) / 4
            let a (b : ℝ) :=
              ⨆ θ : UnitAddTorus (Fin 6), max (A b θ - K₀ * flowLambda L b ^ 2) 0
            (∀ θ : UnitAddTorus (Fin 6), phi L β θ < lam ^ 2 →
              markVariance L β θ ≤ ENNReal.ofReal ((K₀ / 2) * lam ^ 2)) ∧
            ∀ ε : ℝ, 0 < ε → ∀ᶠ b in 𝓝[>] (β : ℝ),
              (a b - a β) / (flowTime L b - flowTime L β) + d * a β ≤
                C * lam ^ (1 + ca) + ε) :
    ∃ d > (0 : ℝ),
    ∀ (δ M c₀ : ℝ) (K K' : ℕ → ℝ),
      0 < c₀ → c₀ ≤ 1 → δ ≤ 1e-8 →
    ∀ (Cb CopAbs rowLoss rowDecay rowWindow rowPower rowWidth : ℝ),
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
        ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
          entryS0 L ≤ flowTime L β → flowTime L β ≤ T →
          let lam := flowLambda L β
          let ca : ℝ := ((1 / 250 : ℝ) / 8) / 4
          let a (b : ℝ) :=
            ⨆ θ : UnitAddTorus (Fin 6),
              max ((markVariance L b.toNNReal θ).toReal - K₀ * flowLambda L b ^ 2) 0
          (∀ θ : UnitAddTorus (Fin 6), phi L β θ < lam ^ 2 →
            markVariance L β θ ≤ ENNReal.ofReal ((K₀ / 2) * lam ^ 2)) ∧
          ∀ ε : ℝ, 0 < ε → ∀ᶠ b in 𝓝[>] (β : ℝ),
            (a b - a β) / (flowTime L b - flowTime L β) + d * a β ≤
              C * lam ^ (1 + ca) + ε := by
  obtain ⟨d, hd, H⟩ := h_dini_sup_via_torus_maximizers
  refine ⟨d, hd, ?_⟩
  intro δ M c₀ K K' h1 h2 h3 Cb CopAbs rowLoss rowDecay rowWindow rowPower rowWidth
  obtain ⟨τe₀, hτ, H3⟩ := H δ M c₀ K K' h1 h2 h3 Cb CopAbs rowLoss rowDecay rowWindow rowPower
    rowWidth
  refine ⟨τe₀, hτ, ?_⟩
  intro τe h4 h5 Klook profileOrder rowContactOrder rowMomentOrder rowTailOrder Re ae rowRadius
    rowThreshold rowCut CI Cweak Cop Cprofile Cmark Cform rowCutConst rowPairConst rowTailConst
    rowPivotalConst rowSourceConst rowTraceConst rowSplitConst rowEnvelopeConst
  obtain ⟨K₀, hK, C, hC, L₀, H4⟩ := H3 τe h4 h5 Klook profileOrder rowContactOrder rowMomentOrder
    rowTailOrder Re ae rowRadius rowThreshold rowCut CI Cweak Cop Cprofile Cmark Cform
    rowCutConst rowPairConst rowTailConst rowPivotalConst rowSourceConst rowTraceConst
    rowSplitConst rowEnvelopeConst
  refine ⟨K₀, hK, C, hC, L₀, ?_⟩
  intro L hL T hE β hβ h6 h7
  exact ((H4 L hL T hE).2 β hβ h6 h7)

end Z6
