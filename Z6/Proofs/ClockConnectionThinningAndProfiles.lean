module

public import Mathlib
public import Z6.Defs.Sec3
public import Z6.Defs.Sec5
public import Z6.Defs.Sec6
public import Z6.Defs.Frontier
public import Z6.Combinatorics.PivotalMonotone
public import Z6.Foundations.EntryParameters
public import Z6.Foundations.SquareDiagram
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.Defs.EntryStanding
public import Z6.Defs.Sec7
public import Z6.Defs.Sec9
public import Z6.Defs.Sec10
public import Z6.External.Russo
public import Z6.Combinatorics.PivotalOrder
public import Z6.Foundations.TwoPoint.Translation

/-!
# Clock connection thinning and profiles, conditional form

The connection inequality is the first conjunct; the second conjunct combines the thinned
two-point profile (the Fourier clause, guarded by 1 <= profileOrder) with the scalar clause, which
uses only the EntryHistory part of the standing entry bundle.
-/

public section

open MeasureTheory
open scoped NNReal ENNReal BigOperators
open Z6.TreeWitnesses (Site)
open MeasureTheory UnitAddTorus Classical
open scoped NNReal ENNReal Topology Pointwise ComplexConjugate
open MeasureTheory Filter
open MeasureTheory UnitAddTorus Filter
open Filter MeasureTheory UnitAddTorus Asymptotics
open scoped NNReal ENNReal Topology RealInnerProductSpace
open Filter MeasureTheory UnitAddTorus

namespace Z6

set_option linter.unusedVariables false in
/-- Conditional form of the clock connection thinning and profiles statement. -/
theorem clock_connection_thinning_and_profiles_of_inputs
    (h_clock_connection_thinning_inequality :
      ∀ (L : ℕ) (hL : 1 ≤ L) (γ β : ℝ≥0)
        (hγ : 0 < γ) (hγβ : γ ≤ β) (hβ : (β : ℝ≥0∞) < criticalIntensity L) (x : Site),
        open Classical in
        let p (r : ℝ≥0) := 1 - Real.exp (-((r : ℝ) * entryJ L))
        let q := p γ / p β
        let τ (r : ℝ) : ℝ := (twoPoint L r.toNNReal x).toReal
        let f (ω : Bond → Bool) : ℝ := if x ∈ cluster ω 0 then q ^ pivotalDist ω 0 x else 0
        let w (r : ℝ) := (rangeCount L : ℝ) * (Real.exp ((r - (γ : ℝ)) * entryJ L) - 1)
        let rhs (r : ℝ) :=
          w r * ((lossPDisp L r.toNNReal x).toReal - entryJ L * derivWithin τ (Set.Ici 0) r)
        0 < p β ∧ Integrable f (percolationMeasure L β) ∧
        (∀ r ∈ Set.Icc (γ : ℝ) (β : ℝ),
          DifferentiableWithinAt ℝ τ (Set.Ici 0) r ∧ lossPDisp L r.toNNReal x < ⊤) ∧
        IntervalIntegrable rhs volume (γ : ℝ) (β : ℝ) ∧
        let d := (∫ ω, f ω ∂percolationMeasure L β) - τ γ
        0 ≤ d ∧ d ≤ ∫ r in (γ : ℝ)..(β : ℝ), rhs r)
    (h_clock_thinned_two_point_profile :
      ∀ (Cb CopAbs : ℝ) (δ c₀ : ℝ) (K K' : ℕ → ℝ) (hδ : δ ≤ 1e-8) (hc₀ : 0 < c₀) (hc₀₁ : c₀ ≤ 1)
        (rowLoss rowDecay rowWindow rowPower rowWidth : ℝ),
        ∃ e₀ > (4 / 1000000 : ℝ), ∀ M_B : ℝ,
        ∃ τe₀ > (0 : ℝ), ∀ τe : ℝ, 0 < τe → τe ≤ τe₀ →
        ∀ (Klook : ℝ) (rowContactOrder rowMomentOrder rowTailOrder : ℕ)
          (Re ae rowRadius rowThreshold rowCut CI Cweak Cop Cprofile Cmark : ℝ) (Cform : ℕ → ℝ)
          (rowCutConst rowPairConst rowTailConst rowPivotalConst rowSourceConst rowTraceConst
            rowSplitConst rowEnvelopeConst : ℝ),
        ∀ (profileOrder : ℕ), 1 ≤ profileOrder → ∃ C > (0 : ℝ), ∃ L₀ : ℕ, ∀ L ≥ L₀, ∀ T : ℝ,
            EntryStanding L δ (max 2 M_B) c₀ K K' T
                Cb CopAbs Klook profileOrder Cop Cprofile Cmark Cform CI Cweak τe Re ae
                rowLoss rowDecay rowWindow rowPower rowWidth rowContactOrder rowMomentOrder rowTailOrder
                rowRadius rowThreshold rowCut rowCutConst rowPairConst rowTailConst rowPivotalConst
                rowSourceConst rowTraceConst rowSplitConst rowEnvelopeConst →
            ClockStoppedBounds L δ M_B (entryS0 L) T →
            ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
              entryS0 L ≤ flowTime L β → flowTime L β ≤ T →
              ∀ (z : ℝ) (k : EuclideanSpace ℝ (Fin 6)), 0 ≤ z →
                z ≤ flowLambda L β ^ (-(1 / 10 : ℝ)) →
                ‖k‖ * corrLength L β ≤ flowLambda L β ^ (-(1 / 1000000 : ℝ)) →
                open Classical in
                let f (x : Site) (ω : Bond → Bool) : ℝ :=
                  if x ∈ cluster ω 0 then clockTest (clockScale L β) z (pivotalDist ω 0 x) else 0
                let term (x : Site) :=
                  F16.latticePhase k x * ((∫ ω, f x ω ∂percolationMeasure L β) : ℂ)
                let fₖ := (∑' x, term x) / (chiReal L β : ℂ)
                0 < chiReal L β ∧ 0 < flowLambda L β ∧ z < clockScale L β ∧
                (∀ x, Integrable (f x) (percolationMeasure L β)) ∧ Summable term ∧
                ‖fₖ - (1 / (1 + z + (‖k‖ * corrLength L β) ^ 2 / 12) : ℝ)‖ ≤
                  C * flowLambda L β ^ e₀ * (1 + z) ^ 2)
    (h_clock_thinned_scalar_transform_and_susceptibility :
      ∀ (δ M_B c₀ : ℝ) (K K' : ℕ → ℝ) (hc₀ : 0 < c₀) (hc₀₁ : c₀ ≤ 1),
        ∃ C > (0 : ℝ), ∃ L₀ : ℕ, ∀ L ≥ L₀, ∀ T : ℝ,
          EntryHistory L δ (max 2 M_B) c₀ K K' T →
          ClockStoppedBounds L δ M_B (entryS0 L) T →
          ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
            entryS0 L ≤ flowTime L β → flowTime L β ≤ T →
            ∀ z ∈ Set.Icc (0 : ℝ) 1,
              let p (r : ℝ≥0) := 1 - Real.exp (-((r : ℝ) * entryJ L))
              let w (ω : Bond → Bool) :=
                ∑' x : cluster ω 0, clockTest (clockScale L β) z (pivotalDist ω 0 x)
              let f₀ := (∫ ω, w ω ∂percolationMeasure L β) / chiReal L β
              z < clockScale L β ∧ 0 < chiReal L β ∧
              Integrable w (percolationMeasure L β) ∧
              |f₀ - (1 + z)⁻¹| ≤ C * flowLambda L β ∧
              ∃ γ : ℝ≥0, 0 < γ ∧ γ ≤ β ∧ p γ = p β * (1 - z / clockScale L β) ∧
                0 < chiReal L γ ∧
                |chiReal L β / chiReal L γ - (1 + z)| ≤ C * flowLambda L β) :
    (∀ L : ℕ, 1 ≤ L → ∀ γ β : ℝ≥0, 0 < γ → γ ≤ β →
      (β : ℝ≥0∞) < criticalIntensity L → ∀ x : Site,
      open Classical in
      let p (r : ℝ≥0) := 1 - Real.exp (-((r : ℝ) * entryJ L))
      let q := p γ / p β
      let τ (r : ℝ) : ℝ := (twoPoint L r.toNNReal x).toReal
      let f (ω : Bond → Bool) : ℝ := if x ∈ cluster ω 0 then q ^ pivotalDist ω 0 x else 0
      let w (r : ℝ) := (rangeCount L : ℝ) * (Real.exp ((r - (γ : ℝ)) * entryJ L) - 1)
      let rhs (r : ℝ) :=
        w r * ((lossPDisp L r.toNNReal x).toReal - entryJ L * derivWithin τ (Set.Ici 0) r)
      0 < p β ∧ Integrable f (percolationMeasure L β) ∧
      (∀ r ∈ Set.Icc (γ : ℝ) (β : ℝ),
        DifferentiableWithinAt ℝ τ (Set.Ici 0) r ∧ lossPDisp L r.toNNReal x < ⊤) ∧
      IntervalIntegrable rhs volume (γ : ℝ) (β : ℝ) ∧
      let d := (∫ ω, f ω ∂percolationMeasure L β) - τ γ
      0 ≤ d ∧ d ≤ ∫ r in (γ : ℝ)..(β : ℝ), rhs r) ∧
    (∀ (δ c₀ : ℝ) (K K' : ℕ → ℝ), 0 < c₀ → c₀ ≤ 1 → δ ≤ 1e-8 →
    ∀ (Cb CopAbs rowLoss rowDecay rowWindow rowPower rowWidth : ℝ),
    ∃ e₀ > (4 / 1000000 : ℝ), ∀ M_B : ℝ,
    ∃ τe₀ > (0 : ℝ), ∀ τe : ℝ, 0 < τe → τe ≤ τe₀ →
    ∀ (rowContactOrder rowMomentOrder rowTailOrder : ℕ)
      (Re ae rowRadius rowThreshold rowCut CI Cweak Cop : ℝ)
      (rowCutConst rowPairConst rowTailConst rowPivotalConst rowSourceConst rowTraceConst
        rowSplitConst rowEnvelopeConst : ℝ),
    ∀ (Klook : ℝ) (profileOrder : ℕ) (Cprofile Cmark : ℝ) (Cform : ℕ → ℝ),
    (1 ≤ profileOrder → ∃ C > (0 : ℝ), ∃ L₀ : ℕ, ∀ L ≥ L₀, ∀ T : ℝ,
            EntryStanding L δ (max 2 M_B) c₀ K K' T
                Cb CopAbs Klook profileOrder Cop Cprofile Cmark Cform CI Cweak τe Re ae
                rowLoss rowDecay rowWindow rowPower rowWidth rowContactOrder rowMomentOrder rowTailOrder
                rowRadius rowThreshold rowCut rowCutConst rowPairConst rowTailConst rowPivotalConst
                rowSourceConst rowTraceConst rowSplitConst rowEnvelopeConst →
            ClockStoppedBounds L δ M_B (entryS0 L) T →
            ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
              entryS0 L ≤ flowTime L β → flowTime L β ≤ T →
              ∀ (z : ℝ) (k : EuclideanSpace ℝ (Fin 6)), 0 ≤ z →
                z ≤ flowLambda L β ^ (-(1 / 10 : ℝ)) →
                ‖k‖ * corrLength L β ≤ flowLambda L β ^ (-(1 / 1000000 : ℝ)) →
                open Classical in
                let f (x : Site) (ω : Bond → Bool) : ℝ :=
                  if x ∈ cluster ω 0 then clockTest (clockScale L β) z (pivotalDist ω 0 x) else 0
                let term (x : Site) :=
                  F16.latticePhase k x * ((∫ ω, f x ω ∂percolationMeasure L β) : ℂ)
                let fₖ := (∑' x, term x) / (chiReal L β : ℂ)
                0 < chiReal L β ∧ 0 < flowLambda L β ∧ z < clockScale L β ∧
                (∀ x, Integrable (f x) (percolationMeasure L β)) ∧ Summable term ∧
                ‖fₖ - (1 / (1 + z + (‖k‖ * corrLength L β) ^ 2 / 12) : ℝ)‖ ≤
                  C * flowLambda L β ^ e₀ * (1 + z) ^ 2) ∧
      (∃ C > (0 : ℝ), ∃ L₀ : ℕ, ∀ L ≥ L₀, ∀ T : ℝ,
        EntryStanding L δ (max 2 M_B) c₀ K K' T
            Cb CopAbs Klook profileOrder Cop Cprofile Cmark Cform CI Cweak τe Re ae
            rowLoss rowDecay rowWindow rowPower rowWidth rowContactOrder rowMomentOrder rowTailOrder
            rowRadius rowThreshold rowCut rowCutConst rowPairConst rowTailConst rowPivotalConst
            rowSourceConst rowTraceConst rowSplitConst rowEnvelopeConst →
        ClockStoppedBounds L δ M_B (entryS0 L) T →
        ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
          entryS0 L ≤ flowTime L β → flowTime L β ≤ T →
          ∀ z ∈ Set.Icc (0 : ℝ) 1,
            let p (r : ℝ≥0) := 1 - Real.exp (-((r : ℝ) * entryJ L))
            let w (ω : Bond → Bool) :=
              ∑' x : cluster ω 0, clockTest (clockScale L β) z (pivotalDist ω 0 x)
            let f₀ := (∫ ω, w ω ∂percolationMeasure L β) / chiReal L β
            z < clockScale L β ∧ 0 < chiReal L β ∧
            Integrable w (percolationMeasure L β) ∧
            |f₀ - (1 + z)⁻¹| ≤ C * flowLambda L β ∧
            ∃ γ : ℝ≥0, 0 < γ ∧ γ ≤ β ∧ p γ = p β * (1 - z / clockScale L β) ∧
              0 < chiReal L γ ∧
              |chiReal L β / chiReal L γ - (1 + z)| ≤ C * flowLambda L β)) := by
  refine ⟨fun L hL γ β hγ hγβ hβ x => h_clock_connection_thinning_inequality L hL γ β hγ hγβ hβ x, ?_⟩
  intro δ c₀ K K' hc₀ hc₀₁ hδ Cb CopAbs rowLoss rowDecay rowWindow rowPower rowWidth
  obtain ⟨e₀, he₀, hprof⟩ := h_clock_thinned_two_point_profile Cb CopAbs δ c₀ K K' hδ hc₀ hc₀₁
    rowLoss rowDecay rowWindow rowPower rowWidth
  refine ⟨e₀, he₀, fun M_B => ?_⟩
  obtain ⟨τe₀, hτe₀, hp2⟩ := hprof M_B
  refine ⟨τe₀, hτe₀, fun τe h1 h2 rowContactOrder rowMomentOrder rowTailOrder Re ae rowRadius
    rowThreshold rowCut CI Cweak Cop rowCutConst rowPairConst rowTailConst rowPivotalConst
    rowSourceConst rowTraceConst rowSplitConst rowEnvelopeConst Klook profileOrder Cprofile Cmark
    Cform => ⟨fun hpo => ?_, ?_⟩⟩
  · exact hp2 τe h1 h2 Klook rowContactOrder rowMomentOrder rowTailOrder Re ae rowRadius
      rowThreshold rowCut CI Cweak Cop Cprofile Cmark Cform rowCutConst rowPairConst rowTailConst
      rowPivotalConst rowSourceConst rowTraceConst rowSplitConst rowEnvelopeConst profileOrder hpo
  · obtain ⟨C, hC, L₀, h⟩ := h_clock_thinned_scalar_transform_and_susceptibility δ M_B c₀ K K'
      hc₀ hc₀₁
    exact ⟨C, hC, L₀, fun L hL T hE hS => h L hL T hE.1 hS⟩

end Z6
