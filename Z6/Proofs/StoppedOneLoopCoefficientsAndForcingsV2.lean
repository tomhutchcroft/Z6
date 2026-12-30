module

public import Mathlib
public import Z6.Defs.Sec3
public import Z6.Defs.Sec5
public import Z6.Defs.Sec6
public import Z6.Defs.Frontier
public import Z6.Combinatorics.PivotalMonotone
public import Z6.Foundations.EntryParameters
public import Z6.Foundations.SquareDiagram
public import Z6.External.Russo
public import Z6.Combinatorics.PivotalOrder
public import Z6.Defs.Sec7
public import Z6.Defs.Sec9
public import Z6.Defs.Sec10
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.Defs.EntryStanding

/-!
# Stopped one-loop coefficients and forcings

The common rank and large-range threshold combine the loss estimates and scalar forcing estimates
on the stopped interval.
-/

public section

open Classical Filter MeasureTheory UnitAddTorus
open scoped DiscreteConvolution NNReal ENNReal Topology RealInnerProductSpace

namespace Z6

namespace Auxiliary2495

/-- Restrict the H5 entry estimates to a smaller upper rank. -/
theorem entryFixedRank_antitone {Cboundary : ℝ} {R R' : ℕ} {ν γ c : ℝ} {order : ℕ} {C : ℝ}
    {L : ℕ} (hR : R' ≤ R) (h : EntryFixedRank Cboundary R ν γ c order C L) :
    EntryFixedRank Cboundary R' ν γ c order C L := by
  rcases h with ⟨hν, hc, hγ, horder, hhistory⟩
  refine ⟨hν, hc, hγ, horder, ?_⟩
  intro β hβ hs ht
  obtain ⟨htop, hcycle, hloss⟩ := hhistory β hβ hs ht
  refine ⟨?_, ?_, ?_⟩
  · intro k _ hk hrank
    exact htop k hk (hrank.trans hR)
  · refine ⟨hcycle.1, ?_⟩
    intro r _ hr hrank
    exact hcycle.2 r hr (hrank.trans hR)
  · intro n _ hrank
    exact hloss n (hrank.trans hR)

end Auxiliary2495

set_option linter.unusedVariables false in
/-- Conditional on the loss coefficient bounds and scalar forcing bounds. -/
theorem stopped_one_loop_coefficients_and_forcings_of_inputs_v2
    (h_stopped_one_loop_loss_coefficient_bounds :
      ∀ (Cboundary : ℝ) (hCboundary : 0 < Cboundary) (Cb CopAbs : ℝ) (δ M c₀ : ℝ) (K K' : ℕ → ℝ)
    (hδ : δ ≤ 1e-8) (hc₀ : 0 < c₀) (hc₀₁ : c₀ ≤ 1) (rowLoss rowDecay rowWindow rowPower rowWidth : ℝ),
    ∀ ε > (0 : ℝ), ∃ N : ℕ, 2701 ≤ N ∧ Odd N ∧
    ∃ τe₀ > (0 : ℝ), ∀ τe : ℝ, 0 < τe → τe ≤ τe₀ →
    ∀ (Klook : ℝ) (profileOrder rowContactOrder rowMomentOrder rowTailOrder : ℕ)
      (Re ae rowRadius rowThreshold rowCut CI Cweak Cop Cprofile Cmark : ℝ) (Cform : ℕ → ℝ)
      (rowCutConst rowPairConst rowTailConst rowPivotalConst rowSourceConst rowTraceConst
        rowSplitConst rowEnvelopeConst : ℝ),
    1 ≤ profileOrder →
    ∀ γ ce Ce : ℝ, 0 < γ → 0 < ce → 0 < Ce →
    ∃ L₀ : ℕ, ∀ L ≥ L₀, ∀ T, EntryStanding L δ M c₀ K K' T
        Cb CopAbs Klook profileOrder Cop Cprofile Cmark Cform CI Cweak τe Re ae
        rowLoss rowDecay rowWindow rowPower rowWidth rowContactOrder rowMomentOrder rowTailOrder
        rowRadius rowThreshold rowCut rowCutConst rowPairConst rowTailConst rowPivotalConst
        rowSourceConst rowTraceConst rowSplitConst rowEnvelopeConst →
      EntryFixedRank Cboundary (N + 3) (1 / 2) γ ce 1 Ce L →
      ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
        entryS0 L ≤ flowTime L β → flowTime L β ≤ T →
        let U := cycleUnitU L β 2
        let ζ := zetaReal L β
        let P := (lossP L β).toReal
        let Q := lossQ L β
        let P₂ := (lossP2 L β).toReal
        let A := markedPathDeficit L β 1 0
        let H₂ := secondMomentPathDeficit L β 1
        let r₂ := fun z => ‖latticeEuclid z‖ ^ 2 * lossRDisp L β z
        lossP L β < ⊤ ∧ lossP2 L β < ⊤ ∧ Summable r₂ ∧
        ContDiffAt ℝ 2 (phasedCycleSum L β 2 1) 0 ∧
        ContDiffAt ℝ 2 (phasedPathDeficit L β 1) 0 ∧
        |P / U - 1| + |Q / U - 1| + |P₂ / (U * ζ) - 3 / 2| +
          |A / (U * ζ) - 1 / 4| + |H₂ / (U * ζ) - 3 / 2| < ε ∧
        |spatialCycleCoeff L β 2 1 - 11 / 5| + |spatialPathDeficitCoeff L β 1 - 43 / 20| < ε ∧
        |(P + 2 * Q) / U - 3| < ε ∧
        |(3 * P₂ + 6 * (A + H₂)) / (U * ζ) - 15| < ε ∧
        |(∑' z, r₂ z) / (U * xiSqReal L β) - 13 / 2| < ε)
    (h_stopped_one_loop_scalar_forcing_bounds :
      ∀ (Cboundary : ℝ) (hCboundary : 0 < Cboundary) (Cb CopAbs : ℝ) (δ M c₀ Cvar : ℝ) (K K' : ℕ → ℝ)
    (hδ : δ ≤ 1e-8) (hc₀ : 0 < c₀) (hc₀₁ : c₀ ≤ 1) (rowLoss rowDecay rowWindow rowPower rowWidth : ℝ),
    ∀ ε > (0 : ℝ), ∃ N : ℕ, 2701 ≤ N ∧ Odd N ∧
    ∃ τe₀ > (0 : ℝ), ∀ τe : ℝ, 0 < τe → τe ≤ τe₀ →
    ∀ (Klook : ℝ) (profileOrder rowContactOrder rowMomentOrder rowTailOrder : ℕ)
      (Re ae rowRadius rowThreshold rowCut CI Cweak Cop Cprofile Cmark : ℝ) (Cform : ℕ → ℝ)
      (rowCutConst rowPairConst rowTailConst rowPivotalConst rowSourceConst rowTraceConst
        rowSplitConst rowEnvelopeConst : ℝ),
    1 ≤ profileOrder →
    ∀ γ ce Ce : ℝ, 0 < γ → 0 < ce → 0 < Ce →
    ∃ L₀ : ℕ, ∀ L ≥ L₀, ∀ T, EntryStanding L δ M c₀ K K' T
        Cb CopAbs Klook profileOrder Cop Cprofile Cmark Cform CI Cweak τe Re ae
        rowLoss rowDecay rowWindow rowPower rowWidth rowContactOrder rowMomentOrder rowTailOrder
        rowRadius rowThreshold rowCut rowCutConst rowPairConst rowTailConst rowPivotalConst
        rowSourceConst rowTraceConst rowSplitConst rowEnvelopeConst →
      EntryFixedRank Cboundary (N + 3) (1 / 2) γ ce 1 Ce L →
      EntryStrictVariance Cvar L →
      ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
        entryS0 L ≤ flowTime L β → flowTime L β ≤ T →
        let lam := flowLambda L β
        let G := flowG L β
        let χ := chiReal L β
        let m₂ : ℝ → ℝ := fun b => (volumeSecondMoment L b.toNNReal).toReal
        let s₂ : ℝ → ℝ := fun b => (spatialSecondMoment L b.toNNReal).toReal
        let V := derivWithin (derivWithin m₂ (Set.Ici 0)) (Set.Ici 0) β /
          (G ^ 2 * χ ^ 2 * m₂ β) - 12 - 6 * vRate L β - (2 / 3) * vRate L β ^ 2
        let S := derivWithin (derivWithin s₂ (Set.Ici 0)) (Set.Ici 0) β /
          (G ^ 2 * χ ^ 2 * s₂ β) - 6 - 4 * uRate L β
        (∀ᶠ b in 𝓝[Set.Ici 0] (β : ℝ), DifferentiableWithinAt ℝ m₂ (Set.Ici 0) b) ∧
        DifferentiableWithinAt ℝ (derivWithin m₂ (Set.Ici 0)) (Set.Ici 0) β ∧
        (∀ᶠ b in 𝓝[Set.Ici 0] (β : ℝ), DifferentiableWithinAt ℝ s₂ (Set.Ici 0) b) ∧
        DifferentiableWithinAt ℝ (derivWithin s₂ (Set.Ici 0)) (Set.Ici 0) β ∧
        |gRate L β + 3 * lam| < ε * lam ∧
        |V + 15 * lam| < ε * lam ∧
        |S + (13 / 2) * lam| < ε * lam)
    (Cboundary : ℝ) (hCboundary : 0 < Cboundary) (Cb CopAbs : ℝ) (δ M c₀ Cvar : ℝ) (K K' : ℕ → ℝ)
    (hδ : δ ≤ 1e-8) (hc₀ : 0 < c₀) (hc₀₁ : c₀ ≤ 1) (rowLoss rowDecay rowWindow rowPower rowWidth : ℝ) :
    ∀ ε > (0 : ℝ), ∃ N : ℕ, 2701 ≤ N ∧ Odd N ∧
    ∃ τe₀ > (0 : ℝ), ∀ τe : ℝ, 0 < τe → τe ≤ τe₀ →
    ∀ (Klook : ℝ) (profileOrder rowContactOrder rowMomentOrder rowTailOrder : ℕ)
      (Re ae rowRadius rowThreshold rowCut CI Cweak Cop Cprofile Cmark : ℝ) (Cform : ℕ → ℝ)
      (rowCutConst rowPairConst rowTailConst rowPivotalConst rowSourceConst rowTraceConst
        rowSplitConst rowEnvelopeConst : ℝ),
    1 ≤ profileOrder →
    ∀ γ ce Ce : ℝ, 0 < γ → 0 < ce → 0 < Ce →
    ∃ L₀ : ℕ, ∀ L ≥ L₀, ∀ T, EntryStanding L δ M c₀ K K' T
        Cb CopAbs Klook profileOrder Cop Cprofile Cmark Cform CI Cweak τe Re ae
        rowLoss rowDecay rowWindow rowPower rowWidth rowContactOrder rowMomentOrder rowTailOrder
        rowRadius rowThreshold rowCut rowCutConst rowPairConst rowTailConst rowPivotalConst
        rowSourceConst rowTraceConst rowSplitConst rowEnvelopeConst →
      EntryFixedRank Cboundary (N + 3) (1 / 2) γ ce 1 Ce L →
      EntryStrictVariance Cvar L →
      ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
        entryS0 L ≤ flowTime L β → flowTime L β ≤ T →
        (
          let U := cycleUnitU L β 2
          let ζ := zetaReal L β
          let P := (lossP L β).toReal
          let Q := lossQ L β
          let P₂ := (lossP2 L β).toReal
          let A := markedPathDeficit L β 1 0
          let H₂ := secondMomentPathDeficit L β 1
          let r₂ := fun z => ‖latticeEuclid z‖ ^ 2 * lossRDisp L β z
          lossP L β < ⊤ ∧ lossP2 L β < ⊤ ∧ Summable r₂ ∧
          ContDiffAt ℝ 2 (phasedCycleSum L β 2 1) 0 ∧
          ContDiffAt ℝ 2 (phasedPathDeficit L β 1) 0 ∧
          |P / U - 1| + |Q / U - 1| + |P₂ / (U * ζ) - 3 / 2| +
            |A / (U * ζ) - 1 / 4| + |H₂ / (U * ζ) - 3 / 2| < ε ∧
          |spatialCycleCoeff L β 2 1 - 11 / 5| + |spatialPathDeficitCoeff L β 1 - 43 / 20| < ε ∧
          |(P + 2 * Q) / U - 3| < ε ∧
          |(3 * P₂ + 6 * (A + H₂)) / (U * ζ) - 15| < ε ∧
          |(∑' z, r₂ z) / (U * xiSqReal L β) - 13 / 2| < ε
        ) ∧
        (
          let lam := flowLambda L β
          let G := flowG L β
          let χ := chiReal L β
          let m₂ : ℝ → ℝ := fun b => (volumeSecondMoment L b.toNNReal).toReal
          let s₂ : ℝ → ℝ := fun b => (spatialSecondMoment L b.toNNReal).toReal
          let V := derivWithin (derivWithin m₂ (Set.Ici 0)) (Set.Ici 0) β /
            (G ^ 2 * χ ^ 2 * m₂ β) - 12 - 6 * vRate L β - (2 / 3) * vRate L β ^ 2
          let S := derivWithin (derivWithin s₂ (Set.Ici 0)) (Set.Ici 0) β /
            (G ^ 2 * χ ^ 2 * s₂ β) - 6 - 4 * uRate L β
          (∀ᶠ b in 𝓝[Set.Ici 0] (β : ℝ), DifferentiableWithinAt ℝ m₂ (Set.Ici 0) b) ∧
          DifferentiableWithinAt ℝ (derivWithin m₂ (Set.Ici 0)) (Set.Ici 0) β ∧
          (∀ᶠ b in 𝓝[Set.Ici 0] (β : ℝ), DifferentiableWithinAt ℝ s₂ (Set.Ici 0) b) ∧
          DifferentiableWithinAt ℝ (derivWithin s₂ (Set.Ici 0)) (Set.Ici 0) β ∧
          |gRate L β + 3 * lam| < ε * lam ∧
          |V + 15 * lam| < ε * lam ∧
          |S + (13 / 2) * lam| < ε * lam
        ) := by
  intro ε hε
  obtain ⟨Nloss, hNloss, hOddLoss, τloss, hτloss, lossBounds⟩ :=
    h_stopped_one_loop_loss_coefficient_bounds Cboundary hCboundary Cb CopAbs δ M c₀ K K'
      hδ hc₀ hc₀₁ rowLoss rowDecay rowWindow rowPower rowWidth ε hε
  obtain ⟨Nforcing, _, hOddForcing, τforcing, hτforcing, forcingBounds⟩ :=
    h_stopped_one_loop_scalar_forcing_bounds Cboundary hCboundary Cb CopAbs δ M c₀ Cvar K K'
      hδ hc₀ hc₀₁ rowLoss rowDecay rowWindow rowPower rowWidth ε hε
  refine ⟨max Nloss Nforcing, hNloss.trans (le_max_left _ _), ?_,
    min τloss τforcing, lt_min hτloss hτforcing, ?_⟩
  · rcases le_total Nloss Nforcing with h | h
    · simpa only [max_eq_right h] using hOddForcing
    · simpa only [max_eq_left h] using hOddLoss
  intro τe hτe hτe₀ Klook profileOrder rowContactOrder rowMomentOrder rowTailOrder
    Re ae rowRadius rowThreshold rowCut CI Cweak Cop Cprofile Cmark Cform
    rowCutConst rowPairConst rowTailConst rowPivotalConst rowSourceConst rowTraceConst
    rowSplitConst rowEnvelopeConst hpo γ ce Ce hγ hce hCe
  obtain ⟨Lloss, lossAt⟩ :=
    lossBounds τe hτe (hτe₀.trans (min_le_left _ _)) Klook profileOrder
      rowContactOrder rowMomentOrder rowTailOrder Re ae rowRadius rowThreshold rowCut CI Cweak
      Cop Cprofile Cmark Cform rowCutConst rowPairConst rowTailConst rowPivotalConst
      rowSourceConst rowTraceConst rowSplitConst rowEnvelopeConst hpo γ ce Ce hγ hce hCe
  obtain ⟨Lforcing, forcingAt⟩ :=
    forcingBounds τe hτe (hτe₀.trans (min_le_right _ _)) Klook profileOrder
      rowContactOrder rowMomentOrder rowTailOrder Re ae rowRadius rowThreshold rowCut CI Cweak
      Cop Cprofile Cmark Cform rowCutConst rowPairConst rowTailConst rowPivotalConst
      rowSourceConst rowTraceConst rowSplitConst rowEnvelopeConst hpo γ ce Ce hγ hce hCe
  refine ⟨max Lloss Lforcing, ?_⟩
  intro L hL T hstanding hfixed hvariance β hβ hs ht
  have hfixedLoss := Auxiliary2495.entryFixedRank_antitone (Nat.add_le_add_right (le_max_left _ _) 3) hfixed
  have hfixedForcing :=
    Auxiliary2495.entryFixedRank_antitone (Nat.add_le_add_right (le_max_right _ _) 3) hfixed
  exact ⟨lossAt L ((le_max_left _ _).trans hL) T hstanding hfixedLoss β hβ hs ht,
    forcingAt L ((le_max_right _ _).trans hL) T hstanding hfixedForcing hvariance β hβ hs ht⟩

end Z6
