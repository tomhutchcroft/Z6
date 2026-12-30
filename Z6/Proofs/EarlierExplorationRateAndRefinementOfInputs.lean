module

public import Mathlib
public import Z6.Combinatorics.PivotalMonotone
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.Defs.EntryStanding
public import Z6.Defs.Frontier
public import Z6.Defs.Sec3
public import Z6.Defs.Sec5
public import Z6.Defs.Sec6
public import Z6.Defs.Sec8
public import Z6.External.Russo
public import Z6.Foundations.EntryParameters
import Z6.Proofs.EarlierExplorationRateAndRefinementAux
import Z6.Proofs.EarlierExplorationRateAndRefinementAux2
import Z6.Proofs.EarlierExplorationRateAndRefinementAux3
public import Z6.Proofs.EarlierExplorationRateAndRefinementAux
public import Z6.Proofs.EarlierExplorationRateAndRefinementAux2
public import Z6.Proofs.EarlierExplorationRateAndRefinementAux3
import Z6.Proofs.EarlierExplorationRateAndRefinementAux5
import Z6.Proofs.EarlierExplorationRateAndRefinementConjN
import Z6.Proofs.ExplorationRateCrudeBound
import Z6.Proofs.ExplorationRateCrudeBoundAlt
import Z6.Proofs.ExplorationRateHighPart
import Z6.Proofs.LatticeNikolskiiBandlimited
import Z6.Proofs.LargeContactLowFrequencyCap
import Z6.Assembly.RootedTestTreeNorm
import Z6.Assembly.StoppedScaleWindow
import Z6.Concentration.FourierTree
import Z6.Foundations.SmallFrequency

public section

open MeasureTheory UnitAddTorus Filter
open scoped NNReal ENNReal Topology ComplexConjugate

namespace Z6

theorem earlier_exploration_rate_and_refinement_of_inputs
    (h_earlier_exploration_general_test_bound :
      ∀ (W : ℝ) (_hW : 0 < W) (m : ℝ) (_hm : 1 ≤ m) (ρ : ℝ) (_hρ : 0 < ρ)
    (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (_hδ : δ ≤ 1e-8) (_hc₀ : 0 < c₀) (_hc₀1 : c₀ ≤ 1),
        ∃ C > (0 : ℝ), ∀ n : ℕ, m ≤ (n : ℝ) →
        ∃ Cρ > (0 : ℝ), ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → ∀ T : ℝ,
              EntryHistory L δ M c₀ K K' T →
            ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
              entryS0 L ≤ flowTime L β → flowTime L β ≤ T →
            ∀ βy : ℝ≥0, βy ≤ β → entryS0 L / 2 ≤ flowTime L βy →
                flowLambda L β ^ W * chiReal L β ≤ chiReal L βy →
                chiReal L βy ≤ chiReal L β / 2 →
            ∀ (g : (Fin 6 → ℤ) → ℝ≥0∞),
            ∀ (Mg Λ : ℝ), 0 < Mg → 1 ≤ Λ →
              let Hg := fun p : Set (Fin 6 → ℤ) × (Fin 6 → ℤ) => testedSum g p.1 p.2
              let U := fun p : Set (Fin 6 → ℤ) × (Fin 6 → ℤ) =>
                explorationRate L βy g p.1 p.2
              ((eLpNorm Hg (ENNReal.ofReal (n : ℝ)) (rootedLaw L β) ≤ ENNReal.ofReal Mg) ∧
              (∫⁻ p, finLift (fun C =>
                  ∑' i : {i : (Fin 6 → ℤ) // i ∉ C}, ENNReal.ofReal (attachWeight L C i) *
                    ∫⁻ ω, testedSum g (clusterOff C ω i) p.2 ^ n
                      ∂percolationMeasure L βy) p.1 ∂rootedLaw L β) ≤ ENNReal.ofReal (Λ * chiReal L β * Mg ^ n) ∧
              eLpNorm U (ENNReal.ofReal (2 * m)) (rootedLaw L β) ≤ ENNReal.ofReal (Λ * chiReal L β * Mg) ∧
              ENNReal.ofReal (zetaReal L β) *
                (∑' v : (Fin 6 → ℤ), twoPoint L β v * g v) ≤
                ENNReal.ofReal (Λ * chiReal L β * Mg)) →
              eLpNorm U (ENNReal.ofReal m) (rootedLaw L β) ≤ ENNReal.ofReal
                (C * flowG L β * chiReal L βy * Mg * flowLambda L β ^ (-2 * ρ) +
                  Cρ * Λ ^ 2 * chiReal L β * Mg *
                    flowLambda L β ^ (((n : ℝ) - 1) * ρ / (2 * m))))
    (h_earlier_exploration_test_hypotheses :
      ∀ (W : ℝ) (_hW : 0 < W) (q₀ : ℝ) (_hq₀ : 3 < q₀) (_hq₄ : q₀ ≤ 4) (m : ℝ) (_hm : 1 ≤ m) (P' A : ℝ) (_hP' : 0 < P') (_hA : 0 < A) (Cb CopAbs : ℝ) (δ M c₀ : ℝ)
    (K K' : ℕ → ℝ) (_hδ : δ ≤ 1e-8) (_hc₀ : 0 < c₀) (_hc₀1 : c₀ ≤ 1)
    (rowLoss rowDecay rowWindow rowPower rowWidth : ℝ),
        ∃ τe₀ > (0 : ℝ), ∀ τe : ℝ, 0 < τe → τe ≤ τe₀ →
            ∀ (Klook : ℝ) (profileOrder rowContactOrder rowMomentOrder rowTailOrder : ℕ)
              (Re ae rowRadius rowThreshold rowCut CI Cweak Cop Cprofile Cmark : ℝ) (Cform : ℕ → ℝ)
              (rowCutConst rowPairConst rowTailConst rowPivotalConst rowSourceConst rowTraceConst
                rowSplitConst rowEnvelopeConst : ℝ),
            ∃ D > (0 : ℝ), ∀ n : ℕ, m ≤ (n : ℝ) →
            ∃ C > (0 : ℝ), ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → ∀ T : ℝ,
              EntryStanding L δ M c₀ K K' T
                  Cb CopAbs Klook profileOrder Cop Cprofile Cmark Cform CI Cweak τe Re ae
                  rowLoss rowDecay rowWindow rowPower rowWidth rowContactOrder rowMomentOrder rowTailOrder
                  rowRadius rowThreshold rowCut rowCutConst rowPairConst rowTailConst rowPivotalConst
                  rowSourceConst rowTraceConst rowSplitConst rowEnvelopeConst →
            ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
              entryS0 L ≤ flowTime L β → flowTime L β ≤ T →
            ∀ βy : ℝ≥0, βy ≤ β → entryS0 L / 2 ≤ flowTime L βy →
                flowLambda L β ^ W * chiReal L β ≤ chiReal L βy →
                chiReal L βy ≤ chiReal L β / 2 →
            ∀ (g : (Fin 6 → ℤ) → ℝ≥0∞),
              eLpNorm g 1 Measure.count + eLpNorm g 2 Measure.count + (∑' v : (Fin 6 → ℤ), ENNReal.ofReal (normalizedTwoPoint L β v) * g v) ≤ ENNReal.ofReal (flowLambda L β ^ (-A)) →
              ENNReal.ofReal (corrLength L β ^ 6) *
                (∑' v : (Fin 6 → ℤ), ENNReal.ofReal (normalizedTwoPoint L β v) * g v) ≤
                ENNReal.ofReal (flowLambda L β ^ (-A)) *
                  scaledNorm L β (ENNReal.ofReal (q₀ / 2)) (fun x => (g x).toReal) →
              ENNReal.ofReal (flowLambda L β ^ P') < scaledNorm L β (ENNReal.ofReal (q₀ / 2)) (fun x => (g x).toReal) →
              let Mg := C * (Real.log (1 / flowLambda L β)) ^ C * chiReal L β ^ 2 / corrLength L β ^ 6 *
                (scaledNorm L β (ENNReal.ofReal (q₀ / 2)) (fun x => (g x).toReal)).toReal
              let Λ := flowLambda L β ^ (-D)
              let Hg := fun p : Set (Fin 6 → ℤ) × (Fin 6 → ℤ) => testedSum g p.1 p.2
              let U := fun p : Set (Fin 6 → ℤ) × (Fin 6 → ℤ) =>
                explorationRate L βy g p.1 p.2
              0 < Mg ∧ 1 ≤ Λ ∧ ((eLpNorm Hg (ENNReal.ofReal (n : ℝ)) (rootedLaw L β) ≤ ENNReal.ofReal Mg) ∧
              (∫⁻ p, finLift (fun C =>
                  ∑' i : {i : (Fin 6 → ℤ) // i ∉ C}, ENNReal.ofReal (attachWeight L C i) *
                    ∫⁻ ω, testedSum g (clusterOff C ω i) p.2 ^ n
                      ∂percolationMeasure L βy) p.1 ∂rootedLaw L β) ≤ ENNReal.ofReal (Λ * chiReal L β * Mg ^ n) ∧
              eLpNorm U (ENNReal.ofReal (2 * m)) (rootedLaw L β) ≤ ENNReal.ofReal (Λ * chiReal L β * Mg) ∧
              ENNReal.ofReal (zetaReal L β) *
                (∑' v : (Fin 6 → ℤ), twoPoint L β v * g v) ≤
                ENNReal.ofReal (Λ * chiReal L β * Mg)))
    (h_earlier_exploration_test_hypotheses_refined :
      ∀ (W : ℝ) (_hW : 0 < W) (q₀ : ℝ) (_hq₀ : 3 < q₀) (_hq₄ : q₀ ≤ 4) (m : ℝ) (_hm : 1 ≤ m) (P' A : ℝ) (_hP' : 0 < P') (_hA : 0 < A) (Cb CopAbs : ℝ) (δ M c₀ : ℝ)
    (K K' : ℕ → ℝ) (_hδ : δ ≤ 1e-8) (_hc₀ : 0 < c₀) (_hc₀1 : c₀ ≤ 1)
    (rowLoss rowDecay rowWindow rowPower rowWidth : ℝ),
        ∃ τe₀ > (0 : ℝ), ∀ τe : ℝ, 0 < τe → τe ≤ τe₀ →
            ∀ (Klook : ℝ) (profileOrder rowContactOrder rowMomentOrder rowTailOrder : ℕ)
              (Re ae rowRadius rowThreshold rowCut CI Cweak Cop Cprofile Cmark : ℝ) (Cform : ℕ → ℝ)
              (rowCutConst rowPairConst rowTailConst rowPivotalConst rowSourceConst rowTraceConst
                rowSplitConst rowEnvelopeConst : ℝ),
            ∀ ε Cₑ : ℝ, 0 < ε → 0 < Cₑ → 6 < q₀ * (2 - ε) →
            ∃ D > (0 : ℝ), ∀ n : ℕ, m ≤ (n : ℝ) →
            ∃ C > (0 : ℝ), ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → ∀ T : ℝ,
              EntryStanding L δ M c₀ K K' T
                  Cb CopAbs Klook profileOrder Cop Cprofile Cmark Cform CI Cweak τe Re ae
                  rowLoss rowDecay rowWindow rowPower rowWidth rowContactOrder rowMomentOrder rowTailOrder
                  rowRadius rowThreshold rowCut rowCutConst rowPairConst rowTailConst rowPivotalConst
                  rowSourceConst rowTraceConst rowSplitConst rowEnvelopeConst →
            ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
              entryS0 L ≤ flowTime L β → flowTime L β ≤ T →
            ∀ βy : ℝ≥0, βy ≤ β → entryS0 L / 2 ≤ flowTime L βy →
                flowLambda L β ^ W * chiReal L β ≤ chiReal L βy →
                chiReal L βy ≤ chiReal L β / 2 →
            ∀ R : ℝ, 1 ≤ R →
            (∀ b : ℝ≥0, βy ≤ b → b ≤ β → flowV L b * R ^ 2 ≤ 1 ∧
              (∀ θ : UnitAddTorus (Fin 6), torusFreqNorm θ * corrLength L b ≤ (n : ℝ) * R →
                phi L b θ ≤ Cₑ * (1 + torusFreqNorm θ * corrLength L b) ^ (-2 + ε) ∧
                (markedKernelHat L b θ).re ≤ Cₑ * (1 + torusFreqNorm θ * corrLength L b) ^ (-4 + 2 * ε))) →
            ∀ (g : (Fin 6 → ℤ) → ℝ≥0∞),
              eLpNorm g 1 Measure.count + eLpNorm g 2 Measure.count + (∑' v : (Fin 6 → ℤ), ENNReal.ofReal (normalizedTwoPoint L β v) * g v) ≤ ENNReal.ofReal (flowLambda L β ^ (-A)) →
              (∀ θ : UnitAddTorus (Fin 6), R < torusFreqNorm θ * corrLength L β → (∑' x : Fin 6 → ℤ, ((g x).toReal : ℂ) • mFourier x θ) = 0) →
              ENNReal.ofReal (corrLength L β ^ 6) *
                (∑' v : (Fin 6 → ℤ), ENNReal.ofReal (normalizedTwoPoint L β v) * g v) ≤
                ENNReal.ofReal (flowLambda L β ^ (-A)) *
                  scaledNorm L β (ENNReal.ofReal (q₀ / 2)) (fun x => (g x).toReal) →
              ENNReal.ofReal (flowLambda L β ^ P') < scaledNorm L β (ENNReal.ofReal (q₀ / 2)) (fun x => (g x).toReal) →
              let Mg := C * (Real.log (1 / flowLambda L β)) ^ C * Real.sqrt (flowV L β * R ^ 2) *
                chiReal L β ^ 2 / corrLength L β ^ 6 *
                (scaledNorm L β (ENNReal.ofReal (q₀ / 2)) (fun x => (g x).toReal)).toReal
              let Λ := flowLambda L β ^ (-D)
              let Hg := fun p : Set (Fin 6 → ℤ) × (Fin 6 → ℤ) => testedSum g p.1 p.2
              let U := fun p : Set (Fin 6 → ℤ) × (Fin 6 → ℤ) =>
                explorationRate L βy g p.1 p.2
              0 < Mg ∧ 1 ≤ Λ ∧ ((eLpNorm Hg (ENNReal.ofReal (n : ℝ)) (rootedLaw L β) ≤ ENNReal.ofReal Mg) ∧
              (∫⁻ p, finLift (fun C =>
                  ∑' i : {i : (Fin 6 → ℤ) // i ∉ C}, ENNReal.ofReal (attachWeight L C i) *
                    ∫⁻ ω, testedSum g (clusterOff C ω i) p.2 ^ n
                      ∂percolationMeasure L βy) p.1 ∂rootedLaw L β) ≤ ENNReal.ofReal (Λ * chiReal L β * Mg ^ n) ∧
              eLpNorm U (ENNReal.ofReal (2 * m)) (rootedLaw L β) ≤ ENNReal.ofReal (Λ * chiReal L β * Mg) ∧
              ENNReal.ofReal (zetaReal L β) *
                (∑' v : (Fin 6 → ℤ), twoPoint L β v * g v) ≤
                ENNReal.ofReal (Λ * chiReal L β * Mg)))
    (h_exploration_kernel_polynomial_bounds : ∀ (W : ℝ) (_hW : 0 < W) (Cb CopAbs : ℝ) (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (_hδ : δ ≤ 1e-8) (_hc₀ : 0 < c₀)
    (_hc₀1 : c₀ ≤ 1) (rowLoss rowDecay rowWindow rowPower rowWidth : ℝ),
    ∃ τe₀ > (0 : ℝ), ∀ τe : ℝ, 0 < τe → τe ≤ τe₀ →
    ∀ (Klook : ℝ) (profileOrder rowContactOrder rowMomentOrder rowTailOrder : ℕ)
      (Re ae rowRadius rowThreshold rowCut CI Cweak Cop Cprofile Cmark : ℝ) (Cform : ℕ → ℝ)
      (rowCutConst rowPairConst rowTailConst rowPivotalConst rowSourceConst rowTraceConst
        rowSplitConst rowEnvelopeConst : ℝ),
    ∃ C > (0 : ℝ), ∃ A > (0 : ℝ), ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → ∀ T : ℝ,
      EntryStanding L δ M c₀ K K' T
          Cb CopAbs Klook profileOrder Cop Cprofile Cmark Cform CI Cweak τe Re ae
          rowLoss rowDecay rowWindow rowPower rowWidth rowContactOrder rowMomentOrder rowTailOrder
          rowRadius rowThreshold rowCut rowCutConst rowPairConst rowTailConst rowPivotalConst
          rowSourceConst rowTraceConst rowSplitConst rowEnvelopeConst →
    ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
      entryS0 L ≤ flowTime L β → flowTime L β ≤ T →
    let F := fun x : (Fin 6 → ℤ) => (∑' y : Fin 6 → ℤ, interaction L y * normalizedTwoPoint L β (x - y))
    scaledNorm L β (ENNReal.ofReal (3 / 2)) F ^ 3 ≤ ENNReal.ofReal
      (C * (Real.log (1 / flowLambda L β)) ^ 4 * (1 + Real.log (corrLength L β ^ 6 * entryJ L)) ^ 2) ∧
    scaledNorm L β (ENNReal.ofReal (3 / 2)) (normalizedTwoPoint L β) ^ 3 ≤
      ENNReal.ofReal (C * flowLambda L β ^ (-3 : ℝ)) ∧
    Integrable (fun θ => phi L β θ ^ 3) (nuMeasure L β) ∧
    (∫ θ, phi L β θ ^ 3 ∂nuMeasure L β) ≤ C * flowLambda L β ^ (-3 : ℝ) ∧
    ∀ βy : ℝ≥0, βy ≤ β → entryS0 L / 2 ≤ flowTime L βy →
      flowLambda L β ^ W * chiReal L β ≤ chiReal L βy →
      let f₀ := fun x : (Fin 6 → ℤ) => (∑' y : Fin 6 → ℤ, interaction L y * markedKernel L βy (x - y))
      let f₁ := fun x : (Fin 6 → ℤ) => (∑' y : Fin 6 → ℤ, F y * markedKernel L β (x - y))
      ∀ g : (Fin 6 → ℤ) → ℝ, (∀ x, 0 ≤ g x) →
        ((∀ x, g x ≤ f₀ x) ∨ (∀ x, g x ≤ f₁ x) ∨ (∀ x, g x ≤ f₀ x * f₁ x)) →
        eLpNorm g 1 Measure.count + eLpNorm g 2 Measure.count + (∑' v : (Fin 6 → ℤ), ENNReal.ofReal (normalizedTwoPoint L β v * g v)) ≤ ENNReal.ofReal (C * flowLambda L β ^ (-A)))
    (h_stopped_late_fourier_bounds : ∀ (Cb CopAbs : ℝ) (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (_hδ : δ ≤ 1e-8) (_hc₀ : 0 < c₀) (_hc₀1 : c₀ ≤ 1)
    (rowLoss rowDecay rowWindow rowPower rowWidth : ℝ),
    ∃ τe₀ > (0 : ℝ), ∀ τe : ℝ, 0 < τe → τe ≤ τe₀ →
    ∀ (Klook : ℝ) (profileOrder rowContactOrder rowMomentOrder rowTailOrder : ℕ)
      (Re ae rowRadius rowThreshold rowCut CI Cweak Cop Cprofile Cmark : ℝ) (Cform : ℕ → ℝ)
      (rowCutConst rowPairConst rowTailConst rowPivotalConst rowSourceConst rowTraceConst
        rowSplitConst rowEnvelopeConst : ℝ),
    ∃ C > (0 : ℝ), ∀ p > (3 : ℝ), ∃ Cₚ > (0 : ℝ), ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → ∀ T : ℝ,
      EntryStanding L δ M c₀ K K' T
          Cb CopAbs Klook profileOrder Cop Cprofile Cmark Cform CI Cweak τe Re ae
          rowLoss rowDecay rowWindow rowPower rowWidth rowContactOrder rowMomentOrder rowTailOrder
          rowRadius rowThreshold rowCut rowCutConst rowPairConst rowTailConst rowPivotalConst
          rowSourceConst rowTraceConst rowSplitConst rowEnvelopeConst →
    ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
      entryS0 L ≤ flowTime L β → flowTime L β ≤ T →
      (latticeWeakNorm L β (3 / 2)
          (fun x => ∑' y, interaction L y * normalizedTwoPoint L β (x - y))) ^ 3 ≤ ENNReal.ofReal (C * (1 + (Real.log (1 / flowLambda L β)) ^ 4)) ∧
      Integrable (fun θ => phi L β θ ^ p) (nuMeasure L β) ∧
      (∫ θ, phi L β θ ^ p ∂nuMeasure L β) ≤ Cₚ * (1 + (Real.log (1 / flowLambda L β)) ^ 4))
    (W : ℝ) (hW : 0 < W) (m : ℝ) (hm : 1 ≤ m) (q₀ : ℝ) (hq₀ : 3 < q₀) (hq₄ : q₀ ≤ 4) (η P A : ℝ)
    (hη : 0 < η) (hP : 0 < P) (hA : 0 < A) (Cb CopAbs : ℝ) (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (hδ : δ ≤ 1e-8)
    (hc₀ : 0 < c₀) (hc₀1 : c₀ ≤ 1) (rowLoss rowDecay rowWindow rowPower rowWidth : ℝ) :
    ∃ τe₀ > (0 : ℝ), ∀ τe : ℝ, 0 < τe → τe ≤ τe₀ →
    ∀ (Klook : ℝ) (profileOrder rowContactOrder rowMomentOrder rowTailOrder : ℕ)
      (Re ae rowRadius rowThreshold rowCut CI Cweak Cop Cprofile Cmark : ℝ) (Cform : ℕ → ℝ)
      (rowCutConst rowPairConst rowTailConst rowPivotalConst rowSourceConst rowTraceConst
        rowSplitConst rowEnvelopeConst : ℝ),
    ∃ C > (0 : ℝ), ∃ L₀ : ℕ,
      (∀ L : ℕ, L₀ ≤ L → ∀ T : ℝ, EntryStanding L δ M c₀ K K' T
          Cb CopAbs Klook profileOrder Cop Cprofile Cmark Cform CI Cweak τe Re ae
          rowLoss rowDecay rowWindow rowPower rowWidth rowContactOrder rowMomentOrder rowTailOrder
          rowRadius rowThreshold rowCut rowCutConst rowPairConst rowTailConst rowPivotalConst
          rowSourceConst rowTraceConst rowSplitConst rowEnvelopeConst →
        ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
        entryS0 L ≤ flowTime L β → flowTime L β ≤ T →
        ∀ βy : ℝ≥0, βy ≤ β → entryS0 L / 2 ≤ flowTime L βy →
          flowLambda L β ^ W * chiReal L β ≤ chiReal L βy →
          chiReal L βy ≤ chiReal L β / 2 →
        ∀ g : (Fin 6 → ℤ) → ℝ≥0∞,
          eLpNorm g 1 Measure.count + eLpNorm g 2 Measure.count + (∑' v : (Fin 6 → ℤ), ENNReal.ofReal (normalizedTwoPoint L β v) * g v) ≤ ENNReal.ofReal (flowLambda L β ^ (-A)) →
          let rate := fun p : Set (Fin 6 → ℤ) × (Fin 6 → ℤ) =>
            explorationRateNorm L βy β g p.1 p.2
          eLpNorm rate (ENNReal.ofReal m) (rootedLaw L β) ≤
            ENNReal.ofReal (C * flowLambda L β ^ (-η) * flowG L β * (chiReal L βy / chiReal L β)) *
              scaledNorm L β (ENNReal.ofReal (q₀ / 2)) (fun x => (g x).toReal) +
            ENNReal.ofReal (C * flowLambda L β ^ P)) ∧
      (∀ ε Cₑ : ℝ, 0 < ε → 0 < Cₑ → 6 < q₀ * (2 - ε) →
        ∃ n : ℕ, m ≤ (n : ℝ) ∧
        ∃ Cr > (0 : ℝ), ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → ∀ T : ℝ,
        EntryStanding L δ M c₀ K K' T
            Cb CopAbs Klook profileOrder Cop Cprofile Cmark Cform CI Cweak τe Re ae
            rowLoss rowDecay rowWindow rowPower rowWidth rowContactOrder rowMomentOrder rowTailOrder
            rowRadius rowThreshold rowCut rowCutConst rowPairConst rowTailConst rowPivotalConst
            rowSourceConst rowTraceConst rowSplitConst rowEnvelopeConst →
        ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
        entryS0 L ≤ flowTime L β → flowTime L β ≤ T →
        ∀ βy : ℝ≥0, βy ≤ β → entryS0 L / 2 ≤ flowTime L βy →
          flowLambda L β ^ W * chiReal L β ≤ chiReal L βy →
          chiReal L βy ≤ chiReal L β / 2 →
        ∀ R : ℝ, 1 ≤ R →
        (∀ b : ℝ≥0, βy ≤ b → b ≤ β → flowV L b * R ^ 2 ≤ 1 ∧
          (∀ θ : UnitAddTorus (Fin 6), torusFreqNorm θ * corrLength L b ≤ (n : ℝ) * R →
            phi L b θ ≤ Cₑ * (1 + torusFreqNorm θ * corrLength L b) ^ (-2 + ε) ∧
            (markedKernelHat L b θ).re ≤ Cₑ * (1 + torusFreqNorm θ * corrLength L b) ^ (-4 + 2 * ε))) →
        ∀ g : (Fin 6 → ℤ) → ℝ≥0∞,
          eLpNorm g 1 Measure.count + eLpNorm g 2 Measure.count + (∑' v : (Fin 6 → ℤ), ENNReal.ofReal (normalizedTwoPoint L β v) * g v) ≤ ENNReal.ofReal (flowLambda L β ^ (-A)) →
          (∀ θ : UnitAddTorus (Fin 6), R < torusFreqNorm θ * corrLength L β → (∑' x : Fin 6 → ℤ, ((g x).toReal : ℂ) • mFourier x θ) = 0) →
          let rate := fun p : Set (Fin 6 → ℤ) × (Fin 6 → ℤ) =>
            explorationRateNorm L βy β g p.1 p.2
          eLpNorm rate (ENNReal.ofReal m) (rootedLaw L β) ≤
            ENNReal.ofReal (Cr * flowLambda L β ^ (-η) * flowG L β * (chiReal L βy / chiReal L β) *
              Real.sqrt (flowV L β * R ^ 2)) * scaledNorm L β (ENNReal.ofReal (q₀ / 2)) (fun x => (g x).toReal) +
            ENNReal.ofReal (Cr * flowLambda L β ^ P)) := by
  have hcrude := aux37_exploration_rate_crude_bound_of_inputs.{0} rooted_test_tree_norm
    (@fourier_tree_estimate) h_stopped_late_fourier_bounds (@one_sub_phi_le) stopped_scale_window
    h_exploration_kernel_polynomial_bounds
  have hhigh := aux37_exploration_rate_high_part_of_inputs hcrude Auxiliary2981.aux27_lattice_nikolskii
  have hq2 : 2 < q₀ := by linarith
  obtain ⟨D₀, hD₀, τ₁, hτ₁, hcr⟩ := hcrude W hW m hm q₀ hq2 hq₄ A hA
    Cb CopAbs δ M c₀ K K' hδ hc₀ hc₀1 rowLoss rowDecay rowWindow rowPower rowWidth
  obtain ⟨D₁, hD₁, τ₂, hτ₂, hhi⟩ := hhigh W hW m hm q₀ hq₀ hq₄ A hA
    Cb CopAbs δ M c₀ K K' hδ hc₀ hc₀1 rowLoss rowDecay rowWindow rowPower rowWidth
  obtain ⟨B, hB0, hB1, hB2⟩ : ∃ B : ℝ, 0 < B ∧ 0.287 + W ≤ B * (q₀ / 2) / 3 - D₁ ∧
      0.287 + W ≤ B - D₀ := by
    refine ⟨2 * (max D₀ D₁ + 0.287 + W + 1), by
      have := le_max_left D₀ D₁
      have := hD₀
      linarith, ?_, ?_⟩
    · have h1 := le_max_right D₀ D₁
      have h2 := le_max_left D₀ D₁
      nlinarith
    · have h2 := le_max_left D₀ D₁
      have h3 := le_max_right D₀ D₁
      linarith
  have hP' : 0 < P + D₀ := by linarith
  have hA'' : 0 < max A (2 * B) := lt_max_of_lt_left hA
  obtain ⟨τ₃, hτ₃, h52⟩ := h_earlier_exploration_test_hypotheses W hW q₀ hq₀ hq₄ m hm (P + D₀)
    (max A (2 * B)) hP' hA'' Cb CopAbs δ M c₀ K K' hδ hc₀ hc₀1 rowLoss rowDecay rowWindow
    rowPower rowWidth
  have hAref0 : 0 < max A (1 + 0.287 * (6 / (q₀ / 2))) := lt_max_of_lt_left hA
  obtain ⟨τ₄, hτ₄, h59⟩ := h_earlier_exploration_test_hypotheses_refined W hW q₀ hq₀ hq₄ m hm
    (P + D₀) (max A (1 + 0.287 * (6 / (q₀ / 2)))) hP' hAref0 Cb CopAbs δ M c₀ K K' hδ hc₀ hc₀1
    rowLoss rowDecay rowWindow rowPower rowWidth
  obtain ⟨CN, hCN, hnik⟩ := Auxiliary2981.aux27_lattice_nikolskii (q₀ / 2) (by linarith)
  have hρ : 0 < η / 4 := by linarith
  obtain ⟨Cg, hCg, hGTn⟩ := h_earlier_exploration_general_test_bound W hW m hm (η / 4)
    hρ δ M c₀ K K' hδ hc₀ hc₀1
  obtain ⟨c, hc, Lf, hwin⟩ := Auxiliary1930.facts_window W δ M c₀ K K' hW hc₀ hc₀1
  have hκpos : 0 < (CN * (2 / c) ^ (6 / (q₀ / 2)) + 1)⁻¹ := by positivity
  obtain ⟨L₁, hL₁⟩ := Auxiliary269.exists_entryJ_small hc₀ hκpos
  have hκ1 : (CN * (2 / c) ^ (6 / (q₀ / 2)) + 1)⁻¹ ≤ 1 :=
    inv_le_one_of_one_le₀ (by
      have : 0 ≤ CN * (2 / c) ^ (6 / (q₀ / 2)) := by positivity
      linarith)
  have hκ : CN * (2 / c) ^ (6 / (q₀ / 2)) ≤ ((CN * (2 / c) ^ (6 / (q₀ / 2)) + 1)⁻¹)⁻¹ := by
    rw [inv_inv]; linarith
  refine ⟨min (min τ₁ τ₂) (min τ₃ τ₄), lt_min (lt_min hτ₁ hτ₂) (lt_min hτ₃ hτ₄), ?_⟩
  intro τe hτe hτe' Klook profileOrder rowContactOrder rowMomentOrder rowTailOrder Re ae rowRadius
    rowThreshold rowCut CI Cweak Cop Cprofile Cmark Cform rowCutConst rowPairConst rowTailConst
    rowPivotalConst rowSourceConst rowTraceConst rowSplitConst rowEnvelopeConst
  have t1 : τe ≤ τ₁ := hτe'.trans ((min_le_left _ _).trans (min_le_left _ _))
  have t2 : τe ≤ τ₂ := hτe'.trans ((min_le_left _ _).trans (min_le_right _ _))
  have t3 : τe ≤ τ₃ := hτe'.trans ((min_le_right _ _).trans (min_le_left _ _))
  have t4 : τe ≤ τ₄ := hτe'.trans ((min_le_right _ _).trans (min_le_right _ _))
  obtain ⟨Cc, hCc, Lc, hcr'⟩ := hcr τe hτe t1 Klook profileOrder rowContactOrder rowMomentOrder
    rowTailOrder Re ae rowRadius rowThreshold rowCut CI Cweak Cop Cprofile Cmark Cform rowCutConst
    rowPairConst rowTailConst rowPivotalConst rowSourceConst rowTraceConst rowSplitConst
    rowEnvelopeConst
  obtain ⟨Ch, hCh, Lh, hhi'⟩ := hhi τe hτe t2 Klook profileOrder rowContactOrder rowMomentOrder
    rowTailOrder Re ae rowRadius rowThreshold rowCut CI Cweak Cop Cprofile Cmark Cform rowCutConst
    rowPairConst rowTailConst rowPivotalConst rowSourceConst rowTraceConst rowSplitConst
    rowEnvelopeConst B hB0
  obtain ⟨D, hD, h52D⟩ := h52 τe hτe t3 Klook profileOrder rowContactOrder rowMomentOrder
    rowTailOrder Re ae rowRadius rowThreshold rowCut CI Cweak Cop Cprofile Cmark Cform rowCutConst
    rowPairConst rowTailConst rowPivotalConst rowSourceConst rowTraceConst rowSplitConst
    rowEnvelopeConst
  obtain ⟨n, hn, hen⟩ := Auxiliary1930.exists_n m (η / 4) (2 * D + 0.287 + W + η / 4) (by linarith) hρ
  obtain ⟨C₅, hC₅, L₅, h52n⟩ := h52D n hn
  obtain ⟨Cρ, hCρ, Lg, hGT⟩ := hGTn n hn
  have hcr'' : ∀ L : ℕ, Lc ≤ L → ∀ T : ℝ, EntryStanding L δ M c₀ K K' T
          Cb CopAbs Klook profileOrder Cop Cprofile Cmark Cform CI Cweak τe Re ae
          rowLoss rowDecay rowWindow rowPower rowWidth rowContactOrder rowMomentOrder rowTailOrder
          rowRadius rowThreshold rowCut rowCutConst rowPairConst rowTailConst rowPivotalConst
          rowSourceConst rowTraceConst rowSplitConst rowEnvelopeConst →
        ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
        entryS0 L ≤ flowTime L β → flowTime L β ≤ T →
        ∀ βy : ℝ≥0, βy ≤ β → entryS0 L / 2 ≤ flowTime L βy →
          flowLambda L β ^ W * chiReal L β ≤ chiReal L βy →
          chiReal L βy ≤ chiReal L β / 2 →
        ∀ g : (Fin 6 → ℤ) → ℝ≥0∞,
          eLpNorm g 1 Measure.count + eLpNorm g 2 Measure.count +
              (∑' v : (Fin 6 → ℤ), ENNReal.ofReal (normalizedTwoPoint L β v) * g v) ≤
            ENNReal.ofReal (flowLambda L β ^ (-A)) →
          eLpNorm (fun p : Set (Fin 6 → ℤ) × (Fin 6 → ℤ) =>
              explorationRateNorm L βy β g p.1 p.2) (ENNReal.ofReal m) (rootedLaw L β) ≤
            ENNReal.ofReal (Cc * flowLambda L β ^ (-D₀)) *
              scaledNorm L β (ENNReal.ofReal (q₀ / 2)) (fun x => (g x).toReal) :=
    fun L hL T hs β hβ ht hT βy hy hy2 hχ1 hχ2 g hg =>
      hcr' L hL T hs β hβ ht hT βy hy hy2 hχ1 hχ2 β hβ ht hT βy hy hy2 hχ1 hχ2 g hg
  have hhi'' : ∀ L : ℕ, Lh ≤ L → ∀ T : ℝ, EntryStanding L δ M c₀ K K' T
          Cb CopAbs Klook profileOrder Cop Cprofile Cmark Cform CI Cweak τe Re ae
          rowLoss rowDecay rowWindow rowPower rowWidth rowContactOrder rowMomentOrder rowTailOrder
          rowRadius rowThreshold rowCut rowCutConst rowPairConst rowTailConst rowPivotalConst
          rowSourceConst rowTraceConst rowSplitConst rowEnvelopeConst →
        ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
        entryS0 L ≤ flowTime L β → flowTime L β ≤ T →
        ∀ βy : ℝ≥0, βy ≤ β → entryS0 L / 2 ≤ flowTime L βy →
          flowLambda L β ^ W * chiReal L β ≤ chiReal L βy →
          chiReal L βy ≤ chiReal L β / 2 →
        ∀ g : (Fin 6 → ℤ) → ℝ≥0∞,
          eLpNorm g 1 Measure.count + eLpNorm g 2 Measure.count +
              (∑' v : (Fin 6 → ℤ), ENNReal.ofReal (normalizedTwoPoint L β v) * g v) ≤
            ENNReal.ofReal (flowLambda L β ^ (-A)) →
          eLpNorm (fun p : Set (Fin 6 → ℤ) × (Fin 6 → ℤ) => explorationRateNorm L βy β
              (fun x => if ENNReal.ofReal (flowLambda L β ^ (-B) *
                  (scaledNorm L β (ENNReal.ofReal (q₀ / 2)) (fun x => (g x).toReal)).toReal *
                  corrLength L β ^ (-(6 : ℝ))) < g x then g x else 0) p.1 p.2)
              (ENNReal.ofReal m) (rootedLaw L β) ≤
            ENNReal.ofReal (Ch * flowLambda L β ^ (B * (q₀ / 2) / 3 - D₁)) *
              scaledNorm L β (ENNReal.ofReal (q₀ / 2)) (fun x => (g x).toReal) :=
    fun L hL T hs β hβ ht hT βy hy hy2 hχ1 hχ2 g hg =>
      hhi' L hL T hs β hβ ht hT βy hy hy2 hχ1 hχ2 β hβ ht hT βy hy hy2 hχ1 hχ2 g hg
  have hStd : ∀ (L : ℕ) (T : ℝ), EntryStanding L δ M c₀ K K' T
          Cb CopAbs Klook profileOrder Cop Cprofile Cmark Cform CI Cweak τe Re ae
          rowLoss rowDecay rowWindow rowPower rowWidth rowContactOrder rowMomentOrder rowTailOrder
          rowRadius rowThreshold rowCut rowCutConst rowPairConst rowTailConst rowPivotalConst
          rowSourceConst rowTraceConst rowSplitConst rowEnvelopeConst →
        EntryHistory L δ M c₀ K K' T := fun _ _ h => h.1
  obtain ⟨C₁, hC₁, L₁', h1res⟩ := Auxiliary2454.conj1_n W m q₀ η P A δ M c₀ K K'
    (fun L T => EntryStanding L δ M c₀ K K' T
          Cb CopAbs Klook profileOrder Cop Cprofile Cmark Cform CI Cweak τe Re ae
          rowLoss rowDecay rowWindow rowPower rowWidth rowContactOrder rowMomentOrder rowTailOrder
          rowRadius rowThreshold rowCut rowCutConst rowPairConst rowTailConst rowPivotalConst
          rowSourceConst rowTraceConst rowSplitConst rowEnvelopeConst)
    hm hη hStd Auxiliary2981.aux27_explorationRateNorm_add c hc Lf
    (fun L hL T hs β hβ ht hT => by
      obtain ⟨h0, h1, -, h3, h4, -⟩ := hwin L hL T (hStd L T hs) β hβ ht hT
      exact ⟨h0, h1, h3, h4⟩)
    D₀ D₁ B (P + D₀) (max A (2 * B)) hB1 hB2 (le_max_left _ _) (le_max_right _ _) rfl
    Cc hCc Lc hcr'' Ch hCh Lh hhi'' (η / 4) hρ (by linarith) n hn Cg Cρ hCg hCρ Lg hGT D hen C₅ hC₅
    L₅ h52n
  refine ⟨C₁, hC₁, L₁', h1res, ?_⟩
  intro ε Cₑ hε hCₑ hdecay
  obtain ⟨D', hD', h59D⟩ := h59 τe hτe t4 Klook profileOrder rowContactOrder rowMomentOrder
    rowTailOrder Re ae rowRadius rowThreshold rowCut CI Cweak Cop Cprofile Cmark Cform rowCutConst
    rowPairConst rowTailConst rowPivotalConst rowSourceConst rowTraceConst rowSplitConst
    rowEnvelopeConst ε Cₑ hε hCₑ hdecay
  obtain ⟨n', hn', hen'⟩ := Auxiliary1930.exists_n m (η / 4) (2 * D' + 0.287 + W + η / 4) (by linarith) hρ
  obtain ⟨C₆, hC₆, L₆, h59n⟩ := h59D n' hn'
  obtain ⟨Cρ', hCρ', Lg', hGT'⟩ := hGTn n' hn'
  obtain ⟨Cr, hCr, Lr, h2res⟩ := Auxiliary2454.conj2_n W m q₀ η P A δ M c₀ K K'
    (fun L T => EntryStanding L δ M c₀ K K' T
          Cb CopAbs Klook profileOrder Cop Cprofile Cmark Cform CI Cweak τe Re ae
          rowLoss rowDecay rowWindow rowPower rowWidth rowContactOrder rowMomentOrder rowTailOrder
          rowRadius rowThreshold rowCut rowCutConst rowPairConst rowTailConst rowPivotalConst
          rowSourceConst rowTraceConst rowSplitConst rowEnvelopeConst) ε Cₑ hq₀ hStd c hc CN hCN
    (CN * (2 / c) ^ (6 / (q₀ / 2)) + 1)⁻¹ hκ1 hκ (max (max Lf L₁) 1)
    (fun L hL T hs β hβ ht hT => by
      have hL1 : 1 ≤ L := (le_max_right _ _).trans hL
      obtain ⟨h0, -, h2, h3, h4, h5⟩ := hwin L ((le_max_left _ _).trans ((le_max_left _ _).trans hL))
        T (hStd L T hs) β hβ ht hT
      exact ⟨h0, h2.trans (hL₁ L ((le_max_right _ _).trans ((le_max_left _ _).trans hL)) hL1),
        h3, h4, h5⟩)
    hnik D₀ (P + D₀) (max A (1 + 0.287 * (6 / (q₀ / 2)))) (le_max_left _ _) (le_max_right _ _) rfl
    Cc hCc Lc hcr'' (η / 4) hρ (by linarith) n' hn' Cg Cρ' hCg hCρ' Lg' hGT' D' hen' C₆ hC₆ L₆ h59n
  exact ⟨n', hn', Cr, hCr, Lr, h2res⟩

end Z6
