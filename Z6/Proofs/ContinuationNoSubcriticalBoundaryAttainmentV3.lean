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
public import Z6.Defs.Sec2
import Z6.Proofs.ContinuationNoSubcriticalBoundaryAttainmentAux
import Z6.Evolution.BoxTruncation
import Z6.Foundations.UniformIntegrability
import Z6.Proofs.StoppedOneLoopCoefficientsAndForcings

public section

open Filter MeasureTheory UnitAddTorus
open scoped DiscreteConvolution NNReal ENNReal Topology RealInnerProductSpace

namespace Z6

set_option linter.unusedVariables false in
/-- Conditional on the six statements taken as hypotheses. -/
theorem continuation_no_subcritical_boundary_attainment_of_inputs_v3
    (h_continuation_closed_interval_at_possible_first_exit : ∀ (δ Bbar : ℝ) (hδ : 0 < δ) (hδ₁ : δ ≤ 1e-8) (hBbar : 1 < Bbar),
    let M := 4 * Bbar
    ∃ c₀ Ce Cboundary Cb CopAbs : ℝ, 0 < c₀ ∧ c₀ ≤ 1 ∧ 0 < Ce ∧ 0 < Cboundary ∧
    ∃ K K' : ℕ → ℝ,
    ∀ (ε ς τ W P wide : ℝ),
      0 < ε → 0 < ς → 0 < τ → 0 < W → 0 < P → 0 < wide →
    ∀ rankFloor : ℕ,
    ∃ rankMax : ℕ, rankFloor ≤ rankMax ∧ 2700 ≤ rankMax ∧ Even rankMax ∧
    ∃ γ ce : ℝ, 0 < γ ∧ 0 < ce ∧
    ∀ (momentOrder pivotalOrder h r N profileOrder : ℕ), 1 ≤ profileOrder →
    ∀ Klook : ℝ, 0 ≤ Klook →
    ∃ radius₁Min a₁Min radius₂Min a₂Min : ℝ,
      0 < radius₁Min ∧ 0 < a₁Min ∧ 0 < radius₂Min ∧ 0 < a₂Min ∧
    ∀ (radius₁ a₁ radius₂ a₂ : ℝ),
      radius₁Min ≤ radius₁ → a₁Min ≤ a₁ → radius₂Min ≤ radius₂ → a₂Min ≤ a₂ →
    ∃ Cσ Cop Cprofile Cmark : ℝ, ∃ Cform : ℕ → ℝ,
    ∃ CI Cweak cut Ccut Cpair Ctail Cpiv Csrc Crow Csplit Cenv Chs : ℝ,
    ∃ Cfixed > (0 : ℝ),
    ∃ Cvol Csp CpivMoment : ℝ, 0 < Cvol ∧ 0 < Csp ∧ 0 < CpivMoment ∧
    ∃ L₀ : ℕ, 1 ≤ L₀ ∧ ∀ L ≥ L₀, ∀ βT : ℝ≥0,
      (βT : ℝ≥0∞) < criticalIntensity L → entryS0 L ≤ flowTime L βT →
        let strict (β : ℝ≥0) : Prop :=
          let lam := flowLambda L β
          |gRate L β / lam + 3| < δ ∧ |vRate L β / lam + 6| < δ ∧
          |timeDeriv L (flowLambda L) β / lam ^ 2 + 21 / 2| < δ ∧
          eta1 L β + eta2 L β + (⨆ θ, markVariance L β θ) < ENNReal.ofReal lam ∧
          flowB L β < M
        (∀ β : ℝ≥0, β < βT → entryS0 L ≤ flowTime L β → strict β) →
        let T := flowTime L βT
        ClockStoppedBounds L δ M (entryS0 L) T ∧
        EntryHistoryFull δ M c₀ Ce Cboundary Cb CopAbs (1 / 2) ε ς τ W P wide
        rankMax h γ ce r N 1 K K' Klook profileOrder Cσ Cop Cprofile Cmark Cform
        CI Cweak radius₁ a₁ radius₂ a₂ cut Ccut Cpair Ctail Cpiv Csrc Crow Csplit Cenv Chs Cfixed L T ∧
        ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
          flowTime L β ∈ Set.Icc (entryS0 L / 2) T →
          (∀ k : ℕ, 1 ≤ k → k ≤ momentOrder →
            volumeMoment L β k < ⊤ ∧
            (volumeMoment L β k).toReal / (chiReal L β * zetaReal L β ^ (k - 1)) ≤ Cvol) ∧
          (∀ k : ℕ, 1 ≤ k → k ≤ momentOrder →
            Summable (fun z => ‖latticeEuclid z‖ ^ (2 * k) * normalizedTwoPoint L β z) ∧
            Summable (fun z => ‖latticeEuclid z‖ ^ (2 * k) * sigmaLaw L β z) ∧
            twoPointMoment L β (2 * k) + sigmaMoment L β (2 * k) ≤ Csp * corrLength L β ^ (2 * k)) ∧
          (∀ j : ℕ, 1 ≤ j → j ≤ pivotalOrder → ∀ U : Finset (Fin 6 → ℤ), ∀ u : Fin 6 → ℤ,
            let A := (β : ℝ) * switchingFactor L β
            let z := volumeBiased L β (fun D =>
              ((D.encard : ℝ≥0∞) / ENNReal.ofReal (zetaReal L β)) ^ (j + 1))
            (∫⁻ ω, ∑' v : clusterOff U ω u,
                ENNReal.ofReal ((A * pivotalDist (closeAt U ω) u v) ^ j)
                ∂percolationMeasure L β) ≤
              ENNReal.ofReal (CpivMoment * zetaReal L β ^ ((j : ℝ) / 2)) *
                susceptibility L β * (1 + z) ^ (1 / 2 : ℝ)))
    (h_continuation_strict_variance_and_volume_concentration : ∀ (Cb CopAbs : ℝ) (δ c₀ Cvar : ℝ) (K K' : ℕ → ℝ) (hδ : δ ≤ 1e-8) (hc₀ : 0 < c₀) (hc₀₁ : c₀ ≤ 1)
    (rowLoss rowDecay rowWindow rowPower rowWidth : ℝ),
    ∃ c > (0 : ℝ), ∀ M_B : ℝ,
    ∃ τe₀ > (0 : ℝ), ∀ τe : ℝ, 0 < τe → τe ≤ τe₀ →
    ∀ (Klook : ℝ) (profileOrder rowContactOrder rowMomentOrder rowTailOrder : ℕ)
      (Re ae rowRadius rowThreshold rowCut CI Cweak Cop Cprofile Cmark : ℝ) (Cform : ℕ → ℝ)
      (rowCutConst rowPairConst rowTailConst rowPivotalConst rowSourceConst rowTraceConst
        rowSplitConst rowEnvelopeConst : ℝ),
    ∃ C > (0 : ℝ),
    ∃ L₀ : ℕ, 1 ≤ L₀ ∧ ∀ L ≥ L₀, ∀ T : ℝ,
      EntryStanding L δ (max 2 M_B) c₀ K K' T
          Cb CopAbs Klook profileOrder Cop Cprofile Cmark Cform CI Cweak τe Re ae
          rowLoss rowDecay rowWindow rowPower rowWidth rowContactOrder rowMomentOrder rowTailOrder
          rowRadius rowThreshold rowCut rowCutConst rowPairConst rowTailConst rowPivotalConst
          rowSourceConst rowTraceConst rowSplitConst rowEnvelopeConst →
      EntryStrictVariance Cvar L →
      ClockStoppedBounds L δ M_B (entryS0 L) T →
      ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
        entryS0 L ≤ flowTime L β → flowTime L β ≤ T →
        let lam := flowLambda L β
        let D₁ := attachRate L β 1
        let D₂ := attachRate L β 2
        let mean₁ := secondBiasedMean L β D₁
        let n₁ := fun A => D₁ A - volumeBiasedReal L β (finLift D₁)
        let n₂ := fun A => D₂ A - volumeBiasedReal L β (finLift D₂)
        let root (ω : Bond → Bool) := cluster ω (0 : Fin 6 → ℤ)
        let b (f : Finset (Fin 6 → ℤ) → ℝ) := fun ω =>
          ((root ω).encard : ℝ≥0∞).toReal ^ 2 * finLift f (root ω)
        let p (f : Finset (Fin 6 → ℤ) → ℝ) := fun ω =>
          ((root ω).encard : ℝ≥0∞).toReal * finLift f (root ω)
        eta1 L β + eta2 L β + (⨆ θ, markVariance L β θ) ≤ ENNReal.ofReal (C * lam ^ (1 + c)) ∧
        ENNReal.ofReal (C * lam ^ (1 + c)) < ENNReal.ofReal lam ∧
        Integrable (b D₁) (percolationMeasure L β) ∧
        Integrable (b (fun A => (D₁ A - mean₁) ^ 2)) (percolationMeasure L β) ∧
        Integrable (p D₁) (percolationMeasure L β) ∧ Integrable (p D₂) (percolationMeasure L β) ∧
        Integrable (p (fun A => n₁ A * n₂ A)) (percolationMeasure L β) ∧
        secondBiasedVar L β D₁ + |vbCov L β D₁ D₂| ≤ C * lam ^ (1 + c))
    (h_continuation_strict_scalar_and_coupling_bounds : ∀ (Cb CopAbs : ℝ) (δ c₀ Cvar : ℝ) (K K' : ℕ → ℝ) (hδ : δ ≤ 1e-8) (hc₀ : 0 < c₀) (hc₀₁ : c₀ ≤ 1)
    (Cboundary : ℝ) (hCboundary : 0 < Cboundary) (M_B δe : ℝ) (hδe : 0 < δe)
    (hmargin : 2 * (δe / 4) < δ / 20) (rowLoss rowDecay rowWindow rowPower rowWidth : ℝ),
    ∃ ε ∈ Set.Ioo (0 : ℝ) δ, ∃ N : ℕ, 2701 ≤ N ∧ Odd N ∧
    ∃ τe₀ > (0 : ℝ), ∀ τe : ℝ, 0 < τe → τe ≤ τe₀ →
    ∀ (Klook : ℝ) (profileOrder rowContactOrder rowMomentOrder rowTailOrder : ℕ)
      (Re ae rowRadius rowThreshold rowCut CI Cweak Cop Cprofile Cmark : ℝ) (Cform : ℕ → ℝ)
      (rowCutConst rowPairConst rowTailConst rowPivotalConst rowSourceConst rowTraceConst
        rowSplitConst rowEnvelopeConst : ℝ),
    1 ≤ profileOrder →
    ∀ γ ce Ce : ℝ, 0 < γ → 0 < ce → 0 < Ce →
    ∃ L₀ : ℕ, 1 ≤ L₀ ∧ ∀ L ≥ L₀, ∀ T : ℝ,
      EntryStanding L δ (max 2 M_B) c₀ K K' T
          Cb CopAbs Klook profileOrder Cop Cprofile Cmark Cform CI Cweak τe Re ae
          rowLoss rowDecay rowWindow rowPower rowWidth rowContactOrder rowMomentOrder rowTailOrder
          rowRadius rowThreshold rowCut rowCutConst rowPairConst rowTailConst rowPivotalConst
          rowSourceConst rowTraceConst rowSplitConst rowEnvelopeConst →
      EntryStrictVariance Cvar L →
      EntryFixedRank Cboundary (N + 3) (1 / 2) γ ce 1 Ce L →
      (∀ β₀ : ℝ≥0, (β₀ : ℝ≥0∞) < criticalIntensity L → flowTime L β₀ = entryS0 L →
        |vRate L β₀ + 6 * flowLambda L β₀| + |uRate L β₀ + flowLambda L β₀ / 2| ≤
          (δe / 4) * flowLambda L β₀) →
      ClockStoppedBounds L δ M_B (entryS0 L) T →
      ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
        entryS0 L ≤ flowTime L β → flowTime L β ≤ T →
        let lam := flowLambda L β
        0 < lam ∧ DifferentiableWithinAt ℝ (flowLambda L) (Set.Ici 0) β ∧
        0 < derivWithin (flowTime L) (Set.Ici 0) β ∧
        |gRate L β / lam + 3| < δ ∧ |vRate L β / lam + 6| ≤ δ / 20 ∧
        |uRate L β / lam + 1 / 2| ≤ δ / 20 ∧
        |timeDeriv L (flowLambda L) β / lam ^ 2 + 21 / 2| ≤ δ / 4)
    (h_continuation_stopped_B_bound_improves : ∀ (δ c₀ Ce Cboundary Cb CopAbs ε ς W P wide : ℝ)
    (rankMax : ℕ) (K K' : ℕ → ℝ)
    (q : ℕ) (hq : IsClockCutOrder q) (hrank : clockMaxRank q ≤ rankMax)
    (hδ : δ ≤ 1e-8) (hc₀ : 0 < c₀) (hc₀₁ : c₀ ≤ 1)
    (Bbar : ℝ) (hBbar : 1 < Bbar),
    ∃ τe₀ > (0 : ℝ), ∀ τ : ℝ, 0 < τ → τ ≤ τe₀ →
    ∀ (γ ce Cfixed : ℝ), 0 < γ → 0 < ce → 0 < Cfixed →
    ∀ (h r N : ℕ)
    (Klook : ℝ) (profileOrder : ℕ) (Cσ Cop Cprofile Cmark : ℝ) (Cform : ℕ → ℝ)
    (CI Cweak radius₁ a₁ radius₂ a₂ cut Ccut Cpair Ctail Cpiv Csrc Crow Csplit Cenv Chs : ℝ),
    1 ≤ profileOrder →
    let M := 4 * Bbar
    ∀ a : ℝ, 2 / 3 < a → a < 1 → ∃ m₀ : ℕ, 1 ≤ m₀ ∧
    ∀ mBase ≥ m₀, ∃ L₀ : ℕ, 1 ≤ L₀ ∧ ∀ L ≥ L₀, ∀ T : ℝ,
      EntryHistoryFull δ M c₀ Ce Cboundary Cb CopAbs (1 / 2) ε ς τ W P wide
        rankMax h γ ce r N 1 K K' Klook profileOrder Cσ Cop Cprofile Cmark Cform
        CI Cweak radius₁ a₁ radius₂ a₂ cut Ccut Cpair Ctail Cpiv Csrc Crow Csplit Cenv Chs Cfixed L T →
      ClockStoppedBounds L δ M (entryS0 L) T →
      (∀ β₀ : ℝ≥0, (β₀ : ℝ≥0∞) < criticalIntensity L → flowTime L β₀ = entryS0 L →
        flowB L β₀ ≤ Bbar) →
      ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
        flowTime L β ∈ Set.Icc (entryS0 L) T → flowB L β ≤ M / 2)
    (h_continuation_entry_history_and_strict_start : ∀ (δ Bbar : ℝ) (hδ : 0 < δ) (hδ₁ : δ ≤ 1e-8) (hBbar : 1 < Bbar)
    (δe : ℝ) (hδe : 0 < δe) (hmargin : 2 * (δe / 4) < δ / 20),
    let M := 4 * Bbar
    Tendsto (fun L : ℕ => entryS0 L / Real.log (rangeCount L : ℝ)) atTop atTop ∧
    (∀ A > (0 : ℝ), ∃ L₀ : ℕ, ∀ L ≥ L₀,
      Real.exp (-(entryS0 L) / 4) ≤ entryJ L ^ A) ∧
    (∃ c₀ Ce Cboundary Cb CopAbs : ℝ, 0 < c₀ ∧ c₀ ≤ 1 ∧ 0 < Ce ∧ 0 < Cboundary ∧
    ∃ K K' : ℕ → ℝ,
    ∀ (ε ς τ W P wide : ℝ),
      0 < ε → 0 < ς → 0 < τ → 0 < W → 0 < P → 0 < wide →
    ∀ rankFloor : ℕ,
    ∃ rankMax : ℕ, rankFloor ≤ rankMax ∧ 2700 ≤ rankMax ∧ Even rankMax ∧
    ∃ γ ce : ℝ, 0 < γ ∧ 0 < ce ∧
    ∀ (momentOrder h r N profileOrder : ℕ),
    ∀ Klook : ℝ, 0 ≤ Klook →
    ∃ radius₁Min a₁Min radius₂Min a₂Min : ℝ,
      0 < radius₁Min ∧ 0 < a₁Min ∧ 0 < radius₂Min ∧ 0 < a₂Min ∧
    ∀ (radius₁ a₁ radius₂ a₂ : ℝ),
      radius₁Min ≤ radius₁ → a₁Min ≤ a₁ → radius₂Min ≤ radius₂ → a₂Min ≤ a₂ →
    ∃ Cσ Cop Cprofile Cmark : ℝ, ∃ Cform : ℕ → ℝ,
    ∃ CI Cweak cut Ccut Cpair Ctail Cpiv Csrc Crow Csplit Cenv Chs : ℝ,
    ∃ Cfixed > (0 : ℝ),
    ∃ Ccoarse Cmom : ℝ, 0 < Ccoarse ∧ 0 < Cmom ∧
    ∀ η > (0 : ℝ), ∃ L₀ : ℕ, 1 ≤ L₀ ∧ ∀ L ≥ L₀,
      EntryHistoryFull δ M c₀ Ce Cboundary Cb CopAbs (1 / 2) ε ς τ W P wide
        rankMax h γ ce r N 1 K K' Klook profileOrder Cσ Cop Cprofile Cmark Cform
        CI Cweak radius₁ a₁ radius₂ a₂ cut Ccut Cpair Ctail Cpiv Csrc Crow Csplit Cenv Chs Cfixed L (entryS0 L) ∧
      ProvisionalBounds L δ M (entryS0 L) (entryS0 L) ∧
      (∃ β₀ : ℝ≥0, (β₀ : ℝ≥0∞) < criticalIntensity L ∧ flowTime L β₀ = entryS0 L) ∧
      (∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
        flowTime L β ∈ Set.Icc (flowTime L ((1 - entryJ L ^ (1 / 100 : ℝ)).toNNReal)) (entryS0 L) →
        1 / 2 ≤ (β : ℝ) ∧ (β : ℝ) ≤ 3 / 2) ∧
      (∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
        flowTime L β ∈ Set.Icc (Cb * entryR L) (entryS0 L) →
        let j := entryJ L
        let J := fun z => ENNReal.ofReal (interaction L z)
        let τ₂ := twoPoint L β ⋆ᵣ₊ twoPoint L β
        let Jhat := fun θ : UnitAddTorus (Fin 6) => ∑' z, (interaction L z : ℂ) * mFourier z θ
        let d := fun θ => 1 - (Jhat θ).re
        0 < entryQJ L ∧
        |flowG L β - 1| + |flowV L β - 1| + |flowS L β / entryQJ L - 1| ≤ η ∧
        c₀ * j ≤ flowLambda L β ∧ flowLambda L β ≤ c₀⁻¹ * j ∧
        |gRate L β| + |vRate L β| + |uRate L β| ≤ Ccoarse * j ∧
        eta1 L β + (⨆ θ, markVariance L β θ) ≤ ENNReal.ofReal (Ccoarse * j ^ 2) ∧
        eta2 L β ≤ ENNReal.ofReal (Ccoarse * j ^ 2 * entryR L ^ 2) ∧
        (∀ θ, 0 < 1 + chiReal L β * d θ ∧ phi L β θ ≤ Ccoarse / (1 + chiReal L β * d θ)) ∧
        (⨆ z, (J ⋆ᵣ₊ (τ₂ ⋆ᵣ₊ τ₂)) z) ≤ ENNReal.ofReal (Ccoarse * j * chiReal L β) ∧
        (∀ z, 0 < interaction L z → ‖latticeEuclid z‖ ≤ corrLength L β) ∧
        ∀ k : ℕ, 1 ≤ k → k ≤ momentOrder →
          volumeMoment L β k < ⊤ ∧
          (volumeMoment L β k).toReal / (chiReal L β * zetaReal L β ^ (k - 1)) ≤ Cmom ∧
          Summable (fun z => ‖latticeEuclid z‖ ^ (2 * k) * normalizedTwoPoint L β z) ∧
          twoPointMoment L β (2 * k) ≤ Cmom * corrLength L β ^ (2 * k)) ∧
      (∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
        flowTime L β ∈ Set.Icc (entryS0 L / 4) (entryS0 L) →
        let lam := flowLambda L β
        0 < lam ∧
        0 < entryQJ L ∧ |flowB L β - 1| ≤ η ∧
        |lam / (continuumC4 / entryQJ L ^ 3) - 1| ≤ η ∧
        DifferentiableWithinAt ℝ (flowLambda L) (Set.Ici 0) β ∧
        |gRate L β / lam + 3| + |vRate L β / lam + 6| + |uRate L β / lam + 1 / 2| +
          |timeDeriv L (flowLambda L) β / lam ^ 2 + 21 / 2| ≤ δe / 4) ∧
      ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L → flowTime L β = entryS0 L →
        let lam := flowLambda L β
        c₀ * entryJ L ≤ lam ∧ lam ≤ c₀⁻¹ * entryJ L ∧ 0 < lam ∧
        |gRate L β / lam + 3| < δ ∧ |vRate L β / lam + 6| < δ ∧
        |timeDeriv L (flowLambda L) β / lam ^ 2 + 21 / 2| < δ ∧
        |vRate L β + 6 * lam| + |uRate L β + lam / 2| ≤ (δe / 4) * lam ∧
        eta1 L β + eta2 L β + (⨆ θ, markVariance L β θ) < ENNReal.ofReal lam ∧
        flowB L β ≤ Bbar))
    (h_variance_budget_lowerSemicontinuousOn : ∀ (L : ℕ) (hL : 1 ≤ L),
    LowerSemicontinuousOn
      (fun b : ℝ => eta1 L b.toNNReal + eta2 L b.toNNReal +
        ⨆ θ : UnitAddTorus (Fin 6), markVariance L b.toNNReal θ)
      {b : ℝ | 0 ≤ b ∧ ENNReal.ofReal b < criticalIntensity L})
    (δ Bbar : ℝ) (hδ : 0 < δ) (hδ₁ : δ ≤ 1e-8) (hBbar : 1 < Bbar)
    (rankFloor momentOrder : ℕ)
    (h r N order profileOrder : ℕ) (horder : 1 ≤ order) (Klook : ℝ) (hKlook : 0 ≤ Klook) :
    1 ≤ profileOrder →
    let M := 4 * Bbar
    ∃ L₀ : ℕ, 1 ≤ L₀ ∧ ∀ L ≥ L₀, ∀ βT : ℝ≥0,
      (βT : ℝ≥0∞) < criticalIntensity L → entryS0 L ≤ flowTime L βT →
        let strict (β : ℝ≥0) : Prop :=
          let lam := flowLambda L β
          |gRate L β / lam + 3| < δ ∧ |vRate L β / lam + 6| < δ ∧
          |timeDeriv L (flowLambda L) β / lam ^ 2 + 21 / 2| < δ ∧
          eta1 L β + eta2 L β + (⨆ θ, markVariance L β θ) < ENNReal.ofReal lam ∧
          flowB L β < M
        (∀ β : ℝ≥0, β ≤ βT → entryS0 L ≤ flowTime L β → strict β) ∧
        ClockStoppedBounds L δ M (entryS0 L) (flowTime L βT) := by
  intro hprof M
  let δe := δ / 50
  have hδe : 0 < δe := div_pos hδ (by norm_num)
  have hmargin : 2 * (δe / 4) < δ / 20 := by dsimp [δe]; linarith only [hδ]
  have hM : 2 ≤ M := by dsimp [M]; linarith only [hBbar]
  have hhalf : M / 2 < M := by linarith only [hM]
  have h20 : δ / 20 < δ := by linarith only [hδ]
  have h4 : δ / 4 < δ := by linarith only [hδ]
  -- The entry calibration and the bound on B are independent of the stopped catalogue.
  have start : ∃ L₀ : ℕ, ∀ L ≥ L₀, ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
      flowTime L β = entryS0 L →
      (|vRate L β + 6 * flowLambda L β| + |uRate L β + flowLambda L β / 2| ≤
        (δe / 4) * flowLambda L β) ∧ flowB L β ≤ Bbar := by
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, early⟩ :=
      (h_continuation_entry_history_and_strict_start δ Bbar hδ hδ₁ hBbar δe hδe hmargin).2.2
    obtain ⟨_, _, _, _, _, _, _, _, late⟩ :=
      early 1 1 1 1 1 1 one_pos one_pos one_pos one_pos one_pos one_pos rankFloor
    obtain ⟨r₁, a₁, r₂, a₂, _, _, _, _, finish⟩ :=
      late momentOrder h r N profileOrder Klook hKlook
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, ready⟩ :=
      finish r₁ a₁ r₂ a₂ le_rfl le_rfl le_rfl le_rfl
    obtain ⟨L₀, _, hstart⟩ := ready 1 one_pos
    refine ⟨L₀, fun L hL β hb he => ?_⟩
    have hh := (hstart L hL).2.2.2.2.2.2 β hb he
    exact ⟨hh.2.2.2.2.2.2.1, hh.2.2.2.2.2.2.2.2⟩
  obtain ⟨Le, he⟩ := start
  -- First choose the scalar order and the clock order.
  obtain ⟨c₀, Ce, Cboundary, Cb, CopAbs, hc₀, hc₀₁, _, hboundary, K, K', early⟩ :=
    h_continuation_closed_interval_at_possible_first_exit δ Bbar hδ hδ₁ hBbar
  obtain ⟨_, _, n, _, _, τs, hτs, scalar⟩ :=
    h_continuation_strict_scalar_and_coupling_bounds Cb CopAbs δ c₀ Ce K K' hδ₁ hc₀ hc₀₁
      Cboundary hboundary M δe hδe hmargin 1 1 1 1 1
  obtain ⟨_, _, conc⟩ := h_continuation_strict_variance_and_volume_concentration
    Cb CopAbs δ c₀ Ce K K' hδ₁ hc₀ hc₀₁ 1 1 1 1 1
  obtain ⟨τv, hτv, variance⟩ := conc M
  let q : ℕ := 2702
  have hq : IsClockCutOrder q := ⟨⟨1351, rfl⟩, by decide, by decide⟩
  let R₀ : ℕ := max rankFloor (max (n + 3) (clockMaxRank q))
  have hn : n + 3 ≤ R₀ := (le_max_left _ _).trans (le_max_right _ _)
  have hqr : clockMaxRank q ≤ R₀ := (le_max_right _ _).trans (le_max_right _ _)
  obtain ⟨τb, hτb, hB⟩ := h_continuation_stopped_B_bound_improves
    δ c₀ Ce Cboundary Cb CopAbs 1 1 1 1 1 R₀ K K' q hq hqr hδ₁ hc₀ hc₀₁ Bbar hBbar
  let τ := min τs (min τv τb)
  have hτ : 0 < τ := lt_min hτs (lt_min hτv hτb)
  have hτs' : τ ≤ τs := min_le_left _ _
  have hτv' : τ ≤ τv := (min_le_right _ _).trans (min_le_left _ _)
  have hτb' : τ ≤ τb := (min_le_right _ _).trans (min_le_right _ _)
  obtain ⟨rankMax, hrank, _, _, γ, ce, hγ, hce, late⟩ :=
    early 1 1 τ 1 1 1 one_pos one_pos hτ one_pos one_pos one_pos R₀
  have hRr : R₀ ≤ rankMax := hrank
  obtain ⟨r₁, a₁, r₂, a₂, _, _, _, _, finish⟩ :=
    late momentOrder order h r N profileOrder hprof Klook hKlook
  obtain ⟨Cσ, Cop, Cprofile, Cmark, Cform, CI, Cweak, cut, Ccut, Cpair, Ctail, Cpiv, Csrc,
      Crow, Csplit, Cenv, Chs, Cfixed, hfixed, _, _, _, _, _, _, Lc, hLc, closed⟩ :=
    finish r₁ a₁ r₂ a₂ le_rfl le_rfl le_rfl le_rfl
  obtain ⟨Ls, _, hs⟩ := scalar τ hτ hτs' Klook profileOrder h r N
    r₁ a₁ r₂ a₂ cut CI Cweak Cop Cprofile Cmark Cform Ccut Cpair Ctail Cpiv Csrc Crow Csplit Cenv
    hprof γ ce Cfixed hγ hce hfixed
  obtain ⟨_, _, Lv, _, hv⟩ := variance τ hτ hτv' Klook profileOrder h r N
    r₁ a₁ r₂ a₂ cut CI Cweak Cop Cprofile Cmark Cform Ccut Cpair Ctail Cpiv Csrc Crow Csplit Cenv
  obtain ⟨m₀, _, hm⟩ := hB τ hτ hτb' γ ce Cfixed hγ hce hfixed h r N Klook profileOrder
    Cσ Cop Cprofile Cmark Cform CI Cweak r₁ a₁ r₂ a₂ cut Ccut Cpair Ctail Cpiv Csrc Crow Csplit Cenv
    Chs hprof (3 / 4) (by norm_num) (by norm_num)
  obtain ⟨Lb, _, improveB⟩ := hm m₀ le_rfl
  -- All thresholds are fixed independently of the endpoint.
  refine ⟨max Lc (max Le (max Ls (max Lv Lb))), hLc.trans (le_max_left _ _), ?_⟩
  intro L hL βT hβT hT strict
  obtain ⟨hLc', hrest⟩ := max_le_iff.mp hL
  obtain ⟨hLe, hrest⟩ := max_le_iff.mp hrest
  obtain ⟨hLs, hrest⟩ := max_le_iff.mp hrest
  obtain ⟨hLv, hLb⟩ := max_le_iff.mp hrest
  have hL₁ := hLc.trans hLc'
  have hstart := he L hLe
  have allStrict : ∀ β : ℝ≥0, β ≤ βT → entryS0 L ≤ flowTime L β → strict β := by
    apply Auxiliary851.first_exit hL₁ hβT
      ((box_truncation_of_inputs
        (fun _ hL _ hb => subcritical_uniform_integrability hL hb) L).2.2 βT hβT 1)
      ((subcritical_uniform_integrability hL₁ hβT).2.1 1) δ M
    intro β hb hβ earlier
    obtain ⟨stopped, full, _⟩ := closed L hLc' β hb hβ earlier
    obtain ⟨hist, g, energy, weak, sig, op, threshold, rows, lc, var, loss, profile, fixed⟩ := full
    have full' : EntryHistoryFull δ M c₀ Ce Cboundary Cb CopAbs (1 / 2) 1 1 τ 1 1 1 R₀ h γ ce r N 1 K K'
        Klook profileOrder Cσ Cop Cprofile Cmark Cform CI Cweak r₁ a₁ r₂ a₂ cut Ccut Cpair Ctail Cpiv
        Csrc Crow Csplit Cenv Chs Cfixed L (flowTime L β) := ⟨hist, g, energy, weak, sig, op, threshold, rows, lc, var, loss, profile,
      Auxiliary572.entryFixedRank_antitone hRr fixed⟩
    have hB := improveB L hLb _ full' stopped
      (fun a ha heq => (hstart a ha heq).2) β hb ⟨hβ, le_rfl⟩
    have standing : EntryStanding L δ (max 2 M) c₀ K K' (flowTime L β)
        Cb CopAbs Klook profileOrder Cop Cprofile Cmark Cform CI Cweak τ r₁ a₁
        1 1 1 1 1 h r N r₂ a₂ cut Ccut Cpair Ctail Cpiv Csrc Crow Csplit Cenv := by
      rw [max_eq_right hM]
      exact ⟨hist, g, energy, weak, op, threshold, rows, profile⟩
    have hfix := Auxiliary572.entryFixedRank_antitone (hn.trans hRr) fixed
    have hscalar := hs L hLs _ standing var hfix
      (fun a ha heq => (hstart a ha heq).1) stopped β hb hβ le_rfl
    have hvar := hv L hLv _ standing var stopped β hb hβ le_rfl
    exact ⟨hscalar.2.2.2.1, hscalar.2.2.2.2.1.trans_lt h20, hscalar.2.2.2.2.2.2.trans_lt h4,
      hvar.1.trans_lt hvar.2.1, hB.trans_lt hhalf⟩
  exact ⟨allStrict, (closed L hLc' βT hβT hT (fun a ha => allStrict a ha.le)).1⟩

end Z6

end
