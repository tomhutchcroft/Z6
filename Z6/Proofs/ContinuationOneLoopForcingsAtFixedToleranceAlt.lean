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
import Z6.Foundations.FlowVariables
import Z6.Proofs.LargeContactLowFrequencyCap
import Z6.Proofs.SeparatedTripleContactInitialValue

/-!
# One-loop forcings on the stopped window

The target already assumes the entry data and stopped window supplied by the interval and
catalogue inputs in the continuation argument.
-/

public section

open Classical Filter MeasureTheory UnitAddTorus
open scoped DiscreteConvolution NNReal ENNReal Topology RealInnerProductSpace

namespace Z6

private theorem aux36_sum_three_errors {x y z ε lam : ℝ}
    (hx : x < ε / 3 * lam) (hy : y < ε / 3 * lam) (hz : z < ε / 3 * lam) :
    x + y + z ≤ ε * lam :=
  (add_lt_add (add_lt_add hx hy) hz).le.trans_eq (by ring)

set_option linter.unusedVariables false in
theorem continuation_one_loop_forcings_at_fixed_tolerance_of_inputs
    (h_stopped_one_loop_coefficients_and_forcings :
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
            ))
    (h_continuation_closed_interval_at_possible_first_exit :
      ∀ (δ Bbar : ℝ) (hδ : 0 < δ) (hδ₁ : δ ≤ 1e-8) (hBbar : 1 < Bbar),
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
    (h_continuation_finite_catalogue_choice_order :
      ∀ (a : ℝ) (ha : 2 / 3 < a) (ha₁ : a < 1)
        (δ Bbar : ℝ) (hδ : 0 < δ) (hδ₁ : δ ≤ 1e-8) (hBbar : 1 < Bbar)
        (δe : ℝ) (hδe : 0 < δe) (hmargin : 2 * (δe / 4) < δ / 20),
        let M := 4 * Bbar
        let ell₀ := Real.log 2 / 10
        let cPath : ℝ := min ((1 / (1000 * (1794 + 1))) / 32) (2e-5 / 4)
        let γstar : ℝ := min 2e-6 (min (cPath / 2) (1 / 1000))
        ∃ c₀ Ce Cb CopAbs : ℝ, 0 < c₀ ∧ c₀ ≤ 1 ∧ 0 < Ce ∧
        ∃ K K' : ℕ → ℝ,
        ∃ C_M > (0 : ℝ), ∃ Cboundary > (0 : ℝ),
        ∀ εloss ∈ Set.Ioo (0 : ℝ) (δ / 20), ∀ n₀ : ℕ, 1 ≤ n₀ →
        ∃ Nloss : ℕ, max 2701 (n₀ + 1) ≤ Nloss ∧ Odd Nloss ∧ C_M / εloss ≤ (Nloss : ℝ) ∧
        ∀ q : ℕ, IsClockCutOrder q →
        ∃ m₀ : ℕ, 1 ≤ m₀ ∧
        ∀ spatialRanks decoratedHalfRanks : Finset ℕ,
          (∀ k ∈ decoratedHalfRanks, 2700 ≤ 2 * k) →
        let rankFloor := max (max (Nloss + 3) (clockMaxRank q))
          (max (spatialRanks.sup id) (decoratedHalfRanks.sup fun k => 2 * k))
        ∃ rankMax : ℕ, rankFloor ≤ rankMax ∧ 2700 ≤ rankMax ∧ Even rankMax ∧
        ∃ γ₀ ∈ Set.Ioc (0 : ℝ) γstar, ∀ γ ∈ Set.Ioc (0 : ℝ) γ₀,
        ∀ (ε ς τ W P wide : ℝ),
          0 < ε → 0 < ς → 0 < τ → 0 < W → 0 < P → 0 < wide →
        ∃ ce > (0 : ℝ), ∃ Cfixed > (0 : ℝ),
        ∃ c > (0 : ℝ), ∃ c_e > (0 : ℝ), ∃ κ > (0 : ℝ),
        ∃ powers : List (ℝ≥0 × Set.Ici (1 : ℝ) × Set.Ioi (0 : ℝ)),
        let aCap := c_e / 4
        ∀ (J momentOrder pivotalOrder : ℕ), 3 / aCap < (J : ℝ) →
        ∀ (h r N profileOrder : ℕ), 1 ≤ profileOrder →
        ∀ Klook : ℝ, 0 ≤ Klook →
        ∃ radius₁Min a₁Min radius₂Min a₂Min : ℝ,
          0 < radius₁Min ∧ 0 < a₁Min ∧ 0 < radius₂Min ∧ 0 < a₂Min ∧
        ∀ (radius₁ a₁ radius₂ a₂ : ℝ),
          radius₁Min ≤ radius₁ → a₁Min ≤ a₁ → radius₂Min ≤ radius₂ → a₂Min ≤ a₂ →
        ∃ Cσ Cop Cprofile Cmark : ℝ, ∃ Cform : ℕ → ℝ,
        ∃ CI Cweak cut Ccut Cpair Ctail Cpiv Csrc Crow Csplit Cenv Chs : ℝ,
        ∃ Cvol Csp CpivMoment : ℝ, 0 < Cvol ∧ 0 < Csp ∧ 0 < CpivMoment ∧
        ∃ terms : List ClockErrorTerm,
          terms.map (fun e => (e.power, e.base, e.exponent)) = powers ∧
          (∀ e ∈ terms, 0 ≤ e.coefficient) ∧
        ∃ Cclock > (0 : ℝ), ∃ C_a > (0 : ℝ), ∃ Ccyc > (0 : ℝ), ∃ Ccap > (0 : ℝ),
        ∃ mBase : ℕ, m₀ ≤ mBase ∧
        let m (j : ℕ) := ⌈(mBase : ℝ) * ((j : ℝ) + 1) ^ a⌉₊
        (⨆ j, Cclock / (m j : ℝ)) ≤ 1 / 6 ∧
        Summable (fun j => (m j : ℝ) ^ (-3 / 2 : ℝ)) ∧
        Cclock * (∑' j, (m j : ℝ) ^ (-3 / 2 : ℝ)) ≤ C_a * (mBase : ℝ) ^ (-3 / 2 : ℝ) ∧
        6 * C_a * ell₀ * (mBase : ℝ) ^ (-3 / 2 : ℝ) ≤ Real.log (3 / 2) / 2 ∧
        ∃ L₀ : ℕ, 1 ≤ L₀ ∧ ∀ L ≥ L₀,
          1 + entryS0 L ≤ (entryJ L)⁻¹ ∧
          EntryHistoryFull δ M c₀ Ce Cboundary Cb CopAbs (1 / 2) ε ς τ W P wide
            rankMax h γ ce r N 1 K K' Klook profileOrder Cσ Cop Cprofile Cmark Cform
            CI Cweak radius₁ a₁ radius₂ a₂ cut Ccut Cpair Ctail Cpiv Csrc Crow Csplit Cenv Chs Cfixed
            L (entryS0 L) ∧
          ∀ T ≥ entryS0 L, ClockStoppedBounds L δ M (entryS0 L) T →
            EntryHistoryFull δ M c₀ Ce Cboundary Cb CopAbs (1 / 2) ε ς τ W P wide
            rankMax h γ ce r N 1 K K' Klook profileOrder Cσ Cop Cprofile Cmark Cform
            CI Cweak radius₁ a₁ radius₂ a₂ cut Ccut Cpair Ctail Cpiv Csrc Crow Csplit Cenv Chs Cfixed L T ∧
            (∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
              flowTime L β ∈ Set.Icc (entryS0 L / 2) T →
              let ξ := corrLength L β
              0 < flowLambda L β ∧ 0 < ξ ∧
              (∀ k : ℕ, k ≤ 5 → volumeBiased L β (fun A =>
                ENNReal.ofReal (normalizedVolume L β A) ^ k) ≤ ENNReal.ofReal C_M) ∧
              volumeBiased L β (finLift fun A => ENNReal.ofReal ((shapeSpread L β A) ^ 2)) ≤
                ENNReal.ofReal C_M ∧
              volumeBiased L β (finLift fun A => ENNReal.ofReal
                ((normalizedVolume L β A : ℝ) ^ 2 * shapeSpread L β A)) ≤ ENNReal.ofReal C_M ∧
              (∀ k : ℕ, 1 ≤ k → k ≤ max momentOrder (J + 2) →
                volumeMoment L β k < ⊤ ∧
                (volumeMoment L β k).toReal / (chiReal L β * zetaReal L β ^ (k - 1)) ≤ Cvol) ∧
              (∀ k : ℕ, 1 ≤ k → k ≤ max momentOrder (J + 1) →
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
                    susceptibility L β * (1 + z) ^ (1 / 2 : ℝ)) ∧
              (entryS0 L ≤ flowTime L β →
                -Cclock * flowLambda L β ^ κ ≤ clockDiscrepancyH L β ∧
                (∀ (k : ℕ) [NeZero k], 2 ≤ k → k ∈ spatialRanks → ∀ i : Fin k, i ≠ 0 →
                  |spatialCycleCoeff L β k i - spatialCycleConst k i.val| ≤ Ccyc * flowLambda L β ^ c) ∧
                0 < cycleUnitU L β 2 ∧ 0 < xiSqReal L β ∧ 1 ≤ clockScale L β ∧
                ∀ mFilter ≥ m₀,
                  let Wm (N : ℕ) := clockFilter mFilter (fun z : ℝ => clockTest (clockScale L β) z N)
                  let displacement (z : Fin 6 → ℤ) := ‖latticeEuclid z‖ ^ 2 / xiSqReal L β
                  Integrable Wm (clockK L β) ∧
                  Integrable (fun p : (Finset (Fin 6 → ℤ) × Finset Bond) × ℕ ×
                      (Fin 6 → ℤ) × (Fin 6 → ℤ) =>
                    displacement (p.2.2.2 - p.2.2.1) * Wm p.2.1) (clockLabelledMeasure L β) ∧
                  (∫ N, Wm N ∂clockK L β) +
                      clockLabelledH L β displacement Wm / cycleUnitU L β 2 ≤
                    Ccap * clockFilterKernel mFilter 1 * (mFilter : ℝ) ^ (-3 : ℝ) +
                    Ccap * (8 : ℝ) ^ mFilter * flowLambda L β ^ aCap + Ccap * flowLambda L β)) ∧
            ∀ βs βt : ℝ≥0, βs ≤ βt → (βt : ℝ≥0∞) < criticalIntensity L →
              entryS0 L ≤ flowTime L βs → flowTime L βt ≤ T - 1 →
              let s := flowTime L βs
              let t := flowTime L βt
              let ell := F18.weightedTimeIntegral L s t (fun _ => 1)
              IntervalIntegrable (fun b : ℝ => flowLambda L b * (flowG L b * chiReal L b))
                volume (βs : ℝ) (βt : ℝ) ∧
              IntervalIntegrable (fun b : ℝ => flowLambda L b * clockDiscrepancyH L b.toNNReal *
                (flowG L b * chiReal L b)) volume (βs : ℝ) (βt : ℝ) ∧
              IntervalIntegrable (fun b : ℝ => flowLambda L b * clockDiscrepancyD L b.toNNReal *
                (flowG L b * chiReal L b)) volume (βs : ℝ) (βt : ℝ) ∧
              (ell ≤ ell₀ → ∀ mFilter ≥ m₀,
                |clockIntegralD L s t| ≤ Cclock / (mFilter : ℝ) * |clockIntegralH L s t| +
                  Cclock * ell * (mFilter : ℝ) ^ (-3 / 2 : ℝ) +
                  clockAdmissibleError terms mFilter (flowLambda L βs)))
    (Cb CopAbs : ℝ) (δ c₀ Cvar : ℝ) (K K' : ℕ → ℝ) (hδ : δ ≤ 1e-8) (hc₀ : 0 < c₀) (hc₀₁ : c₀ ≤ 1)
    (Cboundary : ℝ) (hCboundary : 0 < Cboundary) (M_B : ℝ)
    (rowLoss rowDecay rowWindow rowPower rowWidth : ℝ) :
    ∀ ε > (0 : ℝ), ∃ N : ℕ, 2701 ≤ N ∧ Odd N ∧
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
      ClockStoppedBounds L δ M_B (entryS0 L) T →
      ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
        entryS0 L ≤ flowTime L β → flowTime L β ≤ T →
        let lam := flowLambda L β
        let G := flowG L β
        let χ := chiReal L β
        let m₂ : ℝ → ℝ := fun b => (volumeSecondMoment L b.toNNReal).toReal
        let s₂ : ℝ → ℝ := fun b => (spatialSecondMoment L b.toNNReal).toReal
        let F_V := derivWithin (derivWithin m₂ (Set.Ici 0)) (Set.Ici 0) β /
          (G ^ 2 * χ ^ 2 * m₂ β) - 12 - 6 * vRate L β - (2 / 3) * vRate L β ^ 2
        let F_S := derivWithin (derivWithin s₂ (Set.Ici 0)) (Set.Ici 0) β /
          (G ^ 2 * χ ^ 2 * s₂ β) - 6 - 4 * uRate L β
        volumeSecondMoment L β < ⊤ ∧ spatialSecondMoment L β < ⊤ ∧
        0 < G ∧ 0 < χ ∧ 0 < m₂ β ∧ 0 < s₂ β ∧ 0 < lam ∧
        (∀ᶠ b in 𝓝[Set.Ici 0] (β : ℝ), DifferentiableWithinAt ℝ m₂ (Set.Ici 0) b) ∧
        DifferentiableWithinAt ℝ (derivWithin m₂ (Set.Ici 0)) (Set.Ici 0) β ∧
        (∀ᶠ b in 𝓝[Set.Ici 0] (β : ℝ), DifferentiableWithinAt ℝ s₂ (Set.Ici 0) b) ∧
        DifferentiableWithinAt ℝ (derivWithin s₂ (Set.Ici 0)) (Set.Ici 0) β ∧
        |gRate L β + 3 * lam| + |F_V + 15 * lam| + |F_S + (13 / 2) * lam| ≤ ε * lam := by
  clear h_continuation_closed_interval_at_possible_first_exit
    h_continuation_finite_catalogue_choice_order
  intro ε hε
  obtain ⟨N, hN, hOdd, τe₀, hτe₀, hstop⟩ :=
    h_stopped_one_loop_coefficients_and_forcings Cboundary hCboundary Cb CopAbs
      δ (max 2 M_B) c₀ Cvar K K' hδ hc₀ hc₀₁ rowLoss rowDecay rowWindow rowPower rowWidth
      (ε / 3) (div_pos hε (by norm_num))
  refine ⟨N, hN, hOdd, τe₀, hτe₀, ?_⟩
  intro τe hτe hτle Klook profileOrder rowContactOrder rowMomentOrder rowTailOrder
    Re ae rowRadius rowThreshold rowCut CI Cweak Cop Cprofile Cmark Cform
    rowCutConst rowPairConst rowTailConst rowPivotalConst rowSourceConst rowTraceConst
    rowSplitConst rowEnvelopeConst hprofile γ ce Ce hγ hce hCe
  obtain ⟨L₀, hlarge⟩ := hstop τe hτe hτle Klook profileOrder rowContactOrder rowMomentOrder
    rowTailOrder Re ae rowRadius rowThreshold rowCut CI Cweak Cop Cprofile Cmark Cform
    rowCutConst rowPairConst rowTailConst rowPivotalConst rowSourceConst rowTraceConst
    rowSplitConst rowEnvelopeConst hprofile γ ce Ce hγ hce hCe
  refine ⟨max 1 L₀, le_max_left _ _, ?_⟩
  intro L hL T hentry hvar hrank _hclock β hβ hs hT
  obtain ⟨hL₁, hL₀⟩ := max_le_iff.mp hL
  obtain ⟨hm, hdm, hs₂, hds, hg, hV, hS⟩ :=
    (hlarge L hL₀ T hentry hrank hvar β hβ hs hT).2
  have hβpos : 0 < (β : ℝ) :=
    lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1 / 2)
      (Auxiliary269.lambda_le_of_stopped hL₁ hentry.1 hβ hs hT).1
  have hβ' : ENNReal.ofReal (β : ℝ) < criticalIntensity L := by
    rwa [ENNReal.ofReal_coe_nnreal]
  have hvol := volumeSecondMoment_lt_top hβ
  have hsp := spatialSecondMoment_lt_top hβ
  have hvolpos : 0 < (volumeSecondMoment L (β : ℝ).toNNReal).toReal := by
    rw [Real.toNNReal_coe]
    exact ENNReal.toReal_pos
      ((zero_lt_one.trans_le (one_le_susceptibility L β)).trans_le
        (susceptibility_le_volumeSecondMoment L β)).ne' hvol.ne
  have hsppos : 0 < (spatialSecondMoment L (β : ℝ).toNNReal).toReal := by
    rw [Real.toNNReal_coe]
    exact ENNReal.toReal_pos (spatialSecondMoment_pos hL₁ hβpos).ne' hsp.ne
  exact ⟨hvol, hsp, Auxiliary243.flowG_pos hL₁ hβ, chiReal_pos hβ', hvolpos, hsppos,
    flowLambda_pos hL₁ hβpos hβ', hm, hdm, hs₂, hds, aux36_sum_three_errors hg hV hS⟩

end Z6
