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
import Z6.Proofs.ContinuationSuppliesSpatialTransportWindowsAlt

/-! # Conditional wrapper for the stopped spatial transport windows -/

public section

open Filter MeasureTheory UnitAddTorus
open scoped DiscreteConvolution NNReal ENNReal Topology RealInnerProductSpace

namespace Z6

set_option linter.unusedVariables false in
/-- The spatial windows use continuation_finite_catalogue_choice_order and
clock_scalar_forcing_expansions for the requested entry data. -/
theorem continuation_supplies_spatial_transport_windows_of_inputs
    (h_augmented_provisional_bounds_at_all_subcritical_times :
      ∀ (δ Bbar : ℝ) (hδ : 0 < δ) (hδ₁ : δ ≤ 1e-8) (hBbar : 1 < Bbar)
      (δe : ℝ) (hδe : 0 < δe) (hmargin : 2 * (δe / 4) < δ / 20) (rankFloor : ℕ),
      let M := 4 * Bbar
      ∃ c₀ Ce Cboundary Cb CopAbs : ℝ, 0 < c₀ ∧ c₀ ≤ 1 ∧ 0 < Ce ∧ 0 < Cboundary ∧
      ∃ K K' : ℕ → ℝ,
      ∀ (ε ς τ W P wide : ℝ),
        0 < ε → 0 < ς → 0 < τ → 0 < W → 0 < P → 0 < wide →
      ∃ rankMax : ℕ, rankFloor ≤ rankMax ∧ 2700 ≤ rankMax ∧ Even rankMax ∧
      ∃ γ ce : ℝ, 0 < γ ∧ 0 < ce ∧
      ∀ (momentOrder h r N profileOrder : ℕ), 1 ≤ profileOrder →
      ∀ Klook : ℝ, 0 ≤ Klook →
      ∃ radius₁Min a₁Min radius₂Min a₂Min : ℝ,
        0 < radius₁Min ∧ 0 < a₁Min ∧ 0 < radius₂Min ∧ 0 < a₂Min ∧
      ∀ (radius₁ a₁ radius₂ a₂ : ℝ),
        radius₁Min ≤ radius₁ → a₁Min ≤ a₁ → radius₂Min ≤ radius₂ → a₂Min ≤ a₂ →
      ∃ Cσ Cop Cprofile Cmark : ℝ, ∃ Cform : ℕ → ℝ,
      ∃ CI Cweak cut Ccut Cpair Ctail Cpiv Csrc Crow Csplit Cenv Chs : ℝ,
      ∃ Cfixed > (0 : ℝ),
      ∃ Cmom > (0 : ℝ), ∃ L₀ : ℕ, 1 ≤ L₀ ∧ ∀ L ≥ L₀,
        (∃ β₀ : ℝ≥0, (β₀ : ℝ≥0∞) < criticalIntensity L ∧ flowTime L β₀ = entryS0 L) ∧
        ∀ T ≥ entryS0 L,
          EntryHistoryFull δ M c₀ Ce Cboundary Cb CopAbs (1 / 2) ε ς τ W P wide
          rankMax h γ ce r N 1 K K' Klook profileOrder Cσ Cop Cprofile Cmark Cform
          CI Cweak radius₁ a₁ radius₂ a₂ cut Ccut Cpair Ctail Cpiv Csrc Crow Csplit Cenv Chs Cfixed L T ∧
          ClockStoppedBounds L δ M (entryS0 L) T ∧
          ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
            flowTime L β ∈ Set.Icc (entryS0 L) T →
            flowB L β ≤ M / 2 ∧
            ∀ k : ℕ, 1 ≤ k → k ≤ momentOrder →
              volumeMoment L β k < ⊤ ∧
              (volumeMoment L β k).toReal / (chiReal L β * zetaReal L β ^ (k - 1)) ≤ Cmom)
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
    (h_clock_scalar_forcing_expansions :
      ∀ (R : ℕ) (hR : 2700 ≤ R) (hReven : Even R) (Cb CopAbs : ℝ) (Cboundary δ c₀ Cvar : ℝ) (K K' : ℕ → ℝ)
      (hδ : δ ≤ 1e-8) (hc₀ : 0 < c₀) (hc₀₁ : c₀ ≤ 1) (rowLoss rowDecay rowWindow rowPower rowWidth : ℝ),
      ∀ M_B : ℝ,
      ∃ τe₀ > (0 : ℝ), ∀ τe : ℝ, 0 < τe → τe ≤ τe₀ →
      ∀ (γ : ℝ) (ce : ℝ) (Ce : ℝ), 0 < γ → 0 < ce → 0 < Ce →
      ∃ c > (0 : ℝ),
      ∀ (Klook : ℝ) (profileOrder rowContactOrder rowMomentOrder rowTailOrder : ℕ)
        (Re ae rowRadius rowThreshold rowCut CI Cweak Cop Cprofile Cmark : ℝ) (Cform : ℕ → ℝ)
        (rowCutConst rowPairConst rowTailConst rowPivotalConst rowSourceConst rowTraceConst
          rowSplitConst rowEnvelopeConst : ℝ),
      1 ≤ profileOrder →
      ∃ C > (0 : ℝ), ∃ L₀ : ℕ, 1 ≤ L₀ ∧
      ∀ L ≥ L₀, ∀ T : ℝ,
        EntryStanding L δ (max 2 M_B) c₀ K K' T
            Cb CopAbs Klook profileOrder Cop Cprofile Cmark Cform CI Cweak τe Re ae
            rowLoss rowDecay rowWindow rowPower rowWidth rowContactOrder rowMomentOrder rowTailOrder
            rowRadius rowThreshold rowCut rowCutConst rowPairConst rowTailConst rowPivotalConst
            rowSourceConst rowTraceConst rowSplitConst rowEnvelopeConst →
        EntryStrictVariance Cvar L → EntryFixedRank Cboundary R (1 / 2) γ ce 1 Ce L →
        ClockStoppedBounds L δ M_B (entryS0 L) T →
        ∃ rg rv : ℝ≥0 → ℝ,
        (∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
          entryS0 L ≤ flowTime L β → flowTime L β ≤ T →
            let m₂ : ℝ → ℝ := fun b => (volumeSecondMoment L b.toNNReal).toReal
            let F_V := derivWithin (derivWithin m₂ (Set.Ici 0)) (Set.Ici 0) β /
              (flowG L β ^ 2 * chiReal L β ^ 2 * m₂ β) -
              12 - 6 * vRate L β - (2 / 3) * vRate L β ^ 2
            let lam := flowLambda L β
            let h := clockDiscrepancyH L β
            let d := clockDiscrepancyD L β
            volumeSecondMoment L β < ⊤ ∧ 0 < m₂ β ∧ 0 < flowG L β ∧ 0 < chiReal L β ∧
            0 < lam ∧ DifferentiableWithinAt ℝ (fun b => Real.log (flowG L b)) (Set.Ici 0) β ∧
            (∀ᶠ b in 𝓝[Set.Ici 0] (β : ℝ), DifferentiableWithinAt ℝ m₂ (Set.Ici 0) b) ∧
            DifferentiableWithinAt ℝ (derivWithin m₂ (Set.Ici 0)) (Set.Ici 0) β ∧
            gRate L β + 3 * lam = -2 * lam * h + rg β ∧
            F_V - 5 * gRate L β = -2 * lam * h - 6 * lam * d + rv β ∧
            F_V + 15 * lam + 12 * lam * h + 6 * lam * d = 5 * rg β + rv β ∧
            |rg β| + |rv β| ≤ C * lam ^ (1 + c)))
    (h_finite_decorated_cycle_catalogue_bounds :
      ∀ (ranks : Finset ℕ) (hranks : ∀ k ∈ ranks, 2700 ≤ 2 * k) (Cb CopAbs : ℝ) (δ c₀ : ℝ) (K K' : ℕ → ℝ)
      (hδ : δ ≤ 1e-8) (hc₀ : 0 < c₀) (hc₀1 : c₀ ≤ 1) (rowLoss rowDecay rowWindow rowPower rowWidth : ℝ),
      let cPath : ℝ := min ((1 / (1000 * (1794 + 1))) / 32) (2e-5 / 4)
      let γstar : ℝ := min 2e-6 (min (cPath / 2) (1 / 1000))
      ∃ γ₀ > (0 : ℝ), γ₀ ≤ γstar ∧ ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ →
      ∃ c > (0 : ℝ), ∀ M : ℝ,
      ∃ τe₀ > (0 : ℝ), ∀ τe : ℝ, 0 < τe → τe ≤ τe₀ →
      ∀ (Klook : ℝ) (profileOrder rowContactOrder rowMomentOrder rowTailOrder : ℕ)
        (Re ae rowRadius rowThreshold rowCut CI Cweak Cop Cprofile Cmark : ℝ) (Cform : ℕ → ℝ)
        (rowCutConst rowPairConst rowTailConst rowPivotalConst rowSourceConst rowTraceConst
          rowSplitConst rowEnvelopeConst : ℝ),
      1 ≤ profileOrder →
      ∃ C > (0 : ℝ),
      ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → ∀ T : ℝ,
        EntryStanding L δ M c₀ K K' T
            Cb CopAbs Klook profileOrder Cop Cprofile Cmark Cform CI Cweak τe Re ae
            rowLoss rowDecay rowWindow rowPower rowWidth rowContactOrder rowMomentOrder rowTailOrder
            rowRadius rowThreshold rowCut rowCutConst rowPairConst rowTailConst rowPivotalConst
            rowSourceConst rowTraceConst rowSplitConst rowEnvelopeConst →
        ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
          entryS0 L ≤ flowTime L β → flowTime L β ≤ T →
          let lam := flowLambda L β
          ∀ (k : ℕ) (hk : k ∈ ranks),
          let g := ContactGraph.cycle k
          let root : Fin g.n := ⟨0, by exact Nat.mul_pos two_pos (by have := hranks k hk; omega)⟩
          ∀ (a : Fin g.n → ℕ), (∀ i, a i ≤ 2) → 2 ≤ ∑ i, a i → (∑ i, a i) ≤ 4 →
          let one : LabelledTest g a := fun _ _ _ _ => 1
          let small : LabelledTest g a :=
            fun _ A _ _ => if cutoffWeight L β g γ A = 0 then 1 else 0
          exposureG L β g root a small ≤ C * lam ^ c ∧
          exposureIe L β g root a small ≤ C * lam ^ c ∧
          identificationError L β g root a γ ≤ C * lam ^ c ∧
          boundaryError L β g root a γ ≤ C * lam ^ c ∧
          deletionError L β g root a γ ≤ C * lam ^ c ∧
          exposureIe L β g root a one - C * lam ^ c ≤ exposureG L β g root a one ∧
          ∀ (d : ℕ) (testPos : Fin d ↪ Fin g.n), d ≤ 3 →
            (∀ j, g.odd (testPos j) = true ∧ a (testPos j) = 0) →
            (∀ j e i, g.ends e = (testPos j, i) ∨ g.ends e = (i, testPos j) → a i = 0) →
            (∀ i j, i ≠ j → testPos j ≠ finRotate (2 * k) (finRotate (2 * k) (testPos i))) →
          ∀ F : (Fin d → ℕ) → ℝ≥0∞, Antitone F → (∀ n, F n ≤ 1) →
          ∀ b : (Fin g.m → (Fin 6 → ℤ) × (Fin 6 → ℤ)) →
              ((i : Fin g.n) → Fin (a i) → Fin 6 → ℤ) → ℝ≥0∞,
            (∀ ℓ v, b ℓ v ≤ 1) →
          let test : LabelledTest g a := fun η _ ℓ v =>
            b ℓ v * F (fun j => pivotalDist (η (testPos j))
              (ℓ ((finRotate (2 * k)).symm (testPos j))).2 (ℓ (testPos j)).1)
          exposureG L β g root a test ≤ exposureIe L β g root a test + C * lam ^ c)
    (δ Bbar : ℝ) (hδ : 0 < δ) (hδ₁ : δ ≤ 1e-8) (hBbar : 1 < Bbar)
    (q : ℕ) (hq : IsClockCutOrder q) (spatialRanks decoratedHalfRanks : Finset ℕ)
    (hranks : ∀ r ∈ spatialRanks, 2 ≤ r) (hdecorated : ∀ k ∈ decoratedHalfRanks, 2700 ≤ 2 * k) :
    let M := 4 * Bbar
    let rankFloor := max (clockMaxRank q)
      (max (spatialRanks.sup id) (decoratedHalfRanks.sup fun k => 2 * k))
    let cPath : ℝ := min ((1 / (1000 * (1794 + 1))) / 32) (2e-5 / 4)
    let γstar : ℝ := min 2e-6 (min (cPath / 2) (1 / 1000))
    ∃ c₀ Ce Cboundary Cb CopAbs : ℝ, 0 < c₀ ∧ c₀ ≤ 1 ∧ 0 < Ce ∧ 0 < Cboundary ∧
    ∃ K K' : ℕ → ℝ,
    ∀ (ε ς τ W P wide : ℝ),
      0 < ε → 0 < ς → 0 < τ → 0 < W → 0 < P → 0 < wide →
    ∃ rankMax : ℕ, rankFloor ≤ rankMax ∧ 2700 ≤ rankMax ∧ Even rankMax ∧
    ∃ γ ∈ Set.Ioc (0 : ℝ) γstar, ∃ ce > (0 : ℝ),
    ∃ Cfixed > (0 : ℝ),
    ∃ c cScalar : ℝ, 0 < c ∧ 0 < cScalar ∧
    ∀ (momentOrder h r N profileOrder : ℕ), 1 ≤ profileOrder →
    ∀ Klook : ℝ, 0 ≤ Klook →
    ∃ radius₁Min a₁Min radius₂Min a₂Min : ℝ,
      0 < radius₁Min ∧ 0 < a₁Min ∧ 0 < radius₂Min ∧ 0 < a₂Min ∧
    ∀ (radius₁ a₁ radius₂ a₂ : ℝ),
      radius₁Min ≤ radius₁ → a₁Min ≤ a₁ → radius₂Min ≤ radius₂ → a₂Min ≤ a₂ →
    ∃ Cσ Cop Cprofile Cmark : ℝ, ∃ Cform : ℕ → ℝ,
    ∃ CI Cweak cut Ccut Cpair Ctail Cpiv Csrc Crow Csplit Cenv Chs : ℝ,
    ∃ Cvol Csp Ccyc Cscalar : ℝ, 0 < Cvol ∧ 0 < Csp ∧ 0 < Ccyc ∧ 0 < Cscalar ∧
    ∃ L₀ : ℕ, 1 ≤ L₀ ∧ ∀ L ≥ L₀, ∀ T ≥ entryS0 L,
      EntryHistoryFull δ M c₀ Ce Cboundary Cb CopAbs (1 / 2) ε ς τ W P wide
        rankMax h γ ce r N 1 K K' Klook profileOrder Cσ Cop Cprofile Cmark Cform
        CI Cweak radius₁ a₁ radius₂ a₂ cut Ccut Cpair Ctail Cpiv Csrc Crow Csplit Cenv Chs Cfixed L T ∧
      ClockStoppedBounds L δ M (entryS0 L) T ∧
      ∃ rB : ℝ≥0 → ℝ,
      (∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
        flowTime L β ∈ Set.Icc (entryS0 L) T →
        let lam := flowLambda L β
        0 < lam ∧ flowB L β ≤ M / 2 ∧
          (∀ k : ℕ, 1 ≤ k → k ≤ momentOrder →
            volumeMoment L β k < ⊤ ∧
            (volumeMoment L β k).toReal / (chiReal L β * zetaReal L β ^ (k - 1)) ≤ Cvol) ∧
          (∀ k : ℕ, 1 ≤ k → k ≤ momentOrder →
            Summable (fun z => ‖latticeEuclid z‖ ^ (2 * k) * normalizedTwoPoint L β z) ∧
            Summable (fun z => ‖latticeEuclid z‖ ^ (2 * k) * sigmaLaw L β z) ∧
            twoPointMoment L β (2 * k) + sigmaMoment L β (2 * k) ≤ Csp * corrLength L β ^ (2 * k)) ∧
        (∀ k : ℕ, 1 ≤ k → k ≤ momentOrder →
          volumeBiased L β (finLift fun A => ENNReal.ofReal ((shapeSpread L β A) ^ k)) ≤
            ENNReal.ofReal Csp ∧
          ContDiff ℝ ((2 * k : ℕ) : WithTop ℕ∞) (markProfileF L β) ∧
          ∀ j : ℕ, j ≤ 2 * k → ∀ w : ℝ,
            |iteratedDeriv j (markProfileF L β) w| ≤ Csp / flowG L β) ∧
        (∀ (p : ℕ) [NeZero p], p ∈ spatialRanks → ∀ i : Fin p, i ≠ 0 →
          |spatialCycleCoeff L β p i - spatialCycleConst p i.val| ≤ Ccyc * lam ^ c) ∧
        (∀ (k : ℕ) (hk : k ∈ decoratedHalfRanks),
          let g := ContactGraph.cycle k
          let root : Fin g.n := ⟨0, by
            exact Nat.mul_pos two_pos (by have := hdecorated k hk; omega)⟩
          ∀ marks : Fin g.n → ℕ, (∀ i, marks i ≤ 2) →
              2 ≤ ∑ i, marks i → (∑ i, marks i) ≤ 4 →
          let one : LabelledTest g marks := fun _ _ _ _ => 1
          let small : LabelledTest g marks :=
            fun _ A _ _ => if cutoffWeight L β g γ A = 0 then 1 else 0
          exposureG L β g root marks small ≤ Ccyc * lam ^ c ∧
          exposureIe L β g root marks small ≤ Ccyc * lam ^ c ∧
          identificationError L β g root marks γ ≤ Ccyc * lam ^ c ∧
          boundaryError L β g root marks γ ≤ Ccyc * lam ^ c ∧
          deletionError L β g root marks γ ≤ Ccyc * lam ^ c ∧
          exposureIe L β g root marks one - Ccyc * lam ^ c ≤ exposureG L β g root marks one) ∧
        let m₂ : ℝ → ℝ := fun b => (volumeSecondMoment L b.toNNReal).toReal
        let F_V := derivWithin (derivWithin m₂ (Set.Ici 0)) (Set.Ici 0) β /
          (flowG L β ^ 2 * chiReal L β ^ 2 * m₂ β) -
          12 - 6 * vRate L β - (2 / 3) * vRate L β ^ 2
        let h := clockDiscrepancyH L β
        let d := clockDiscrepancyD L β
        let Q : ℝ → ℝ := fun b => 2 * Real.log (flowB L b) + vRate L b
        volumeSecondMoment L β < ⊤ ∧ 0 < m₂ β ∧ 0 < flowG L β ∧ 0 < chiReal L β ∧
        (∀ᶠ b in 𝓝[Set.Ici 0] (β : ℝ), DifferentiableWithinAt ℝ m₂ (Set.Ici 0) b) ∧
        DifferentiableWithinAt ℝ (derivWithin m₂ (Set.Ici 0)) (Set.Ici 0) β ∧
        |gRate L β + 3 * lam + 2 * lam * h| +
          |F_V - 5 * gRate L β + 2 * lam * h + 6 * lam * d| ≤ Cscalar * lam ^ (1 + cScalar) ∧
        0 < flowB L β ∧ DifferentiableWithinAt ℝ Q (Set.Ici 0) β ∧
        0 < derivWithin (flowTime L) (Set.Ici 0) β ∧
        timeDeriv L Q β = -2 * lam * h - 6 * lam * d + rB β) ∧
      ∀ βs βt : ℝ≥0, βs ≤ βt → (βt : ℝ≥0∞) < criticalIntensity L →
        entryS0 L ≤ flowTime L βs → flowTime L βt ≤ T →
        let rho : ℝ → ℝ := fun b => |rB b.toNNReal| * (flowG L b * chiReal L b)
        IntervalIntegrable rho volume (βs : ℝ) (βt : ℝ) ∧
        (∫ b in (βs : ℝ)..(βt : ℝ), rho b) ≤
          Cscalar * (flowLambda L βs ^ cScalar + flowLambda L βs) := by
  exact Z6.continuation_supplies_spatial_transport_windows_alt_of_inputs
    h_augmented_provisional_bounds_at_all_subcritical_times h_continuation_finite_catalogue_choice_order
    h_clock_scalar_forcing_expansions h_finite_decorated_cycle_catalogue_bounds
    δ Bbar hδ hδ₁ hBbar q hq spatialRanks decoratedHalfRanks hranks hdecorated

end Z6
