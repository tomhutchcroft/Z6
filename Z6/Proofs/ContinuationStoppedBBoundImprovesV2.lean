/-
Copyright (c) 2026 Tom Hutchcroft. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tom Hutchcroft
-/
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

/-! # Continuation: the stopped B bound improves -/

open Filter MeasureTheory UnitAddTorus
open scoped DiscreteConvolution NNReal ENNReal Topology RealInnerProductSpace
open Classical

public section

namespace Z6

theorem continuation_stopped_B_bound_improves_of_inputs_v2
    (h_continuation_closed_interval_at_possible_first_exit : ∀
      (δ Bbar : ℝ) (_hδ : 0 < δ) (_hδ₁ : δ ≤ 1e-8) (_hBbar : 1 < Bbar)
      ,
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
    (h_continuation_entry_history_and_strict_start : ∀
      (δ Bbar : ℝ) (_hδ : 0 < δ) (_hδ₁ : δ ≤ 1e-8) (_hBbar : 1 < Bbar)
      (δe : ℝ) (_hδe : 0 < δe) (_hmargin : 2 * (δe / 4) < δ / 20)
      ,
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
    (h_clock_stopped_constant_B_improvement : ∀
      (δ c₀ Ce Cboundary Cb CopAbs ε ς W P wide : ℝ)
      (rankMax : ℕ) (K K' : ℕ → ℝ)
      (q : ℕ) (_hq : IsClockCutOrder q) (_hrank : clockMaxRank q ≤ rankMax)
      (_hδ : δ ≤ 1e-8) (_hc₀ : 0 < c₀) (_hc₀₁ : c₀ ≤ 1)
      (Bbar : ℝ) (_hBbar : 0 < Bbar),
      ∃ τe₀ > (0 : ℝ), ∀ τ : ℝ, 0 < τ → τ ≤ τe₀ →
      ∀ (γ ce Cfixed : ℝ), 0 < γ → 0 < ce → 0 < Cfixed →
      ∀ (h r N : ℕ)
      (Klook : ℝ) (profileOrder : ℕ) (Cσ Cop Cprofile Cmark : ℝ) (Cform : ℕ → ℝ)
      (CI Cweak radius₁ a₁ radius₂ a₂ cut Ccut Cpair Ctail Cpiv Csrc Crow Csplit Cenv Chs : ℝ),
      1 ≤ profileOrder →
      ∀ a : ℝ, 2 / 3 < a → a < 1 → ∃ m₀ : ℕ, 1 ≤ m₀ ∧
      ∀ mBase ≥ m₀, ∃ L₀ : ℕ, 1 ≤ L₀ ∧ ∀ L ≥ L₀, ∀ T : ℝ,
        let M_B := 4 * Bbar
        EntryHistoryFull δ (max 2 M_B) c₀ Ce Cboundary Cb CopAbs (1 / 2) ε ς τ W P wide
          rankMax h γ ce r N 1 K K' Klook profileOrder Cσ Cop Cprofile Cmark Cform
          CI Cweak radius₁ a₁ radius₂ a₂ cut Ccut Cpair Ctail Cpiv Csrc Crow Csplit Cenv Chs Cfixed L T →
        ClockStoppedBounds L δ M_B (entryS0 L) T →
        (∀ β₀ : ℝ≥0, (β₀ : ℝ≥0∞) < criticalIntensity L → flowTime L β₀ = entryS0 L →
          flowB L β₀ ≤ Bbar) →
        ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
          entryS0 L ≤ flowTime L β → flowTime L β ≤ T →
          flowB L β ≤ M_B / 2)
    (h_continuation_finite_catalogue_choice_order : ∀
      (a : ℝ) (_ha : 2 / 3 < a) (_ha₁ : a < 1)
      (δ Bbar : ℝ) (_hδ : 0 < δ) (_hδ₁ : δ ≤ 1e-8) (_hBbar : 1 < Bbar)
      (δe : ℝ) (_hδe : 0 < δe) (_hmargin : 2 * (δe / 4) < δ / 20)
      ,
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
    (δ c₀ Ce Cboundary Cb CopAbs ε ς W P wide : ℝ)
    (rankMax : ℕ) (K K' : ℕ → ℝ)
    (q : ℕ) (hq : IsClockCutOrder q) (hrank : clockMaxRank q ≤ rankMax)
    (hδ : δ ≤ 1e-8) (hc₀ : 0 < c₀) (hc₀₁ : c₀ ≤ 1)
    (Bbar : ℝ) (hBbar : 1 < Bbar) :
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
        flowTime L β ∈ Set.Icc (entryS0 L) T → flowB L β ≤ M / 2 := by
  have _ := h_continuation_closed_interval_at_possible_first_exit
  have _ := h_continuation_entry_history_and_strict_start
  have _ := h_continuation_finite_catalogue_choice_order
  obtain ⟨τe₀, hτe₀, H⟩ := h_clock_stopped_constant_B_improvement δ c₀ Ce Cboundary Cb CopAbs ε ς
    W P wide rankMax K K' q hq hrank hδ hc₀ hc₀₁ Bbar (by linarith)
  refine ⟨τe₀, hτe₀, fun τ hτ hτle γ ce Cfixed hγ hce hCf h r N Klook profileOrder Cσ Cop Cprofile
    Cmark Cform CI Cweak radius₁ a₁ radius₂ a₂ cut Ccut Cpair Ctail Cpiv Csrc Crow Csplit Cenv Chs
    hpo => ?_⟩
  intro M a ha ha1
  obtain ⟨m₀, hm₀, H1⟩ := H τ hτ hτle γ ce Cfixed hγ hce hCf h r N Klook profileOrder Cσ Cop
    Cprofile Cmark Cform CI Cweak radius₁ a₁ radius₂ a₂ cut Ccut Cpair Ctail Cpiv Csrc Crow Csplit
    Cenv Chs hpo a ha ha1
  refine ⟨m₀, hm₀, fun mBase hmB => ?_⟩
  obtain ⟨L₀, hL₀, H2⟩ := H1 mBase hmB
  refine ⟨L₀, hL₀, fun L hL T hE hC hB β hβ hT => ?_⟩
  have hmax : max 2 (4 * Bbar) = 4 * Bbar := max_eq_right (by linarith)
  have h3 := H2 L hL T
  simp only [hmax] at h3
  exact h3 hE hC hB β hβ hT.1 hT.2

end Z6

end
