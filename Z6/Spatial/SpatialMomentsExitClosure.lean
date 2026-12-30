module

public import Mathlib
public import Z6.Combinatorics.PivotalMonotone
public import Z6.Defs.Frontier
public import Z6.Defs.Sec3
public import Z6.External.Russo
public import Z6.Foundations.EntryParameters
public import Z6.Foundations.RootedLaw
public import Z6.Defs.Entry
import Z6.Spatial.ConditionalSecondHighDerivativeAux
import Z6.Proofs.LargeContactLowFrequencyCap
import Z6.Evolution.StoppedLowNormalizedVolumeMomentsAux
import Z6.Spatial.SpatialMomentsExitClosureAux

/-! # Spatial moments at the first exit -/

public section

open MeasureTheory UnitAddTorus Filter Set
open scoped NNReal ENNReal Topology ComplexConjugate

namespace Z6

open Auxiliary60 (Site pairEval pairLift)
open Auxiliary101

set_option linter.unusedVariables false in
/-- Conditional first-exit closure for the uniform spatial moments.
base:spatial-moments -/
theorem spatial_moments_exit_closure_of_inputs
    (h_spatial_moments_pure_delayed : ∀ (N : ℕ) (hN : 2 ≤ N)
    (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (hc₀ : 0 < c₀) (hc₀1 : c₀ ≤ 1),
    ∃ C : ℝ, ∀ ε : ℝ, 0 < ε → ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → ∀ T : ℝ,
      EntryHistory L δ M c₀ K K' T →
      ∀ βt : ℝ≥0, (βt : ℝ≥0∞) < criticalIntensity L → entryS0 L ≤ flowTime L βt →
        flowTime L βt ≤ T →
      ∀ βs : ℝ≥0, flowTime L βs = flowTime L βt - 2 * Real.log (1 / flowLambda L βt) →
        (rootBracket L βs (fun ω A =>
            ∑' B : {B : Set (Fin 6 → ℤ) // B ∈ clusters ω ∧ B ≠ A},
              (A.encard : ℝ≥0∞) * ((B : Set (Fin 6 → ℤ)).encard : ℝ≥0∞) * mergeRate L A B *
                finLift (fun A' : Finset (Fin 6 → ℤ) => finLift (fun B' : Finset (Fin 6 → ℤ) =>
                  seedSpatialMoment L βs βt (2 * N) A' * seedSpatialMoment L βs βt 0 B' +
              seedSpatialMoment L βs βt 0 A' * seedSpatialMoment L βs βt (2 * N) B') (B : Set (Fin 6 → ℤ))) A) /
          ENNReal.ofReal (flowG L βs * chiReal L βs ^ 2)) ≤
          ENNReal.ofReal (2 * (1 + ε) * twoPointMoment L βt (2 * N) + C * twoPointMoment L βs (2 * N) / flowG L βs ^ 3) ∧
        (rootBracket L βs (fun ω A =>
            ∑' B : {B : Set (Fin 6 → ℤ) // B ∈ clusters ω ∧ B ≠ A},
              (A.encard : ℝ≥0∞) * ((B : Set (Fin 6 → ℤ)).encard : ℝ≥0∞) * mergeRate L A B *
                finLift (fun A' : Finset (Fin 6 → ℤ) => finLift (fun B' : Finset (Fin 6 → ℤ) =>
                  seedSpatialMoment L βs βt 0 A' * seedSpatialMoment L βs βt 0 B' *
                (((A'.card : ℝ≥0∞) * (B'.card : ℝ≥0∞))⁻¹ *
                ∑ u ∈ A', ∑ u' ∈ B', ENNReal.ofReal (‖latticeEuclid (u - u')‖ ^ (2 * N)))) (B : Set (Fin 6 → ℤ))) A) /
          ENNReal.ofReal (flowG L βs * chiReal L βs ^ 2)) ≤
          ENNReal.ofReal (C * twoPointMoment L βs (2 * N) / flowG L βs ^ 3) ∧
        twoPointMoment L βs (2 * N) / flowG L βs ^ 3 ≤ C * flowLambda L βt ^ N * corrLength L βt ^ (2 * N))
    (h_seed_moment_log_convexity : ∀ (N : ℕ) (hN : 2 ≤ N) (ε : ℝ) (hε : 0 < ε)
    (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (hc₀ : 0 < c₀) (hc₀1 : c₀ ≤ 1),
    (∃ C : ℝ, ∀ (L : ℕ) (βs βt : ℝ≥0), βs ≤ βt → (βt : ℝ≥0∞) < criticalIntensity L →
      ∀ A B : Finset (Fin 6 → ℤ), seedRadialMoment L βs βt 2 A ≤ 2 → seedRadialMoment L βs βt 2 B ≤ 2 →
      ∀ j : ℕ, 1 ≤ j → j < N →
        seedRadialMoment L βs βt (2 * j) A * seedRadialMoment L βs βt (2 * N - 2 * j) B ≤
            4 * seedRadialMoment L βs βt (2 * N) A ^ (((j : ℝ) - 1) / ((N : ℝ) - 1)) *
              seedRadialMoment L βs βt (2 * N) B ^ (((N : ℝ) - j - 1) / ((N : ℝ) - 1)) ∧
          4 * seedRadialMoment L βs βt (2 * N) A ^ (((j : ℝ) - 1) / ((N : ℝ) - 1)) *
              seedRadialMoment L βs βt (2 * N) B ^ (((N : ℝ) - j - 1) / ((N : ℝ) - 1)) ≤
            ENNReal.ofReal ε * (seedRadialMoment L βs βt (2 * N) A + seedRadialMoment L βs βt (2 * N) B) +
              ENNReal.ofReal C) ∧
    ∃ C : ℝ, ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → ∀ T : ℝ,
      EntryHistory L δ M c₀ K K' T →
      ∀ βt : ℝ≥0, (βt : ℝ≥0∞) < criticalIntensity L → entryS0 L ≤ flowTime L βt →
        flowTime L βt ≤ T →
      ∀ βs : ℝ≥0, flowTime L βs = flowTime L βt - 2 * Real.log (1 / flowLambda L βt) →
        (rootBracket L βs (fun ω A =>
            ∑' B : {B : Set (Fin 6 → ℤ) // B ∈ clusters ω ∧ B ≠ A},
              (A.encard : ℝ≥0∞) * ((B : Set (Fin 6 → ℤ)).encard : ℝ≥0∞) * mergeRate L A B *
                finLift (fun A' : Finset (Fin 6 → ℤ) => finLift (fun B' : Finset (Fin 6 → ℤ) =>
                  seedSpatialMoment L βs βt (2 * N) A') (B : Set (Fin 6 → ℤ))) A) /
          ENNReal.ofReal (flowG L βs * chiReal L βs ^ 2)) ≤
          ENNReal.ofReal (twoPointMoment L βt (2 * N) + C * (Real.sqrt (flowLambda L βt) / flowG L βs * twoPointMoment L βt (2 * N) +
            twoPointMoment L βs (2 * N) / flowG L βs ^ 2)))
    (h_spatial_moments_bad_event_mixed : ∀ (N : ℕ) (hN : 12 ≤ N)
    (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (hc₀ : 0 < c₀) (hc₀1 : c₀ ≤ 1),
    ∀ H : ℝ, 1 ≤ H → ∃ CH : ℝ, ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → ∀ T : ℝ,
      EntryHistory L δ M c₀ K K' T →
      ∀ βt : ℝ≥0, (βt : ℝ≥0∞) < criticalIntensity L → entryS0 L ≤ flowTime L βt →
        flowTime L βt ≤ T →
      ∀ βs : ℝ≥0, flowTime L βs = flowTime L βt - 2 * Real.log (1 / flowLambda L βt) →
      twoPointMoment L βt (2 * N) ≤ H * corrLength L βt ^ (2 * N) →
        ∑ j ∈ Finset.Icc 1 (N - 1),
          (rootBracket L βs (fun ω A =>
              ∑' B : {B : Set (Fin 6 → ℤ) // B ∈ clusters ω ∧ B ≠ A},
                (A.encard : ℝ≥0∞) * ((B : Set (Fin 6 → ℤ)).encard : ℝ≥0∞) * mergeRate L A B *
                  finLift (fun A' : Finset (Fin 6 → ℤ) => finLift (fun B' : Finset (Fin 6 → ℤ) =>
                    if ¬(seedRadialMoment L βs βt 2 A' ≤ 2 ∧ seedRadialMoment L βs βt 2 B' ≤ 2) then
                seedSpatialMoment L βs βt (2 * j) A' * seedSpatialMoment L βs βt (2 * N - 2 * j) B' else 0) (B : Set (Fin 6 → ℤ))) A) /
            ENNReal.ofReal (flowG L βs * chiReal L βs ^ 2)) ≤
          ENNReal.ofReal (CH * flowLambda L βt ^ (3 / 5 : ℝ) * corrLength L βt ^ (2 * N) / flowG L βs ^ 2 +
            CH * flowLambda L βt * corrLength L βt ^ (2 * N)))
    (h_spatial_moment_flow : ∀ (L : ℕ) (hL : 1 ≤ L) (β : ℝ≥0) (hβ0 : 0 < β)
    (hβ : (β : ℝ≥0∞) < criticalIntensity L) (p : ℕ),
    Summable (fun z => ‖latticeEuclid z‖ ^ p * normalizedTwoPoint L β z) ∧
    Summable (fun z => ‖latticeEuclid z‖ ^ p * sigmaLaw L β z) ∧
    DifferentiableAt ℝ (fun b : ℝ => twoPointMoment L b.toNNReal p) β ∧
    timeDeriv L (fun b : ℝ => twoPointMoment L b.toNNReal p) β + twoPointMoment L β p =
      sigmaMoment L β p ∧
    twoPointMoment L β 2 = xiSqReal L β ∧
    sigmaMoment L β 2 = (2 + uRate L β) * xiSqReal L β ∧
    (spatialSecondMoment L β).toReal = chiReal L β * twoPointMoment L β 2)
    (h_stopped_scale_window : ∀
    (W a : ℝ) (hW : 0 ≤ W) (ha : 0 < a)
    (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (hc₀ : 0 < c₀) (hc₀1 : c₀ ≤ 1),
  ∃ c > (0 : ℝ), ∃ Ct > (0 : ℝ), ∃ Cw > (0 : ℝ), ∃ Ca > (0 : ℝ), ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → ∀ T : ℝ,
    EntryHistory L δ M c₀ K K' T →
    (∀ β₀ : ℝ≥0, (β₀ : ℝ≥0∞) < criticalIntensity L →
      flowTime L β₀ = entryS0 L →
      ∀ βt : ℝ≥0, (βt : ℝ≥0∞) < criticalIntensity L →
        entryS0 L ≤ flowTime L βt → flowTime L βt ≤ T →
        (let Δ := flowTime L βt - entryS0 L
        let lambda₀ := flowLambda L β₀
        let lambdaT := flowLambda L βt
        lambda₀⁻¹ + (21 / 2 - δ) * Δ ≤ lambdaT⁻¹ ∧ lambdaT⁻¹ ≤ lambda₀⁻¹ + (21 / 2 + δ) * Δ) ∧
        (let θ₀ := (3 + δ) / (21 / 2 - δ)
        θ₀ < 0.287 ∧
        flowG L β₀ * (flowLambda L βt / flowLambda L β₀) ^ θ₀ ≤ flowG L βt ∧
        c * flowLambda L βt ^ (0.287 : ℝ) ≤ flowG L βt)) ∧
    (∀ βt : ℝ≥0, (βt : ℝ≥0∞) < criticalIntensity L →
      entryS0 L ≤ flowTime L βt → flowTime L βt ≤ T →
      |uRate L βt / flowLambda L βt + 1 / 2| ≤ δ ∧
      |gRate L βt| + |vRate L βt| + |uRate L βt| ≤ 10 * flowLambda L βt ∧
      (∀ βs : ℝ≥0, βs ≤ βt → entryS0 L ≤ flowTime L βs →
        flowG L βt ≤ flowG L βs ∧ flowV L βt ≤ flowV L βs ∧
        flowS L βt ≤ flowS L βs ∧ flowLambda L βt ≤ flowLambda L βs) ∧
      (∀ βs : ℝ≥0, βs ≤ βt →
        flowTime L βt - flowTime L βs ≤ W * Real.log (1 / flowLambda L βt) →
        let d := flowLambda L βt
        let ε := Cw * d * Real.log (1 / d)
        let h := flowTime L βt - flowTime L βs
        flowLambda L βs ≤ 2 * d ∧
        |flowG L βs / flowG L βt - 1| ≤ ε ∧
        |xiSqReal L βs / (xiSqReal L βt * Real.exp (-h)) - 1| ≤ ε ∧
        |zetaReal L βs / (zetaReal L βt * Real.exp (-2 * h)) - 1| ≤ ε) ∧
      (∃ βs : ℝ≥0, βs ≤ βt ∧ entryS0 L / 2 ≤ flowTime L βs ∧
        flowTime L βs = flowTime L βt - W * Real.log (1 / flowLambda L βt))) ∧
    ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
      entryS0 L / 2 ≤ flowTime L β → flowTime L β ≤ T →
      1 / 2 ≤ (β : ℝ) ∧ (β : ℝ) ≤ 2 ∧ flowTime L β ≤ Ct / flowLambda L β ∧
      c * flowLambda L β ^ (0.287 : ℝ) ≤ flowG L β ∧
      (β : ℝ) ^ 2 * flowG L β ^ 2 ≤ flowV L β ∧
      (let Site := Fin 6 → ℤ
      let G := flowG L β
      let χ := chiReal L β
      let p₂ := (lossP L β).toReal / (G ^ 2 * χ ^ 3)
      let E := rootBracket L β (fun ω A =>
        ∑' C : {C : Set Site // C ∈ clusters ω ∧ C ≠ A},
          (A.encard : ℝ≥0∞) * ((C : Set Site).encard : ℝ≥0∞) * mergeRate L A C *
            (mergeRate L A C / ENNReal.ofReal (G * χ))) / ENNReal.ofReal (G * χ ^ 2)
      lossP L β < ⊤ ∧ E < ⊤ ∧ p₂ = E.toReal ∧
      p₂ ≤ 6 * flowLambda L β ∧ lossQ L β / (G ^ 2 * χ ^ 3) ≤ 3 * flowLambda L β) ∧
      (let aβ := entryJ L / (Real.exp ((β : ℝ) * entryJ L) - 1)
      let nχ := flowG L β * chiReal L β / aβ
      nχ⁻¹ + ((rangeCount L : ℝ) * flowG L β * chiReal L β)⁻¹ ≤ Ca * flowLambda L β ^ a))
    (h_spatial_moments_stopping_setup : ∀ (L : ℕ) (β : ℝ≥0)
    (hβ : (β : ℝ≥0∞) < criticalIntensity L) (N : ℕ) (hN : 1 ≤ N) (H : ℝ) (hH : 1 ≤ H)
    (hY : twoPointMoment L β (2 * N) ≤ H * corrLength L β ^ (2 * N)),
    (∀ j : ℕ, j ≤ N →
      twoPointMoment L β (2 * j) ≤ H ^ ((j : ℝ) / N) * corrLength L β ^ (2 * j)) ∧
    (12 ≤ N → twoPointMoment L β 24 ≤ H * corrLength L β ^ 24))
    (h_crude_spatial_three_term : ∀ (n : ℕ) (hn : 2 ≤ n) (α : ℝ) (hα : 0 < α)
    (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (hc₀ : 0 < c₀) (hc₀1 : c₀ ≤ 1),
    ∃ Cα : ℝ,
    ∃ C : ℝ, ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → ∀ T : ℝ,
      EntryHistory L δ M c₀ K K' T →
      ∀ βs βt : ℝ≥0, βs < βt → (βt : ℝ≥0∞) < criticalIntensity L →
        entryS0 L / 2 ≤ flowTime L βs → entryS0 L ≤ flowTime L βt → flowTime L βt ≤ T →
        ENNReal.ofReal (sigmaMoment L βt (2 * n)) ≤
            ENNReal.ofReal (flowG L βs / flowG L βt) *
            (rootBracket L βs (fun ω A =>
                ∑' B : {B : Set (Fin 6 → ℤ) // B ∈ clusters ω ∧ B ≠ A},
                  (A.encard : ℝ≥0∞) * ((B : Set (Fin 6 → ℤ)).encard : ℝ≥0∞) * mergeRate L A B *
                    finLift (fun A' : Finset (Fin 6 → ℤ) => finLift (fun B' : Finset (Fin 6 → ℤ) =>
                      (1 + ENNReal.ofReal α) *
              (seedSpatialMoment L βs βt (2 * n) A' * seedSpatialMoment L βs βt 0 B' +
                seedSpatialMoment L βs βt 0 A' * seedSpatialMoment L βs βt (2 * n) B') +
            ENNReal.ofReal Cα *
              (seedSpatialMoment L βs βt 0 A' * seedSpatialMoment L βs βt 0 B' *
                (((A'.card : ℝ≥0∞) * (B'.card : ℝ≥0∞))⁻¹ *
                ∑ u ∈ A', ∑ u' ∈ B', ENNReal.ofReal (‖latticeEuclid (u - u')‖ ^ (2 * n))) +
              ∑ k ∈ Finset.Icc 1 (n - 1),
                seedSpatialMoment L βs βt (2 * k) A' * seedSpatialMoment L βs βt (2 * n - 2 * k) B')) (B : Set (Fin 6 → ℤ))) A) /
              ENNReal.ofReal (flowG L βs * chiReal L βs ^ 2)) ∧
          (rootBracket L βs (fun ω A =>
              ∑' B : {B : Set (Fin 6 → ℤ) // B ∈ clusters ω ∧ B ≠ A},
                (A.encard : ℝ≥0∞) * ((B : Set (Fin 6 → ℤ)).encard : ℝ≥0∞) * mergeRate L A B *
                  finLift (fun A' : Finset (Fin 6 → ℤ) => finLift (fun B' : Finset (Fin 6 → ℤ) =>
                    seedSpatialMoment L βs βt 0 A' * seedSpatialMoment L βs βt 0 B' *
                (((A'.card : ℝ≥0∞) * (B'.card : ℝ≥0∞))⁻¹ *
                ∑ u ∈ A', ∑ u' ∈ B', ENNReal.ofReal (‖latticeEuclid (u - u')‖ ^ (2 * n)))) (B : Set (Fin 6 → ℤ))) A) /
            ENNReal.ofReal (flowG L βs * chiReal L βs ^ 2)) ≤
            ENNReal.ofReal (C * twoPointMoment L βs (2 * n) / flowG L βs ^ 3))
    (N : ℕ) (hN : 12 ≤ N)
    (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (hc₀ : 0 < c₀) (hc₀1 : c₀ ≤ 1) :
    ∃ CN : ℝ, ∀ H : ℝ, 4 * CN < H → 2 * K N < H → ∃ C : ℝ, ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → ∀ T : ℝ,
      EntryHistory L δ M c₀ K K' T →
      (∀ βt : ℝ≥0, (βt : ℝ≥0∞) < criticalIntensity L → entryS0 L ≤ flowTime L βt →
          flowTime L βt ≤ T →
        twoPointMoment L βt (2 * N) ≤ H * corrLength L βt ^ (2 * N) →
          sigmaMoment L βt (2 * N) ≤
            19 / 8 * twoPointMoment L βt (2 * N) + CN * corrLength L βt ^ (2 * N)) ∧
      (∀ βt : ℝ≥0, (βt : ℝ≥0∞) < criticalIntensity L → entryS0 L ≤ flowTime L βt →
          flowTime L βt ≤ T →
        twoPointMoment L βt (2 * N) < H * corrLength L βt ^ (2 * N)) ∧
      ∀ n : ℕ, 1 ≤ n → n ≤ N →
      ∀ βt : ℝ≥0, (βt : ℝ≥0∞) < criticalIntensity L → entryS0 L ≤ flowTime L βt →
          flowTime L βt ≤ T →
        twoPointMoment L βt (2 * n) + sigmaMoment L βt (2 * n) ≤
          C * corrLength L βt ^ (2 * n) := by
  classical
  -- Choose the mixed-term coefficient before the stopping level.
  have hN₂ : 2 ≤ N := by omega
  have hN₁ : 1 ≤ N := by omega
  obtain ⟨Cα, _, Lthree, three⟩ :=
    h_crude_spatial_three_term N hN₂ (1 / 32) (by norm_num) δ M c₀ K K' hc₀ hc₀1
  let A := |Cα|
  let q := (64 * ((N : ℝ) + 1) * (A + 1))⁻¹
  have hA : 0 ≤ A := abs_nonneg _
  have hq : 0 < q := by dsimp only [q]; positivity
  have hAq : A * (N : ℝ) * q ≤ 1 / 64 := by
    dsimp only [q]
    rw [← div_eq_mul_inv, div_le_iff₀ (by positivity)]
    nlinarith
  obtain ⟨P₀, pure⟩ := h_spatial_moments_pure_delayed N hN₂ δ M c₀ K K' hc₀ hc₀1
  obtain ⟨Lpure, pure⟩ := pure (1 / 64) (by norm_num)
  obtain ⟨⟨D₀, good⟩, B₀, Lone, one⟩ :=
    h_seed_moment_log_convexity N hN₂ q hq δ M c₀ K K' hc₀ hc₀1
  obtain ⟨c, hc, Ct, hCt, Cw, _, _, _, Lwindow, window⟩ :=
    h_stopped_scale_window 2 1 (by norm_num) zero_lt_one δ M c₀ K K' hc₀ hc₀1
  let P := |P₀|
  let B := |B₀|
  let D := |D₀|
  have hP : 0 ≤ P := abs_nonneg _
  have hB : 0 ≤ B := abs_nonneg _
  have hD : 0 ≤ D := abs_nonneg _
  let Dtotal := (33 / 32) * P ^ 2 + A * (P ^ 2 + N * (4 * q * B * P + D) + 1)
  have hDtotal : 0 ≤ Dtotal := by dsimp only [Dtotal]; positivity
  let CN := 1 + (33 / 32) * Dtotal
  have hCN : 1 ≤ CN := by dsimp only [CN]; linarith
  refine ⟨CN, ?_⟩
  intro H hHC hHK
  have hH : 1 ≤ H := by linarith
  obtain ⟨CH, Lbad, bad⟩ := h_spatial_moments_bad_event_mixed N hN δ M c₀ K K' hc₀ hc₀1 H hH
  let g := c / 2
  have hg : 0 < g := half_pos hc
  obtain ⟨η, hη, small⟩ := window_threshold (Cw := Cw) (CH := CH) hg hB
  obtain ⟨Llarge, large⟩ := Auxiliary2967.eventually_entry_large (Ct / η)
  refine ⟨H + (3 + (19 / 8 * H + CN)), 1 + Lthree + Lpure + Lone + Lwindow + Lbad + Llarge, ?_⟩
  intro L hL T history
  have hL₁ : 1 ≤ L := by omega
  obtain ⟨_, win, data⟩ := window L (by omega) T history
  have hlarge := large L (by omega)
  have hhalf : 0 < entryS0 L / 2 := (div_pos hCt hη).trans_le hlarge
  have atTime (t : ℝ≥0) (ht : (t : ℝ≥0∞) < criticalIntensity L)
      (ht₀ : entryS0 L ≤ flowTime L t) (htT : flowTime L t ≤ T) :
      1 / 2 ≤ (t : ℝ) ∧ 0 < flowLambda L t ∧
        flowLambda L t ≤ η ∧ 0 < flowG L t ∧ |uRate L t| ≤ 1 / 2 := by
    have hthalf : entryS0 L / 2 ≤ flowTime L t := by linarith
    obtain ⟨hb, _, htmax, hGt, _⟩ := data t ht hthalf htT
    have hd := flowLambda_pos hL₁ (by linarith : 0 < (t : ℝ)) (by simpa using ht)
    have hdη : flowLambda L t ≤ η := (mul_le_mul_iff_right₀ (div_pos hCt hη)).mp (by
      rw [div_mul_cancel₀ _ hη.ne']
      exact (le_div_iff₀ hd).mp ((hlarge.trans hthalf).trans htmax))
    have hds := (small _ hd hdη).1
    have hu := (win t ht ht₀ htT).2.1
    exact ⟨hb, hd, hdη, (mul_pos hc (Real.rpow_pos_of_pos hd _)).trans_le hGt,
      by linarith [abs_nonneg (gRate L t), abs_nonneg (vRate L t)]⟩
  -- At the logarithmic window, keep the pure terms and absorb the small errors.
  have birth (t : ℝ≥0) (ht : (t : ℝ≥0∞) < criticalIntensity L)
      (ht₀ : entryS0 L ≤ flowTime L t) (htT : flowTime L t ≤ T)
      (hstop : twoPointMoment L t (2 * N) ≤ H * corrLength L t ^ (2 * N)) :
      sigmaMoment L t (2 * N) ≤ 19 / 8 * twoPointMoment L t (2 * N) +
        CN * corrLength L t ^ (2 * N) := by
    obtain ⟨htβ, hd, hdη, hGt, _⟩ := atTime t ht ht₀ htT
    obtain ⟨hdsmall, herr, hsqrt, hbadsmall⟩ := small _ hd hdη
    have hd₁ : flowLambda L t < 1 := hdsmall.trans_lt (by norm_num)
    have hlog : 0 < Real.log (1 / flowLambda L t) :=
      Real.log_pos ((lt_div_iff₀ hd).2 (by simpa using hd₁))
    obtain ⟨_, _, _, compare, s, hst, hshalf, htime⟩ := win t ht ht₀ htT
    have hst' : s < t := lt_of_le_of_ne hst (fun e => by rw [e] at htime; linarith)
    have hs : (s : ℝ≥0∞) < criticalIntensity L := (ENNReal.coe_le_coe.mpr hst).trans_lt ht
    have hsT : flowTime L s ≤ T := by linarith
    have hsdata := data s hs hshalf hsT
    have hh := compare s hst (show flowTime L t - flowTime L s ≤ _ by linarith)
    let d := flowLambda L t
    let G := flowG L s
    let m := twoPointMoment L t (2 * N)
    let ms := twoPointMoment L s (2 * N)
    let X := corrLength L t ^ (2 * N)
    have hξ := Auxiliary92.corrLength_pos hL₁ (by linarith : 0 < (t : ℝ)) ht
    have hX : 0 ≤ X := pow_nonneg hξ.le _
    have hm : 0 ≤ m := moment_nonneg L t _
    have hms : 0 ≤ ms := moment_nonneg L s _
    have hGlow : g * d ^ (0.287 : ℝ) ≤ G := by
      have hrat := (abs_le.mp (hh.2.1.trans herr)).1
      have hlo : 1 / 2 ≤ G / flowG L t := by dsimp only [G]; linarith
      have hGt' := (data t ht (by linarith) htT).2.2.2.1
      have h := (le_div_iff₀ hGt).mp hlo
      dsimp only [g, d, G]
      linarith
    have hG : 0 < G := (mul_pos hg (Real.rpow_pos_of_pos hd _)).trans_le hGlow
    have hG₂ : G ≤ 2 := Auxiliary92.window_G_upper hs hsdata.1 hsdata.2.2.2.2.1
    have hratio : G / flowG L t ≤ 33 / 32 := by
      have hrat := (abs_le.mp (hh.2.1.trans herr)).2
      dsimp only [G]
      linarith
    have hsqrtG : B * (Real.sqrt d / G) ≤ 1 := sqrt_ratio_bound hd hg hB hGlow hsqrt
    obtain ⟨hpure, hdelay, hmsd⟩ := pure L (by omega) T history t ht ht₀ htT s htime
    have hmsX : ms / G ^ 3 ≤ P * X := by
      refine hmsd.trans ?_
      calc
        P₀ * d ^ N * X ≤ P * d ^ N * X := by gcongr; exact le_abs_self _
        _ ≤ P * 1 * X := by gcongr; exact pow_le_one₀ hd.le hd₁.le
        _ = _ := by rw [mul_one]
    have hms₂ : ms / G ^ 2 ≤ 2 * P * X := by
      calc
        _ = G * (ms / G ^ 3) := by field_simp
        _ ≤ 2 * (P * X) := by gcongr
        _ = _ := by ring
    have hdelX : P₀ * ms / G ^ 3 ≤ P ^ 2 * X := by
      rw [mul_div_assoc, sq, mul_assoc]
      exact mul_le_mul (le_abs_self _) hmsX (by positivity) hP
    let E := 2 * m + 2 * B * P * X
    have hE : 0 ≤ E := by dsimp only [E]; positivity
    have hone := one L (by omega) T history t ht ht₀ htT s htime
    have hend : pairEval L s (pairLift (fun F _ => seedSpatialMoment L s t (2 * N) F)) ≤
        ENNReal.ofReal E := by
      refine hone.trans (ENNReal.ofReal_le_ofReal ?_)
      change m + B₀ * (Real.sqrt d / G * m + ms / G ^ 2) ≤ E
      calc
        _ ≤ m + B * (Real.sqrt d / G * m + ms / G ^ 2) := by
          gcongr
          exact le_abs_self _
        _ = (1 + B * (Real.sqrt d / G)) * m + B * (ms / G ^ 2) := by ring
        _ ≤ 2 * m + B * (2 * P * X) :=
          add_le_add (mul_le_mul_of_nonneg_right (by linarith only [hsqrtG]) hm)
            (mul_le_mul_of_nonneg_left hms₂ hB)
        _ = E := by dsimp only [E]; ring
    have hbad := bad L (by omega) T history t ht ht₀ htT s htime hstop
    have hbscale := bad_window_bound hd hg hX hGlow hbadsmall
    have hmix := mixed_pair_bound (N := N) (D := D) (Bnd := X) hL₁ hs hξ hq.le hD hE hX
      (fun F F' hF hF' j hj hjN => by
        obtain ⟨ha, hb⟩ := good L s t hst ht F F' hF hF' j hj hjN
        exact ha.trans (hb.trans (by gcongr; exact le_abs_self _))) hend
      (hbad.trans (ENNReal.ofReal_le_ofReal hbscale))
    let F := seedSpatialMoment L s t
    let Pure (U V : Finset Site) := F (2 * N) U * F 0 V + F 0 U * F (2 * N) V
    let Delayed (U V : Finset Site) := F 0 U * F 0 V *
      (((U.card : ℝ≥0∞) * (V.card : ℝ≥0∞))⁻¹ *
        ∑ u ∈ U, ∑ v ∈ V, ENNReal.ofReal (‖latticeEuclid (u - v)‖ ^ (2 * N)))
    let Mixed (U V : Finset Site) := ∑ j ∈ Finset.Icc 1 (N - 1), F (2 * j) U * F (2 * N - 2 * j) V
    have hthree := (three L (by omega) T history s t hst' ht hshalf ht₀ htT).1
    change ENNReal.ofReal (sigmaMoment L t (2 * N)) ≤ ENNReal.ofReal (G / flowG L t) *
      pairEval L s (pairLift (fun U V => (1 + ENNReal.ofReal (1 / 32)) * Pure U V +
        ENNReal.ofReal Cα * (Delayed U V + Mixed U V))) at hthree
    rw [pairLift_add hs, pairLift_mul (by simp), pairLift_mul ENNReal.ofReal_ne_top,
      pairLift_add hs Delayed Mixed] at hthree
    have hpur : pairEval L s (pairLift Pure) ≤ ENNReal.ofReal (65 / 32 * m + P ^ 2 * X) := by
      refine hpure.trans (ENNReal.ofReal_le_ofReal ?_)
      dsimp only [m, ms, G] at hdelX ⊢
      linarith
    have hdel : pairEval L s (pairLift Delayed) ≤ ENNReal.ofReal (P ^ 2 * X) :=
      hdelay.trans (ENNReal.ofReal_le_ofReal hdelX)
    have halpha : 1 + ENNReal.ofReal (1 / 32) = ENNReal.ofReal (33 / 32) := by
      rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_add zero_le_one (by norm_num)]
      norm_num
    rw [halpha] at hthree
    have hthree' := hthree.trans (mul_le_mul' le_rfl (add_le_add le_rfl
      (mul_le_mul' (ENNReal.ofReal_le_ofReal (le_abs_self Cα)) le_rfl)))
    exact birth_from_pair_bounds hm hX hP hA hB hD hq.le hAq hratio hpur hdel hmix hthree'
  have hHpos : 0 < H := zero_lt_one.trans_le hH
  have xi_power (t : ℝ≥0) : corrLength L t ^ (2 * N) = xiSqReal L t ^ N := by
    rw [pow_mul, corrLength_sq]
  have xiDeriv (t : ℝ≥0) (ht : (t : ℝ≥0∞) < criticalIntensity L) (htβ : 0 < (t : ℝ))
      (hGt : 0 < flowG L t) :
      HasDerivAt (xiSqReal L) ((1 + uRate L t) * xiSqReal L t * (flowG L t * chiReal L t)) t := by
    have obs := h_spatial_moment_flow L hL₁ t (NNReal.coe_pos.mp htβ) ht 2
    have hd := moment_derivative htβ ht hGt obs.2.2.1 obs.2.2.2.1
    rw [obs.2.2.2.2.1, obs.2.2.2.2.2.1, show (2 + uRate L t) * xiSqReal L t - xiSqReal L t =
      (1 + uRate L t) * xiSqReal L t by ring] at hd
    apply hd.congr_of_eventuallyEq
    have ht' : ENNReal.ofReal (t : ℝ) < criticalIntensity L := by simpa using ht
    have he := (ENNReal.continuous_ofReal.continuousAt (x := (t : ℝ))).eventually_lt
      continuousAt_const ht'
    filter_upwards [Ioi_mem_nhds htβ, he] with x hx hx'
    have eq := (h_spatial_moment_flow L hL₁ x.toNNReal (Real.toNNReal_pos.mpr hx) hx' 2).2.2.2.2.1
    rw [Real.coe_toNNReal _ hx.le] at eq
    exact eq.symm
  -- The barrier at H / 2 lies below the stopping level and strictly above the entry bound.
  have exit (t : ℝ≥0) (ht : (t : ℝ≥0∞) < criticalIntensity L)
      (ht₀ : entryS0 L ≤ flowTime L t) (htT : flowTime L t ≤ T) :
      twoPointMoment L t (2 * N) < H * corrLength L t ^ (2 * N) := by
    obtain ⟨a, haβ, hat, ha₀⟩ := entry_intensity hL₁ ht (atTime t ht ht₀ htT).1 ht₀
    have ha : (a : ℝ≥0∞) < criticalIntensity L := (ENNReal.coe_le_coe.mpr hat).trans_lt ht
    let I := Icc (a : ℝ) (t : ℝ)
    have state (x : ℝ) (hx : x ∈ I) :
        0 < x ∧ (x.toNNReal : ℝ≥0∞) < criticalIntensity L ∧
          entryS0 L ≤ flowTime L x ∧ flowTime L x ≤ T := by
      have hxβ : 0 < x := (by norm_num : (0 : ℝ) < 1 / 2).trans_le (haβ.trans hx.1)
      have hax : a ≤ x.toNNReal := by
        rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ hxβ.le]
        exact hx.1
      have hxt : x.toNNReal ≤ t := by
        rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ hxβ.le]
        exact hx.2
      have hxs := (ENNReal.coe_le_coe.mpr hxt).trans_lt ht
      have hleft : entryS0 L ≤ flowTime L x.toNNReal := by
        rw [← ha₀]
        exact Auxiliary269.time_mono hax (susceptibility_lt_top hxs).ne
      have hright := (Auxiliary269.time_mono hxt (susceptibility_lt_top ht).ne).trans htT
      exact ⟨hxβ, hxs, by simpa only [Real.coe_toNNReal _ hxβ.le] using hleft,
        by simpa only [Real.coe_toNNReal _ hxβ.le] using hright⟩
    let f (x : ℝ) := twoPointMoment L x.toNNReal (2 * N)
    let barrier (x : ℝ) := H / 2 * xiSqReal L x ^ N
    let f' (x : ℝ) := (sigmaMoment L x (2 * N) - f x) * (flowG L x * chiReal L x)
    let bar' (x : ℝ) := (H / 2) * ((N : ℝ) * xiSqReal L x ^ (N - 1) *
      ((1 + uRate L x) * xiSqReal L x * (flowG L x * chiReal L x)))
    have derivs (x : ℝ) (hx : x ∈ I) : HasDerivAt f (f' x) x ∧ HasDerivAt barrier (bar' x) x := by
      obtain ⟨hxp, hb, hx₀, hxT⟩ := state x hx
      let b := x.toNNReal
      have hbx : (b : ℝ) = x := Real.coe_toNNReal _ hxp.le
      have hbp : 0 < (b : ℝ) := by simpa only [hbx] using hxp
      have hG := (atTime b hb (by simpa only [hbx] using hx₀) (by simpa only [hbx] using hxT)).2.2.2.1
      have obs := h_spatial_moment_flow L hL₁ b (NNReal.coe_pos.mp hbp) hb (2 * N)
      have hf := moment_derivative hbp hb hG obs.2.2.1 obs.2.2.2.1
      have hbar := ((xiDeriv b hb hbp hG).pow N).const_mul (H / 2)
      exact ⟨by simpa only [f, f', hbx] using hf, by simpa only [barrier, bar', Pi.pow_apply, hbx] using hbar⟩
    have hinit : f a ≤ barrier a := by
      have he := (history.2 a ha (by rw [ha₀]; linarith) ha₀.le).2.2.2.2.2.2.1 N
      simpa only [f, barrier, Real.toNNReal_coe, xi_power] using he.trans
        (mul_le_mul_of_nonneg_right (by linarith only [hHK] : K N ≤ H / 2) (pow_nonneg
          (corrLength_nonneg L a) (2 * N)))
    have hslope (x : ℝ) (hx : x ∈ Ico (a : ℝ) (t : ℝ)) (he : f x = barrier x) :
        f' x < bar' x := by
      obtain ⟨hxp, hb, hx₀, hxT⟩ := state x ⟨hx.1, hx.2.le⟩
      let b := x.toNNReal
      have hbx : (b : ℝ) = x := Real.coe_toNNReal _ hxp.le
      have hbp : 0 < (b : ℝ) := by simpa only [hbx] using hxp
      have data := atTime b hb (by simpa only [hbx] using hx₀) (by simpa only [hbx] using hxT)
      have hv : 0 < flowG L x * chiReal L x := by
        rw [← hbx]
        exact mul_pos data.2.2.2.1 (chiReal_pos (by simpa using hb))
      have hX : 0 < xiSqReal L b := by
        rw [← corrLength_sq]
        exact sq_pos_of_pos (Auxiliary92.corrLength_pos hL₁ hbp hb)
      have hb₀ : twoPointMoment L b (2 * N) = H / 2 * xiSqReal L b ^ N := by
        simpa only [f, barrier, hbx] using he
      have hstop : twoPointMoment L b (2 * N) ≤ H * corrLength L b ^ (2 * N) := by
        rw [hb₀, xi_power]
        exact mul_le_mul_of_nonneg_right (by linarith only [hHpos]) (pow_nonneg hX.le _)
      have hbirth := birth b hb (by simpa only [hbx] using hx₀) (by simpa only [hbx] using hxT) hstop
      rw [hb₀, xi_power] at hbirth
      have hvb : 0 < flowG L b * chiReal L b := by simpa only [hbx] using hv
      have hbound := exit_slope hN data.2.2.2.2 hHpos hX hvb hHC hbirth
      simpa only [f', bar', he, barrier, hbx] using hbound
    have hf := image_le_of_deriv_right_lt_deriv_boundary'
      (fun x hx => (derivs x hx).1.continuousAt.continuousWithinAt)
      (fun x hx => (derivs x ⟨hx.1, hx.2.le⟩).1.hasDerivWithinAt) hinit
      (fun x hx => (derivs x hx).2.continuousAt.continuousWithinAt)
      (fun x hx => (derivs x ⟨hx.1, hx.2.le⟩).2.hasDerivWithinAt) hslope
      (right_mem_Icc.mpr (show (a : ℝ) ≤ t by exact_mod_cast hat))
    have htξ := Auxiliary92.corrLength_pos hL₁ (by linarith only [(atTime t ht ht₀ htT).1]) ht
    have hft : twoPointMoment L t (2 * N) ≤ (H / 2) * corrLength L t ^ (2 * N) := by
      simpa only [f, barrier, Real.toNNReal_coe, xi_power] using hf
    exact hft.trans_lt (mul_lt_mul_of_pos_right (half_lt_self hHpos) (pow_pos htξ _))
  refine ⟨birth, exit, ?_⟩
  intro n hn hnN t ht ht₀ htT
  have hstop := (exit t ht ht₀ htT).le
  have hm := (h_spatial_moments_stopping_setup L t ht N hN₁ H hH hstop).1 n hnN
  have hd := atTime t ht ht₀ htT
  have htp : 0 < (t : ℝ) := by linarith only [hd.1]
  have hξ := Auxiliary92.corrLength_pos hL₁ htp ht
  have hσ := birth t ht ht₀ htT hstop
  have flow := h_spatial_moment_flow L hL₁ t (NNReal.coe_pos.mp htp) ht
  have hm' : twoPointMoment L t (2 * n) ≤ H * corrLength L t ^ (2 * n) := by
    refine hm.trans (mul_le_mul_of_nonneg_right ?_ (pow_nonneg hξ.le _))
    calc
      _ ≤ H ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hH ((div_le_one
        (by exact_mod_cast (show 0 < N by omega) : 0 < (N : ℝ))).2 (by exact_mod_cast hnN))
      _ = H := Real.rpow_one H
  have hσ₂ : sigmaMoment L t 2 / corrLength L t ^ 2 ≤ 3 := by
    rw [(flow 2).2.2.2.2.2.1, corrLength_sq, mul_div_cancel_right₀]
    · linarith only [(abs_le.mp hd.2.2.2.2).2]
    · rw [← corrLength_sq]
      exact pow_ne_zero _ hξ.ne'
  have hσN : sigmaMoment L t (2 * N) / corrLength L t ^ (2 * N) ≤ 19 / 8 * H + CN := by
    apply (div_le_iff₀ (pow_pos hξ _)).2
    rw [add_mul, mul_assoc]
    exact hσ.trans (add_le_add
      (mul_le_mul_of_nonneg_left hstop (show (0 : ℝ) ≤ 19 / 8 by norm_num)) le_rfl)
  have hσn := (sigma_lower_order hn hnN hξ hd.2.2.2.1.le (fun p => (flow p).2.1)).trans
    (add_le_add hσ₂ hσN)
  rw [add_mul]
  exact add_le_add hm' ((div_le_iff₀ (pow_pos hξ _)).mp hσn)

end Z6

end
