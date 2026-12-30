module

public import Mathlib
public import Z6.Defs.Sec3
public import Z6.Defs.Frontier
public import Z6.Foundations.EntryParameters
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.Defs.Sec5
public import Z6.Combinatorics.PivotalMonotone
public import Z6.External.Russo
public import Z6.Defs.EntryStanding
public import Z6.Foundations.RootedLaw
public import Z6.Defs.Sec6
public import Z6.Defs.Sec7
public import Z6.Defs.Sec9
public import Z6.Defs.Sec10
public import Z6.Foundations.SquareDiagram
public import Z6.Defs.Sec2
public import Z6.Defs.Sec8
import Z6.Proofs.ClockStoppedMMassBoundAux
import Z6.Proofs.TripleContactExponentGainsV2Aux2
import Z6.Proofs.LargeContactLowFrequencyCap
import Z6.Proofs.EntryCalibratedScalarSlopesAux2
import Z6.Proofs.SeparatedTripleContactInitialValue

/-!
# Collecting powers in the triple-contact bound, conditional form

The proof inserts the transport inequality into the cap-removal relation and collects the powers
of the coupling; the early part of the transport window and the standing entry items of the energy
input come from the three entry premises.
-/

public section

open MeasureTheory UnitAddTorus Filter
open Classical
open scoped NNReal ENNReal Topology ComplexConjugate DiscreteConvolution

namespace Z6

set_option linter.unusedVariables false in
theorem triple_contact_exponent_gains_of_inputs_v2
    (h_separated_triple_damped_transport :
      ∀ (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (hδ : δ ≤ 1e-8) (hc₀ : 0 < c₀) (hc₀₁ : c₀ ≤ 1),
      ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → ∀ T : ℝ,
        EntryHistory L δ M c₀ K K' T →
        ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L → entryS0 L ≤ flowTime L β →
          flowTime L β ≤ T →
          let d := flowLambda L β
          let κ : ℝ := 11/5000
          let ι₀ : ℝ := 1/100000
          let κM := 4 * κ + 3 * ι₀
          let x := chiReal L β
          let y := x * d ^ (2 * κ)
          let M₀ := zetaReal L β * d ^ κM
          let n (b : ℝ≥0) := flowG L b * chiReal L b /
            (entryJ L / (Real.exp ((b : ℝ) * entryJ L) - 1))
          let mS (b : ℝ≥0) := ⌈n b * d ^ (23/1000 : ℝ)⌉₊
          let RS (b : ℝ≥0) := zetaReal L b * d ^ (2 * (23/1000 : ℝ) + 2 * ι₀)
          let I_J (b : ℝ≥0) := ∫⁻ θ : UnitAddTorus (Fin 6),
            (‖∑' z, (interaction L z : ℂ) * mFourier z θ‖₊ : ℝ≥0∞) ^ 2 *
              ENNReal.ofReal ((markedKernelHat L b θ).re ^ 2) ∂nuMeasure L b
          let pairYZ (b : ℝ≥0) :=
            rootBracket L b (fun ω A =>
              ∑' B : {B : Set (Fin 6 → ℤ) // B ∈ clusters ω ∧ B ≠ A},
                (A.encard : ℝ≥0∞) * ((B : Set (Fin 6 → ℤ)).encard : ℝ≥0∞) * mergeRate L A B *
                  (mergeRate L A B / ENNReal.ofReal (flowG L b * chiReal L b) *
                    (((B : Set (Fin 6 → ℤ)).encard : ℝ≥0∞) / ENNReal.ofReal (zetaReal L b)))) /
              ENNReal.ofReal (flowG L b * chiReal L b ^ 2)
          let U (b : ℝ≥0) := ENNReal.ofReal (24 * n b * M₀ /
            (continuumC4 * mS b * zetaReal L b) * (zetaReal L b / RS b) ^ 2 *
            flowLambda L b / flowG L b ^ 3) * pairYZ b * I_J b
          ∀ βy : ℝ≥0, βy ≤ β → chiReal L βy = y →
            let joint (b : ℝ≥0) := (percolationMeasure L βy).prod (percolationMeasure L (b - βy))
            let late (p : (Bond → Bool) × (Bond → Bool)) := fun e => p.1 e || p.2 e
            let triples (ω : Bond → Bool) (A B : Set (Fin 6 → ℤ)) : ℝ≥0∞ :=
              ∑' u : Fin 3 → A, ∑' v : Fin 3 → B,
                if Function.Injective (fun i => cluster ω (u i)) ∧
                    Function.Injective (fun i => cluster ω (v i)) then
                  ∏ i, ENNReal.ofReal (interaction L ((v i).1 - (u i).1)) else 0
            let count (b : ℝ≥0) (F : (Bond → Bool) → Set (Fin 6 → ℤ) → Set (Fin 6 → ℤ) → ℝ≥0∞) :=
              (∫⁻ p, let A := cluster (late p) 0
                     (∑' B : {B : Set (Fin 6 → ℤ) // B ∈ clusters (late p) ∧ B ≠ A},
                       F p.1 A B) / (A.encard : ℝ≥0∞) ∂joint b) /
                ENNReal.ofReal (flowG L b ^ 3 * chiReal L b ^ 4)
            let cap (a : ℝ) := ENNReal.ofReal (M₀ * (1 - Real.exp (-a / M₀)))
            let h (b : ℝ≥0) := count b (fun ω A B =>
              cap (A.encard : ℝ≥0∞).toReal * cap (B.encard : ℝ≥0∞).toReal * triples ω A B)
            let separated (b : ℝ≥0) := count b (fun ω A B =>
              (A.encard : ℝ≥0∞) * (B.encard : ℝ≥0∞) * triples ω A B)
            let total (b : ℝ≥0) := count b (fun _ A B =>
              (A.encard : ℝ≥0∞) * (B.encard : ℝ≥0∞) * (mergeRate L A B) ^ 3)
            let ns (b : ℝ≥0) := total b - separated b
            ∀ bAt : ℝ → ℝ≥0,
              (∀ s ∈ Set.Icc (Real.log y) (Real.log x),
                bAt s ∈ Set.Icc βy β ∧ flowTime L (bAt s) = s) →
              ∃ E : ℝ → ℝ≥0∞,
                (∀ s ∈ Set.Icc (Real.log y) (Real.log x), E s ≤ ENNReal.ofReal (d ^ 2)) ∧
                let integrand (s : ℝ) :=
                  let b := bAt s
                  ENNReal.ofReal (Real.exp (-3 * (Real.log x - s))) *
                    (ENNReal.ofReal (6 * mS b / n b) * ns b + U b + E s)
                (∫⁻ s in Set.Icc (Real.log y) (Real.log x), integrand s) < ⊤ ∧
                h β ≤ ∫⁻ s in Set.Icc (Real.log y) (Real.log x), integrand s)
    (h_nonseparated_triple_contact_bounds :
      ∀ (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (hδ : δ ≤ 1e-8) (hc₀ : 0 < c₀) (hc₀₁ : c₀ ≤ 1),
      ∃ C : ℝ, 0 < C ∧ ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → ∀ T : ℝ,
        EntryHistory L δ M c₀ K K' T →
        ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L → entryS0 L ≤ flowTime L β →
          flowTime L β ≤ T →
          let d := flowLambda L β
          let κ : ℝ := 11/5000
          let ι₀ : ℝ := 1/100000
          let x := chiReal L β
          let y := x * d ^ (2 * κ)
          ∀ βy : ℝ≥0, βy ≤ β → chiReal L βy = y →
            let joint (b : ℝ≥0) := (percolationMeasure L βy).prod (percolationMeasure L (b - βy))
            let late (p : (Bond → Bool) × (Bond → Bool)) := fun e => p.1 e || p.2 e
            let triples (ω : Bond → Bool) (A B : Set (Fin 6 → ℤ)) : ℝ≥0∞ :=
              ∑' u : Fin 3 → A, ∑' v : Fin 3 → B,
                if Function.Injective (fun i => cluster ω (u i)) ∧
                    Function.Injective (fun i => cluster ω (v i)) then
                  ∏ i, ENNReal.ofReal (interaction L ((v i).1 - (u i).1)) else 0
            let count (b : ℝ≥0) (F : (Bond → Bool) → Set (Fin 6 → ℤ) → Set (Fin 6 → ℤ) → ℝ≥0∞) :=
              (∫⁻ p, let A := cluster (late p) 0
                     (∑' B : {B : Set (Fin 6 → ℤ) // B ∈ clusters (late p) ∧ B ≠ A},
                       F p.1 A B) / (A.encard : ℝ≥0∞) ∂joint b) /
                ENNReal.ofReal (flowG L b ^ 3 * chiReal L b ^ 4)
            let separated (b : ℝ≥0) := count b (fun ω A B =>
              (A.encard : ℝ≥0∞) * (B.encard : ℝ≥0∞) * triples ω A B)
            let total (b : ℝ≥0) := count b (fun _ A B =>
              (A.encard : ℝ≥0∞) * (B.encard : ℝ≥0∞) * (mergeRate L A B) ^ 3)
            let ns (b : ℝ≥0) := total b - separated b
            (∀ b ∈ Set.Icc βy β, let z := chiReal L b
              ns b ≤ ENNReal.ofReal (C * d ^ (1 - 1/500 : ℝ) *
                (if z = y then 1 else min 1 (d ^ (-ι₀) * y / (z-y))))) ∧
            ns β ≤ ENNReal.ofReal (C * d ^ (1 + 2*κ - ι₀)))
    (h_separated_triple_source_formula :
      ∀ (L : ℕ) (hL : 1 ≤ L) (β : ℝ≥0) (hβ : (β : ℝ≥0∞) < criticalIntensity L),
          let d := flowLambda L β
          let κ : ℝ := 11/5000
          let ι₀ : ℝ := 1/100000
          let κM := 4 * κ + 3 * ι₀
          let x := chiReal L β
          let y := x * d ^ (2 * κ)
          let M₀ := zetaReal L β * d ^ κM
          let n (b : ℝ≥0) := flowG L b * chiReal L b /
            (entryJ L / (Real.exp ((b : ℝ) * entryJ L) - 1))
          let mS (b : ℝ≥0) := ⌈n b * d ^ (23/1000 : ℝ)⌉₊
          let RS (b : ℝ≥0) := zetaReal L b * d ^ (2 * (23/1000 : ℝ) + 2 * ι₀)
          let I_J (b : ℝ≥0) := ∫⁻ θ : UnitAddTorus (Fin 6),
            (‖∑' z, (interaction L z : ℂ) * mFourier z θ‖₊ : ℝ≥0∞) ^ 2 *
              ENNReal.ofReal ((markedKernelHat L b θ).re ^ 2) ∂nuMeasure L b
          let pairYZ (b : ℝ≥0) :=
            rootBracket L b (fun ω A =>
              ∑' B : {B : Set (Fin 6 → ℤ) // B ∈ clusters ω ∧ B ≠ A},
                (A.encard : ℝ≥0∞) * ((B : Set (Fin 6 → ℤ)).encard : ℝ≥0∞) * mergeRate L A B *
                  (mergeRate L A B / ENNReal.ofReal (flowG L b * chiReal L b) *
                    (((B : Set (Fin 6 → ℤ)).encard : ℝ≥0∞) / ENNReal.ofReal (zetaReal L b)))) /
              ENNReal.ofReal (flowG L b * chiReal L b ^ 2)
          let U (b : ℝ≥0) := ENNReal.ofReal (24 * n b * M₀ /
            (continuumC4 * mS b * zetaReal L b) * (zetaReal L b / RS b) ^ 2 *
            flowLambda L b / flowG L b ^ 3) * pairYZ b * I_J b
          ∀ b : ℝ≥0, b ≤ β → y ≤ chiReal L b →
            Integrable (fun θ => (markedKernelHat L b θ).re ^ 2) (nuMeasure L b) ∧
            I_J b ≤ ENNReal.ofReal (markedSquareIntegral L b) ∧
            U b = ENNReal.ofReal (24 * n b * M₀ * (zetaReal L b / RS b) ^ 2 * flowLambda L b /
              (continuumC4 * mS b * zetaReal L b * flowG L b ^ 3)) * pairYZ b * I_J b)
    (h_stopped_marked_energy_and_late_fourier :
      ∀ (Cb CopAbs : ℝ) (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (hδ : δ ≤ 1e-8) (hc₀ : 0 < c₀) (hc₀1 : c₀ ≤ 1) (rowLoss rowDecay rowWindow rowPower rowWidth : ℝ),
      ∃ τe₀ > (0 : ℝ), ∀ τe : ℝ, 0 < τe → τe ≤ τe₀ →
      ∀ (Klook : ℝ) (profileOrder rowContactOrder rowMomentOrder rowTailOrder : ℕ)
        (Re ae rowRadius rowThreshold rowCut CI Cweak Cop Cprofile Cmark : ℝ) (Cform : ℕ → ℝ)
        (rowCutConst rowPairConst rowTailConst rowPivotalConst rowSourceConst rowTraceConst
          rowSplitConst rowEnvelopeConst : ℝ),
      ∃ Cᵢ > (0 : ℝ), ∃ C > (0 : ℝ), ∀ p > (3 : ℝ), ∃ Cₚ > (0 : ℝ), ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → ∀ T : ℝ,
        EntryStanding L δ M c₀ K K' T
            Cb CopAbs Klook profileOrder Cop Cprofile Cmark Cform CI Cweak τe Re ae
            rowLoss rowDecay rowWindow rowPower rowWidth rowContactOrder rowMomentOrder rowTailOrder
            rowRadius rowThreshold rowCut rowCutConst rowPairConst rowTailConst rowPivotalConst
            rowSourceConst rowTraceConst rowSplitConst rowEnvelopeConst →
      ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
        entryS0 L ≤ flowTime L β → flowTime L β ≤ T →
        markedSquareIntegral L β ≤ Cᵢ ∧
        (latticeWeakNorm L β (3 / 2)
            (fun x => ∑' y, interaction L y * normalizedTwoPoint L β (x - y))) ^ 3 ≤ ENNReal.ofReal (C * (1 + (Real.log (1 / flowLambda L β)) ^ 4)) ∧
        Integrable (fun θ => phi L β θ ^ p) (nuMeasure L β) ∧
        (∫ θ, phi L β θ ^ p ∂nuMeasure L β) ≤ Cₚ * (1 + (Real.log (1 / flowLambda L β)) ^ 4))
    (h_pair_contact_interpolation_bounds :
      ∀ (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (hδ : δ ≤ 1e-8) (hc₀ : 0 < c₀) (hc₀₁ : c₀ ≤ 1),
      ∃ (C₁ C₂ : ℕ → ℝ → ℝ) (C₃ : ℕ → ℕ → ℝ),
        ∀ (j r N : ℕ), 1 ≤ j → ∀ ε : ℝ, 0 < ε →
        ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → ∀ T : ℝ,
          EntryHistory L δ M c₀ K K' T →
          ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L → entryS0 L ≤ flowTime L β →
            flowTime L β ≤ T →
            let G := flowG L β
            let χ := chiReal L β
            let pair (F : Set (Fin 6 → ℤ) → Set (Fin 6 → ℤ) → ℝ≥0∞) : ℝ≥0∞ :=
              rootBracket L β (fun ω A =>
                ∑' C : {C : Set (Fin 6 → ℤ) // C ∈ clusters ω ∧ C ≠ A},
                  (A.encard : ℝ≥0∞) * ((C : Set (Fin 6 → ℤ)).encard : ℝ≥0∞) *
                    mergeRate L A C * F A C) / ENNReal.ofReal (G * χ ^ 2)
            let Y (A C : Set (Fin 6 → ℤ)) := mergeRate L A C / ENNReal.ofReal (G * χ)
            let Z (A : Set (Fin 6 → ℤ)) := (A.encard : ℝ≥0∞) / ENNReal.ofReal (zetaReal L β)
            let d := flowLambda L β
            pair (fun A C => Y A C ^ j) ≤ ENNReal.ofReal (C₁ j ε * d ^ (1 - ε)) ∧
              pair (fun A C => Y A C * Z A ^ r) ≤ ENNReal.ofReal (C₂ r ε * d ^ (1 - ε)) ∧
              ∀ a : ℝ, 0 < a →
                pair (fun A C => if ENNReal.ofReal (d ^ (-a)) < max (Z A) (Z C) then
                  Y A C ^ j else 0) ≤ ENNReal.ofReal (C₃ j N * d ^ (a * N)))
    (h_stopped_scale_window :
      ∀ (W a : ℝ) (hW : 0 ≤ W) (ha : 0 < a) (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (hc₀ : 0 < c₀) (hc₀1 : c₀ ≤ 1),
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
    (h_triple_contact_remove_poisson_cap :
      ∀ (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (hδ : δ ≤ 1e-8) (hc₀ : 0 < c₀) (hc₀₁ : c₀ ≤ 1),
      ∃ C : ℝ, 0 < C ∧ ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → ∀ T : ℝ,
        EntryHistory L δ M c₀ K K' T →
        ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L → entryS0 L ≤ flowTime L β →
          flowTime L β ≤ T →
          let d := flowLambda L β
          let κ : ℝ := 11/5000
          let ι₀ : ℝ := 1/100000
          let κM := 4 * κ + 3 * ι₀
          let x := chiReal L β
          let y := x * d ^ (2 * κ)
          let M₀ := zetaReal L β * d ^ κM
          ∀ βy : ℝ≥0, βy ≤ β → chiReal L βy = y →
            let joint (b : ℝ≥0) := (percolationMeasure L βy).prod (percolationMeasure L (b - βy))
            let late (p : (Bond → Bool) × (Bond → Bool)) := fun e => p.1 e || p.2 e
            let triples (ω : Bond → Bool) (A B : Set (Fin 6 → ℤ)) : ℝ≥0∞ :=
              ∑' u : Fin 3 → A, ∑' v : Fin 3 → B,
                if Function.Injective (fun i => cluster ω (u i)) ∧
                    Function.Injective (fun i => cluster ω (v i)) then
                  ∏ i, ENNReal.ofReal (interaction L ((v i).1 - (u i).1)) else 0
            let count (b : ℝ≥0) (F : (Bond → Bool) → Set (Fin 6 → ℤ) → Set (Fin 6 → ℤ) → ℝ≥0∞) :=
              (∫⁻ p, let A := cluster (late p) 0
                     (∑' B : {B : Set (Fin 6 → ℤ) // B ∈ clusters (late p) ∧ B ≠ A},
                       F p.1 A B) / (A.encard : ℝ≥0∞) ∂joint b) /
                ENNReal.ofReal (flowG L b ^ 3 * chiReal L b ^ 4)
            let cap (a : ℝ) := ENNReal.ofReal (M₀ * (1 - Real.exp (-a / M₀)))
            let h (b : ℝ≥0) := count b (fun ω A B =>
              cap (A.encard : ℝ≥0∞).toReal * cap (B.encard : ℝ≥0∞).toReal * triples ω A B)
            let separated (b : ℝ≥0) := count b (fun ω A B =>
              (A.encard : ℝ≥0∞) * (B.encard : ℝ≥0∞) * triples ω A B)
            let total (b : ℝ≥0) := count b (fun _ A B =>
              (A.encard : ℝ≥0∞) * (B.encard : ℝ≥0∞) * (mergeRate L A B) ^ 3)
            let ns (b : ℝ≥0) := total b - separated b
            let ι₂ : ℝ := 3/2000
            (∀ a b : ℝ, 0 ≤ a → 0 ≤ b → a ≤ zetaReal L β * d ^ (-ι₂) →
              b ≤ zetaReal L β * d ^ (-ι₂) →
              ENNReal.ofReal (a*b) ≤ ENNReal.ofReal (4 * d ^ (-2*ι₂ - 2*κM)) * cap a * cap b) ∧
            total β ≤ ns β + ENNReal.ofReal (4 * d ^ (-2*ι₂ - 2*κM)) * h β +
              ENNReal.ofReal (C * d ^ (1.005 : ℝ)))
    (h_scale_exponent_lower_bound :
      ∀ (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (hc₀ : 0 < c₀) (hc₀1 : c₀ ≤ 1) (hδ : δ ≤ 1e-8),
      ∃ c : ℝ, 0 < c ∧ ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → ∀ T : ℝ,
        EntryHistory L δ M c₀ K K' T →
        ∀ βt : ℝ≥0, (βt : ℝ≥0∞) < criticalIntensity L → entryS0 L ≤ flowTime L βt →
          flowTime L βt ≤ T →
          c * flowLambda L βt ^ (2 / 7 + 8 * δ) ≤ flowG L βt)
    (h_pair_normalized_contact_moment_on_history :
      ∀ (j : ℕ) (hj : 1 ≤ j) (K₀ : ℝ) (hK₀ : 1 ≤ K₀),
      ∃ K₁ > (0 : ℝ), ∃ C₁ : ℝ, ∃ j₀ ∈ Set.Ioo (0 : ℝ) 1,
      ∀ (L : ℕ), 1 ≤ L → ∀ (a b jₕ : ℝ), a ≤ b → 0 < jₕ → jₕ < j₀ →
        1 + b ≤ jₕ ^ (-K₀) →
        let S := fun (β : ℝ≥0) => (β : ℝ≥0∞) < criticalIntensity L ∧ flowTime L β ∈ Set.Icc a b
        (∀ β : ℝ≥0, S β →
          1 / 2 ≤ (β : ℝ) ∧ (β : ℝ) ≤ 2) →
        ∀ β : ℝ≥0, S β → a + K₁ * Real.log (1 / jₕ) ≤ flowTime L β →
          let G := flowG L β
          let χ := chiReal L β
          let pair (F : Set (Fin 6 → ℤ) → Set (Fin 6 → ℤ) → ℝ≥0∞) : ℝ≥0∞ :=
            rootBracket L β (fun ω A =>
              ∑' C : {C : Set (Fin 6 → ℤ) // C ∈ clusters ω ∧ C ≠ A},
                (A.encard : ℝ≥0∞) * ((C : Set (Fin 6 → ℤ)).encard : ℝ≥0∞) *
                  mergeRate L A C * F A C) / ENNReal.ofReal (G * χ ^ 2)
          let Y (A C : Set (Fin 6 → ℤ)) := mergeRate L A C / ENNReal.ofReal (G * χ)
          let Z (A : Set (Fin 6 → ℤ)) := (A.encard : ℝ≥0∞) / ENNReal.ofReal (zetaReal L β)
          let z (k : ℕ) := volumeBiased L β (fun A => Z A ^ (k - 1))
          pair (fun A C => Y A C ^ j) ≤
            ENNReal.ofReal (C₁ * flowB L β ^ j) *
              (1 + eta1 L β) ^ (1 / 2 : ℝ) * (1 + z (2 * j + 1)) ^ (1 / 2 : ℝ))
    (h_moment_generator :
      ∀ (L : ℕ) (hL : 1 ≤ L) (β : ℝ≥0) (hβ : (β : ℝ≥0∞) < criticalIntensity L),
      (∀ k : ℕ, 1 ≤ k →
        rootBracket L β (fun ω A =>
            ∑' B : {B : Set (Fin 6 → ℤ) // B ∈ clusters ω ∧ B ≠ A},
              mergeRate L A B *
                (((A.encard : ℝ≥0∞) + ((B : Set (Fin 6 → ℤ)).encard : ℝ≥0∞)) ^ (k + 1) -
                  ((A.encard : ℝ≥0∞) ^ (k + 1) +
                    ((B : Set (Fin 6 → ℤ)).encard : ℝ≥0∞) ^ (k + 1)))) < ⊤ ∧
        HasDerivWithinAt (fun b : ℝ => (volumeMoment L b.toNNReal k).toReal)
          ((rootBracket L β (fun ω A =>
            ∑' B : {B : Set (Fin 6 → ℤ) // B ∈ clusters ω ∧ B ≠ A},
              mergeRate L A B *
                (((A.encard : ℝ≥0∞) + ((B : Set (Fin 6 → ℤ)).encard : ℝ≥0∞)) ^ (k + 1) -
                  ((A.encard : ℝ≥0∞) ^ (k + 1) +
                    ((B : Set (Fin 6 → ℤ)).encard : ℝ≥0∞) ^ (k + 1))))).toReal / 2)
          (Set.Ici 0) β) ∧
      volumeBiasedReal L β (finLift (attachRate L β 1)) = 1 ∧
      (∀ f : Set (Fin 6 → ℤ) → ℝ≥0∞,
        rootBracket L β (fun ω A =>
            ∑' B : {B : Set (Fin 6 → ℤ) // B ∈ clusters ω ∧ B ≠ A},
              (A.encard : ℝ≥0∞) * ((B : Set (Fin 6 → ℤ)).encard : ℝ≥0∞) * mergeRate L A B *
                f A) =
          ENNReal.ofReal (flowG L β * chiReal L β ^ 2) *
            volumeBiased L β (fun K => ENNReal.ofReal (finLift (attachRate L β 1) K) * f K)) ∧
      (∀ f : Set (Fin 6 → ℤ) → ℝ≥0∞,
        (∀ (z : Fin 6 → ℤ) (K : Set (Fin 6 → ℤ)), f ((· + z) '' K) = f K) →
        rootBracket L β (fun ω A =>
            ∑' B : {B : Set (Fin 6 → ℤ) // B ∈ clusters ω ∧ B ≠ A},
              (A.encard : ℝ≥0∞) * ((B : Set (Fin 6 → ℤ)).encard : ℝ≥0∞) * mergeRate L A B *
                f B) =
          ENNReal.ofReal (flowG L β * chiReal L β ^ 2) *
            volumeBiased L β (fun K => ENNReal.ofReal (finLift (attachRate L β 1) K) * f K)) ∧
      DifferentiableWithinAt ℝ (fun b => Real.log (flowV L b)) (Set.Ici 0) β ∧
      vRate L β = 3 * vbCov L β (attachRate L β 1)
        (fun A => normalizedVolume L β (A : Set (Fin 6 → ℤ))))
    (h_entry_coarse_early_regime_v2 :
      ∃ Cb C c : ℝ, 0 < Cb ∧ 0 < C ∧ 0 < c ∧
      ∃ L₀ : ℕ, 1 ≤ L₀ ∧
      (∀ L : ℕ, L₀ ≤ L →
        EntryEarlyG Cb L ∧ EntryBoundedEnergy Cb C L ∧ EntryWeakThreeHalves Cb C L ∧
        ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
          Cb * entryR L ≤ flowTime L β → flowTime L β ≤ entryS0 L →
          let J := fun z => ENNReal.ofReal (interaction L z)
          let τ := twoPoint L β
          let τ2 := τ ⋆ᵣ₊ τ
          let Jhat := fun θ : UnitAddTorus (Fin 6) => ∑' z, (interaction L z : ℂ) * mFourier z θ
          let d := fun θ => 1 - (Jhat θ).re
          0 < flowG L β ∧ 0 < flowV L β ∧ 0 < flowS L β ∧
          DifferentiableWithinAt ℝ (flowTime L) (Set.Ici 0) β ∧
          DifferentiableWithinAt ℝ (fun b => Real.log (flowG L b)) (Set.Ici 0) β ∧
          DifferentiableWithinAt ℝ (fun b => Real.log (flowV L b)) (Set.Ici 0) β ∧
          DifferentiableWithinAt ℝ (fun b => Real.log (flowS L b)) (Set.Ici 0) β ∧
          c * entryJ L ≤ flowLambda L β ∧ flowLambda L β ≤ C * entryJ L ∧
          |gRate L β| + |vRate L β| + |uRate L β| ≤ C * entryJ L ∧
          eta1 L β + (⨆ θ, markVariance L β θ) ≤ ENNReal.ofReal (C * entryJ L ^ 2) ∧
          eta2 L β ≤ ENNReal.ofReal (C * entryJ L ^ 2 * entryR L ^ 2) ∧
          (∀ θ, phi L β θ ≤ C / (1 + chiReal L β * d θ)) ∧
          (⨆ z, (J ⋆ᵣ₊ (τ2 ⋆ᵣ₊ τ2)) z) ≤ ENNReal.ofReal (C * entryJ L * chiReal L β)) ∧
      (∀ ε : ℝ, 0 < ε → ∃ Lε : ℕ, L₀ ≤ Lε ∧ ∀ L : ℕ, Lε ≤ L →
        ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
          Cb * entryR L ≤ flowTime L β → flowTime L β ≤ entryS0 L →
          |flowG L β - 1| + |flowV L β - 1| + |flowS L β / entryQJ L - 1| ≤ ε) ∧
      (∀ k : ℕ, 1 ≤ k → ∃ Ck : ℝ, 0 < Ck ∧ ∃ Lk : ℕ, L₀ ≤ Lk ∧ ∀ L : ℕ, Lk ≤ L →
        ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
          Cb * entryR L ≤ flowTime L β → flowTime L β ≤ entryS0 L →
          volumeMoment L β k < ⊤ ∧
          (volumeMoment L β k).toReal / (chiReal L β * zetaReal L β ^ (k - 1)) ≤ Ck) ∧
      (∀ m : ℕ, ∃ Cm : ℝ, 0 < Cm ∧ ∃ Lm : ℕ, L₀ ≤ Lm ∧ ∀ L : ℕ, Lm ≤ L →
        ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
          Cb * entryR L ≤ flowTime L β → flowTime L β ≤ entryS0 L →
          Summable (fun z => ‖latticeEuclid z‖ ^ (2 * m) * normalizedTwoPoint L β z) ∧
          twoPointMoment L β (2 * m) ≤ Cm * corrLength L β ^ (2 * m)) ∧
      (∃ Kvol Kmom : ℕ → ℝ, ∃ L₁ : ℕ, L₀ ≤ L₁ ∧ ∀ L : ℕ, L₁ ≤ L →
        ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
          Cb * entryR L ≤ flowTime L β → flowTime L β ≤ entryS0 L →
          (∀ k : ℕ, 1 ≤ k → volumeMoment L β k < ⊤ ∧
            (volumeMoment L β k).toReal / (chiReal L β * zetaReal L β ^ (k - 1)) ≤ Kvol k) ∧
          (∀ q : ℕ, Summable (fun z => ‖latticeEuclid z‖ ^ (2 * q) * normalizedTwoPoint L β z) ∧
            twoPointMoment L β (2 * q) ≤ Kmom q * corrLength L β ^ (2 * q))))
    (h_entry_early_analytic_estimates :
      ∃ Cabs > (0 : ℝ),
      ∀ (ε ς τ W P wide Klook C₀ : ℝ) (h r N order rankMax : ℕ),
        0 < ε → 0 < ς → 0 < τ → 0 < W → 0 < P → 0 < wide → 0 ≤ Klook →
        0 ≤ C₀ → 1 ≤ h → 1 ≤ r →
      ∃ Cb C radius a cut A : ℝ,
        0 < Cb ∧ 0 < C ∧ 0 < radius ∧ 0 < a ∧ 0 < cut ∧ 0 < A ∧
      ∃ L₀ : ℕ, 1 ≤ L₀ ∧ ∀ L : ℕ, L₀ ≤ L →
        Cb * entryR L ≤ entryS0 L / 32 - max W Klook * Real.log (1 / entryJ L) ∧
        EntryEarlyRows ε ς τ W P wide h r N radius a cut C C C C C C C C L ∧
        ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
        entryS0 L / 32 ≤ flowTime L β → flowTime L β ≤ entryS0 L →
        volumeBiased L β (fun A => boundaryOverlapWeight L β A ^ (100 : ℕ)) ^ (1 / 100 : ℝ) ≤
          ENNReal.ofReal (C * entryJ L ^ (1 / 20 : ℝ)) ∧
        let Site := Fin 6 → ℤ
        let G := flowG L β
        let χ := chiReal L β
        let ζ := zetaReal L β
        let j₀ := entryJ L
        let E (f : Set Site → Set Site → ℝ≥0∞) : ℝ≥0∞ :=
          rootBracket L β (fun ω A =>
            ∑' D : {D : Set Site // D ∈ clusters ω ∧ D ≠ A},
              (A.encard : ℝ≥0∞) * (D.val.encard : ℝ≥0∞) * mergeRate L A D.val * f A D.val) /
            ENNReal.ofReal (G * χ ^ 2)
        let Z (A : Set Site) := (A.encard : ℝ≥0∞) / ENNReal.ofReal ζ
        let ell (m : ℕ) (A D : Finset Site) :=
          ∑' x : Site, ENNReal.ofReal (attachWeight L A x) *
            (offMoment L β A m x - offMoment L β (A ∪ D) m x)
        let loss (m : ℕ) (A D : Set Site) := finLift (fun A' => finLift (fun D' =>
          ell m A' D' / ENNReal.ofReal (G * (volumeMoment L β m).toReal * A'.card)) D) A
        (∀ i l : ℕ, i + l ≤ 4 → ∀ m : ℕ, m = 1 ∨ m = 2 →
          ∀ f : Set Site → ℝ≥0∞,
            (∀ (x : Site) A, f ((· + x) '' A) = f A) →
            (∀ A, f A ≤ ENNReal.ofReal (C₀ / G)) →
            volumeBiased L β (fun A => f A ^ 2) ≤ ENNReal.ofReal j₀ →
            E (fun A D => Z A ^ i * Z D ^ l * f D * loss m A D) ≤
              ENNReal.ofReal (C * j₀ ^ (1 + 1 / 200 : ℝ))) ∧
        let Y (A D : Set Site) := mergeRate L A D / ENNReal.ofReal (G * χ)
        let D (m : ℕ) := finLift (attachRate L β m)
        let Dstar := fun A => 1 + D 1 A + D 2 A
        let R (A : Finset Site) (f : Set Site → ℝ≥0∞) : ℝ≥0∞ :=
          (∫⁻ ω, ∑' D : clustersOff A ω, ((D : Set Site).encard : ℝ≥0∞) *
              mergeRate L A D * f D ∂percolationMeasure L β) /
            ENNReal.ofReal (G * χ * A.card)
        let ratio (A D : Set Site) := (A.encard : ℝ≥0∞) / (D.encard : ℝ≥0∞)
        let mark (i l : ℕ) (A D : Set Site) := Z A ^ i * Z D ^ l
        let κ : ℝ := (1 / 250 : ℝ) / 8
        let ca := κ / 4
        E (fun A D => Y A D ^ 2) ≤ ENNReal.ofReal (Cabs * j₀ ^ (1 + 1 / 250 : ℝ)) ∧
        (∀ q : ℕ, 2 ≤ q → q ≤ order → E (fun A D => Y A D ^ q) ≤
          ENNReal.ofReal (C * j₀ ^ (1 + 1 / 500 : ℝ))) ∧
        (E (fun A C => Y A C ^ 2 * ENNReal.ofReal (Dstar A ^ 2)) +
            E (fun A C => Y A C ^ 2 * ENNReal.ofReal (Dstar A * Dstar C)) ≤
          ENNReal.ofReal (C * j₀ ^ (1 + κ))) ∧
        (volumeBiased L β (finLift (fun A => R A (Y A) ^ 2)) ≤
          ENNReal.ofReal (C * j₀ ^ (1 + κ))) ∧
        (E (fun A C => Y A C * (ENNReal.ofReal |D 1 A - 1| + loss 1 A C)) ≤
          ENNReal.ofReal (C * j₀ ^ (1 + κ / 2))) ∧
        (E (fun A C => Y A C * (ENNReal.ofReal |D 2 A - 1 - vRate L β / 3| + loss 2 A C)) ≤
          ENNReal.ofReal (C * j₀ ^ (1 + 3 * κ / 8))) ∧
        (∀ f : Finset Site → ℝ≥0∞,
          (∀ (A : Set Site) (x : Site), finLift f ((fun a : Site => x + a) '' A) = finLift f A) →
          (∀ A : Finset Site, A.Nonempty → f A ≤ ENNReal.ofReal (C₀ / G)) →
          volumeBiased L β (fun A => finLift f A ^ 2) ≤ ENNReal.ofReal j₀ →
          ∀ i j : ℕ, i + j ≤ 2 → ∀ m : ℕ, (m = 1 ∨ m = 2) → ∀ m' : ℕ, (m' = 1 ∨ m' = 2) →
            (E (fun A C => mark i j A C * Y A C * (finLift f A + loss m A C)) ≤
              ENNReal.ofReal (C * j₀ ^ (1 + ca))) ∧
            (E (fun A C => mark i j A C * finLift f C * loss m A C) ≤
              ENNReal.ofReal (C * j₀ ^ (1 + (1 / 200 : ℝ)))) ∧
            (E (fun A C => mark i j A C * ratio A C * loss m A C ^ 2) ≤
              ENNReal.ofReal (C * j₀ ^ (1 + ca))) ∧
            (E (fun A C => mark i j A C * loss m C A * loss m' A C) ≤
              ENNReal.ofReal (C * j₀ ^ (1 + ca))) ∧
            (E (fun A C => mark i j A C * ratio A C * loss m A C * loss m' A C) ≤
              ENNReal.ofReal (C * j₀ ^ (1 + ca)))) ∧
        (∀ i j : ℕ, i + j ≤ 2 → ∀ s p : ℕ, (s = 1 ∨ s = 2) → (p = 1 ∨ p = 2) →
          E (fun A C => mark i (j + s - 1) A C * Y A C * loss p A C) ≤
            ENNReal.ofReal (C * j₀ ^ (1 + ca)) ∧
          E (fun A C => mark i (j + p - 1) A C * Y A C * loss s A C) ≤
            ENNReal.ofReal (C * j₀ ^ (1 + ca))) ∧
        (flowTime L β = entryS0 L / 32 →
          let bound := entryJ L ^ (-A)
          (∀ (q : ℕ) [NeZero q], 2 ≤ q → q ≤ rankMax →
            (∀ i : Fin q, cycleSum L β q (markVector [0, i]) < ⊤ ∧
              |normalizedCycleSum L β q (markVector [0, i])| + |spatialCycleCoeff L β q i| ≤ bound) ∧
            ∀ m : Fin 3 → Fin q, 2 ≤ (Finset.univ.image m).card →
              cycleSum L β q (markVector (List.ofFn m)) < ⊤ ∧
              |normalizedCycleSum L β q (markVector (List.ofFn m))| ≤ bound) ∧
          (∀ (n : ℕ) [NeZero n], n ≤ rankMax → ∀ i : Fin n,
            |normalizedPathDeficit L β n| + |normalizedMarkedPathDeficit L β n i| +
              |normalizedSecondMomentPathDeficit L β n| + |spatialPathDeficitCoeff L β n| ≤ bound)))
    (h_entry_strict_variance_bounded_moments_and_quantitative_profiles :
      ∃ Cb c Ce Cabs : ℝ, 0 < Cb ∧ 0 < c ∧ 0 < Ce ∧ 0 < Cabs ∧
      ∀ (Klook : ℝ) (momentOrder profileOrder : ℕ), 0 ≤ Klook →
      ∃ Cprofile Cmark : ℝ, 0 < Cprofile ∧ 0 < Cmark ∧
      ∃ Cform Cmom : ℕ → ℝ,
      ∀ ε > (0 : ℝ), ∃ L₀ : ℕ, 1 ≤ L₀ ∧ ∀ L : ℕ, L₀ ≤ L →
        Cb * entryR L ≤ entryS0 L / 32 ∧
        EntryStrictVariance Ce L ∧ EntryBoundedEnergy Cb Cabs L ∧ EntryWeakThreeHalves Cb Cabs L ∧
        EntryOperatorProfiles Cb Cabs Klook Cprofile L ∧
        EntryCycleProfiles Klook profileOrder Cprofile Cmark Cform L ∧
        ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
        entryS0 L / 4 ≤ flowTime L β → flowTime L β ≤ entryS0 L →
        let lam := flowLambda L β
        let j := entryJ L
        let χ := chiReal L β
        let ζ := zetaReal L β
        let ξ := corrLength L β
        0 < lam ∧ 0 < χ ∧ 0 < ζ ∧ 0 < ξ ∧ 0 < entryQJ L ∧
        c * j ≤ lam ∧ lam ≤ Cabs * j ∧
        eta1 L β + eta2 L β + (⨆ θ, markVariance L β θ) ≤ ENNReal.ofReal (ε * lam) ∧
        |flowB L β - 1| ≤ ε ∧ |lam / (continuumC4 / entryQJ L ^ 3) - 1| ≤ ε ∧
        (∀ k : ℕ, 1 ≤ k → k ≤ momentOrder →
          volumeMoment L β k < ⊤ ∧ (volumeMoment L β k).toReal / (χ * ζ ^ (k - 1)) ≤ Cmom k ∧
          Summable (fun z => ‖latticeEuclid z‖ ^ (2 * k) * normalizedTwoPoint L β z) ∧
          Summable (fun z => ‖latticeEuclid z‖ ^ (2 * k) * sigmaLaw L β z) ∧
          twoPointMoment L β (2 * k) + sigmaMoment L β (2 * k) ≤ Cmom k * ξ ^ (2 * k)) ∧
        (entryS0 L / 2 ≤ flowTime L β → entryS0 L / 4 ≤ flowTime L β - Klook * Real.log (1 / j)))
    (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (hδ : δ ≤ 1e-8) (hc₀ : 0 < c₀) (hc₀₁ : c₀ ≤ 1) :
    ∃ C : ℝ, 0 < C ∧ ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → ∀ T : ℝ,
      EntryHistory L δ M c₀ K K' T →
      ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L → entryS0 L ≤ flowTime L β →
        flowTime L β ≤ T →
        let G := flowG L β
        let χ := chiReal L β
        let d := flowLambda L β
        let pair (F : Set (Fin 6 → ℤ) → Set (Fin 6 → ℤ) → ℝ≥0∞) : ℝ≥0∞ :=
          rootBracket L β (fun ω A =>
            ∑' C : {C : Set (Fin 6 → ℤ) // C ∈ clusters ω ∧ C ≠ A},
              (A.encard : ℝ≥0∞) * ((C : Set (Fin 6 → ℤ)).encard : ℝ≥0∞) *
                mergeRate L A C * F A C) / ENNReal.ofReal (G * χ ^ 2)
        let Y (A C : Set (Fin 6 → ℤ)) := mergeRate L A C / ENNReal.ofReal (G * χ)
        let κ : ℝ := 11/5000
        let κS : ℝ := 23/1000
        let ι₀ : ℝ := 1/100000
        let ι₁ : ℝ := 1/500
        let ι₂ : ℝ := 3/2000
        let θ := 2/7 + 8*δ
        2*κ - ι₀ = 0.00439 ∧
        κS - 6*κ - 7*ι₀ - ι₁ - 2*ι₂ = 0.00473 ∧
        0.0051 < 1 - 3*θ - 8*κ - 5*κS - 7*ι₀ - ι₁ - 2*ι₂ ∧
        pair (fun A B => Y A B ^ 2) ≤ ENNReal.ofReal (C * d ^ (1 + 1/250 : ℝ)) := by
  have hcoarse : ∃ B D c : ℝ, 0 < c ∧ ∃ L₀ : ℕ, ∀ L ≥ L₀,
      EntryEarlyG B L ∧ EntryBoundedEnergy B D L ∧ EntryWeakThreeHalves B D L ∧
      ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L → B * entryR L ≤ flowTime L β →
        flowTime L β ≤ entryS0 L → c * entryJ L ≤ flowLambda L β := by
    obtain ⟨Cb, C, c, _, _, hc, L₀, _, hco, -⟩ := h_entry_coarse_early_regime_v2
    refine ⟨Cb, C, c, hc, L₀, fun L hL => ?_⟩
    obtain ⟨hg, hi, hw, hbase⟩ := hco L hL
    exact ⟨hg, hi, hw, fun β hb ht hs => (hbase β hb ht hs).2.2.2.2.2.2.2.1⟩
  obtain ⟨Cb, CopAbs, hsup⟩ := Auxiliary1401.supply hcoarse (fun τ hτ => by
    obtain ⟨Cabs, _, hA⟩ := h_entry_early_analytic_estimates
    obtain ⟨Cb, C, radius, a, cut, A, _, _, hrad, ha, _, _, L₀, _, hL⟩ :=
      hA 1 1 τ 1 1 1 0 0 1 1 0 0 0 one_pos one_pos hτ one_pos one_pos one_pos le_rfl le_rfl
        le_rfl le_rfl
    exact ⟨radius, a, cut, C, hrad, ha, L₀, fun L hL' => (hL L hL').2.1⟩) (by
    obtain ⟨Cb, c, Ce', Cabs, _, _, _, _, hS⟩ :=
      h_entry_strict_variance_bounded_moments_and_quantitative_profiles
    obtain ⟨Cprof, Cmark, _, _, Cform, Cmom, hε⟩ := hS 0 0 0 le_rfl
    obtain ⟨L₀, _, hL⟩ := hε 1 one_pos
    exact ⟨Cb, Cabs, Cprof, Cmark, Cform, L₀,
      fun L hL' => ⟨(hL L hL').2.2.2.2.1, (hL L hL').2.2.2.2.2.1⟩⟩)
  obtain ⟨τ₀, hτ₀, hen0⟩ :=
    h_stopped_marked_energy_and_late_fourier Cb CopAbs δ M c₀ K K' hδ hc₀ hc₀₁ 1 1 1 1 1
  obtain ⟨R₁, a₁, cut₁, CI₁, Cweak₁, Cop₁, Cprof₁, Cmark₁, Cform₁, Crow₁, Lsup, hsup⟩ :=
    hsup τ₀ hτ₀
  obtain ⟨Ci, hCi, Cwk, hCwk, hen1⟩ := hen0 τ₀ hτ₀ le_rfl 0 0 1 1 0 R₁ a₁ R₁ a₁ cut₁ CI₁ Cweak₁ Cop₁
    Cprof₁ Cmark₁ Cform₁ Crow₁ Crow₁ Crow₁ Crow₁ Crow₁ Crow₁ Crow₁ Crow₁
  obtain ⟨Cp4, hCp4, Len, hen⟩ := hen1 4 (by norm_num)
  obtain ⟨B, Dc, cco, -, Lco, hco⟩ := hcoarse
  obtain ⟨Cabs, hCabs, hA⟩ := h_entry_early_analytic_estimates
  obtain ⟨Cb₂, C₂, rad₂, a₂, cut₂, A₂, -, -, -, -, -, -, Lan, -, hAn⟩ :=
    hA 1 1 1 1 1 1 0 0 1 1 0 2 0 one_pos one_pos one_pos one_pos one_pos one_pos le_rfl le_rfl
      le_rfl le_rfl
  obtain ⟨Cns, hCns, Lns, hns⟩ := h_nonseparated_triple_contact_bounds δ M c₀ K K' hδ hc₀ hc₀₁
  obtain ⟨Ccap, hCcap, Lcap, hcap⟩ :=
    h_triple_contact_remove_poisson_cap δ M c₀ K K' hδ hc₀ hc₀₁
  obtain ⟨Ltr, htr⟩ := h_separated_triple_damped_transport δ M c₀ K K' hδ hc₀ hc₀₁
  obtain ⟨cse, hcse, Lse, hse⟩ := h_scale_exponent_lower_bound δ M c₀ K K' hc₀ hc₀₁ hδ
  obtain ⟨cw, hcw, Ct, hCt, Cw, hCw, Ca, hCa, Lw, hw⟩ := h_stopped_scale_window (2 * (11/5000))
    (23/1000) (by norm_num) (by norm_num) δ M c₀ K K' hc₀ hc₀₁
  obtain ⟨C₁f, C₂f, C₃f, hpi⟩ := h_pair_contact_interpolation_bounds δ M c₀ K K' hδ hc₀ hc₀₁
  obtain ⟨Lpi, hpi⟩ := hpi 1 1 0 le_rfl (1/500) (by norm_num)
  have _ := h_pair_normalized_contact_moment_on_history
  have hη : 0 < min (c₀ / (16 * Cw ^ 2)) c₀ := lt_min (by positivity) hc₀
  obtain ⟨Lj, hLj⟩ := eventually_atTop.mp (Auxiliary603.tendsto_entryJ.eventually (gt_mem_nhds hη))
  obtain ⟨LR, hLR⟩ := eventually_atTop.mp (Auxiliary603.tendsto_entryR.eventually_ge_atTop (2 * B))
  have hc4 : 0 < continuumC4 := by unfold continuumC4; positivity
  have hCp : 0 ≤ max (C₂f 1 (1/500)) 0 := le_max_right _ _
  have hCK : 0 ≤ max (K' 2005) 0 := le_max_right _ _
  have hCI : 0 ≤ max Ci Dc := hCi.le.trans (le_max_left _ _)
  have hCpz : 0 ≤ 2 * (max (C₂f 1 (1/500)) 0 + 6 + Cabs + max (K' 2005) 0 + 4) := by positivity
  have hK1 : 0 ≤ 6 * (1 + 2 * Ca) * Cns * 2 := by positivity
  have hK2 : 0 ≤ 96 / (continuumC4 * (cse / 2) ^ 3) *
      (2 * (max (C₂f 1 (1/500)) 0 + 6 + Cabs + max (K' 2005) 0 + 4)) * max Ci Dc := by
    positivity
  refine ⟨Cns + 4 * (2*(11/5000)) * 2000 * (6 * (1 + 2 * Ca) * Cns * 2 +
      96 / (continuumC4 * (cse / 2) ^ 3) *
        (2 * (max (C₂f 1 (1/500)) 0 + 6 + Cabs + max (K' 2005) 0 + 4)) * max Ci Dc + 1) + Ccap,
    by positivity,
    Lns + Lcap + Ltr + Lse + Lw + Lpi + Lsup + Len + Lco + Lan + Lj + LR + 1, ?_⟩
  intro L hL T H β hβ hs ht
  have hL1 : 1 ≤ L := by omega
  intro G χ d pair Y κ κS ι₀ ι₁ ι₂ θ
  obtain ⟨g1, g2, g3⟩ := Aux3V2.gains δ hδ
  refine ⟨g1, g2, g3, ?_⟩
  have hβ' : ENNReal.ofReal (β : ℝ) < criticalIntensity L := by rwa [ENNReal.ofReal_coe_nnreal]
  have hG : 0 < flowG L β := Auxiliary243.flowG_pos hL1 hβ
  have hχ : 0 < chiReal L β := chiReal_pos hβ'
  obtain ⟨hβhalf, hdj⟩ := Auxiliary269.lambda_le_of_stopped hL1 H hβ hs ht
  have hd0 : 0 < flowLambda L β := flowLambda_pos hL1 (by linarith) hβ'
  obtain ⟨hjc16, hjc1⟩ := Aux3V2.small_lam hc₀ (hLj L (by omega))
  have hd16 : flowLambda L β ≤ 1 / (16 * Cw ^ 2) := hdj.trans hjc16
  have hd1 : flowLambda L β ≤ 1 := hdj.trans hjc1
  have hε : Cw * flowLambda L β * Real.log (1 / flowLambda L β) ≤ 1/2 :=
    Aux3V2.eps_le hCw hd0 hd16
  have hlg0 : 0 ≤ Real.log (1 / flowLambda L β) :=
    Real.log_nonneg (by rw [one_div]; exact (one_le_inv₀ hd0).mpr hd1)
  obtain ⟨hw1, hw2, hw3⟩ := hw L (by omega) T H
  obtain ⟨-, -, -, hwin, βy, hβyβ, hβys, hβyt⟩ := hw2 β hβ hs ht
  have hβyc : (βy : ℝ≥0∞) < criticalIntensity L :=
    lt_of_le_of_lt (by exact_mod_cast hβyβ) hβ
  have hβyc' : ENNReal.ofReal (βy : ℝ) < criticalIntensity L := by
    rwa [ENNReal.ofReal_coe_nnreal]
  have hχy : chiReal L βy = chiReal L β * flowLambda L β ^ (2 * (11/5000 : ℝ)) := by
    have h1 : 0 < chiReal L βy := chiReal_pos hβyc'
    rw [← Real.exp_log h1, ← Real.exp_log hχ, Real.rpow_def_of_pos hd0, ← Real.exp_add]
    congr 1
    change flowTime L βy = flowTime L β + _
    rw [hβyt, one_div, Real.log_inv]
    ring
  have hy0 : 0 < chiReal L β * flowLambda L β ^ (2 * (11/5000 : ℝ)) := by positivity
  have hlogy : Real.log (chiReal L β * flowLambda L β ^ (2 * (11/5000 : ℝ))) = flowTime L βy := by
    rw [← hχy]; rfl
  have hlen : Real.log (chiReal L β) - Real.log (chiReal L β * flowLambda L β ^ (2 * (11/5000 : ℝ))) =
      2 * (11/5000) * Real.log (1 / flowLambda L β) := by
    rw [hlogy, hβyt]
    change flowTime L β - _ = _
    ring
  have hns0 := hns L (by omega) T H β hβ hs ht βy hβyβ hχy
  have hcap0 := (hcap L (by omega) T H β hβ hs ht βy hβyβ hχy).2
  -- the transport inequality, with the inverse of the flow time on the window
  have hβy0 : (0 : ℝ) < βy := by
    have := (hw3 βy hβyc hβys (by
      rw [hβyt]
      have : 0 ≤ 2 * (11/5000 : ℝ) * Real.log (1 / flowLambda L β) := by positivity
      linarith only [this, ht])).1
    linarith only [this]
  have hex : ∀ s ∈ Set.Icc (Real.log (chiReal L β * flowLambda L β ^ (2 * (11/5000 : ℝ))))
      (Real.log (chiReal L β)), ∃ b : ℝ≥0, b ∈ Set.Icc βy β ∧ flowTime L b = s := by
    intro s hs'
    rw [hlogy] at hs'
    exact Aux3V2.exists_flowTime_eq (by exact_mod_cast hβy0) hβyβ hβ hs'
  let bAt : ℝ → ℝ≥0 := fun s =>
    if h : s ∈ Set.Icc (Real.log (chiReal L β * flowLambda L β ^ (2 * (11/5000 : ℝ))))
      (Real.log (chiReal L β)) then (hex s h).choose else βy
  have hbAt : ∀ s ∈ Set.Icc (Real.log (chiReal L β * flowLambda L β ^ (2 * (11/5000 : ℝ))))
      (Real.log (chiReal L β)), bAt s ∈ Set.Icc βy β ∧ flowTime L (bAt s) = s := by
    intro s hs'
    have e : bAt s = (hex s hs').choose := by simp only [bAt, hs', ↓reduceDIte]
    rw [e]
    exact (hex s hs').choose_spec
  have htr1 := htr L (by omega) T H β hβ hs ht βy hβyβ hχy
  obtain ⟨E, hE, htr0⟩ := htr1 bAt hbAt
  have hh := htr0.2
  have hlog : Real.log (chiReal L β * flowLambda L β ^ (2 * (11/5000 : ℝ))) ≤
      Real.log (chiReal L β) := by linarith only [hlen, hlg0]
  refine (Aux3V2.pair_le_total hβyβ hβ hG hχ).trans (Aux3V2.collect hd0 hd1 hCns.le hCcap.le
    hK1 hK2 (e1 := 23/1000 + (1 - 1/500) + -(1/100000) + 2 * (11/5000))
    (e2 := (1 - 5 * (23/1000 : ℝ) - (1/100000 : ℝ)) + (1 - 1/500) - 3 * (2/7 + 8*δ))
    (by norm_num) (by norm_num at hδ ⊢; linarith) hcap0 hns0.2 ?_)
  refine hh.trans ?_
  rw [← hlen]
  refine Aux3V2.setLIntegral_Icc_le hlog (fun s hs' => ?_)
  dsimp only
  set b := bAt s with hbdef
  have hb1 : βy ≤ b := (hbAt s hs').1.1
  have hb2 : b ≤ β := (hbAt s hs').1.2
  have htb : flowTime L b = s := (hbAt s hs').2
  have hx : flowTime L β = Real.log (chiReal L β) := rfl
  have hbc : (b : ℝ≥0∞) < criticalIntensity L :=
    lt_of_le_of_lt (by exact_mod_cast hb2) hβ
  have hbc' : ENNReal.ofReal (b : ℝ) < criticalIntensity L := by
    rwa [ENNReal.ofReal_coe_nnreal]
  have htb1 : entryS0 L / 2 ≤ flowTime L b := by
    rw [htb]; linarith only [hs'.1, hlogy, hβys]
  have htb2 : flowTime L b ≤ T := by rw [htb]; linarith only [hs'.2, hx, ht]
  have hwl : flowTime L β - flowTime L b ≤
      2 * (11/5000) * Real.log (1 / flowLambda L β) := by
    rw [htb]; linarith only [hs'.1, hlen, hx]
  obtain ⟨hbhalf, -, -, -, -, hEb, hnb⟩ := hw3 b hbc htb1 htb2
  have hb0 : (0 : ℝ) < b := by linarith only [hbhalf]
  have hlamb : 0 < flowLambda L b := flowLambda_pos hL1 hb0 hbc'
  obtain ⟨hlb, hGb, -, hζb⟩ := hwin b hb2 hwl
  have hGb0 : 0 < flowG L b := Auxiliary243.flowG_pos hL1 hbc
  have hχb : 0 < chiReal L b := chiReal_pos hbc'
  have hζ0 : 0 < zetaReal L β := zero_lt_one.trans_le (one_le_zetaReal hβ')
  have hζb0 : 0 < zetaReal L b := zero_lt_one.trans_le (one_le_zetaReal hbc')
  have hGcse := Aux3V2.G_le hG (hse L (by omega) T H β hβ hs ht) hε hGb
  have hζle := Aux3V2.zeta_le hζ0 hd0 hε hζb hwl
  have hj0 := entryJ_pos hL1
  have hlamb1 : flowLambda L b ≤ c₀⁻¹ * entryJ L := by
    by_cases hlate : entryS0 L ≤ flowTime L b
    · exact (Auxiliary269.lambda_le_of_stopped hL1 H hbc hlate htb2).2
    · exact (H.2 b hbc htb1 (le_of_lt (not_le.mp hlate))).2.2.1
  obtain ⟨hn, hinv⟩ := Aux3V2.n_bound hGb0 hχb (entryJ_pos hL1) hb0
    (by positivity) hnb
  have hyz : chiReal L β * flowLambda L β ^ (2 * (11/5000 : ℝ)) ≤ chiReal L b := by
    rw [← Real.log_le_log_iff hy0 hχb]
    exact hs'.1.trans_eq htb.symm
  have hzx : chiReal L b ≤ chiReal L β := by
    rw [← Real.log_le_log_iff hχb hχ]
    exact htb.trans_le hs'.2
  have hpYZ := Aux3V2.pairYZ_le hbc hGb0 hlamb (hlamb1.trans hjc1) hCp hCabs.le hCK (by
    by_cases hlate : entryS0 L ≤ flowTime L b
    · left
      refine ((hpi L (by omega) T H b hbc hlate htb2).2.1).trans
        (ENNReal.ofReal_le_ofReal ?_)
      exact mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
    · right
      have hearly : flowTime L b ≤ entryS0 L := le_of_lt (not_le.mp hlate)
      have hmg := h_moment_generator L hL1 b hbc
      refine ⟨?_, ?_, ?_, hmg.2.1, hmg.2.2.1, ?_⟩
      · rw [← ENNReal.ofReal_toReal hEb.2.1.ne]
        exact ENNReal.ofReal_le_ofReal (hEb.2.2.1 ▸ hEb.2.2.2.1)
      · have hs32 : entryS0 L / 32 ≤ flowTime L b := by
          have := (one_le_entryR hL1)
          have h0 : 0 ≤ entryS0 L := by rw [entryS0]; positivity
          linarith only [htb1, h0]
        refine ((hAn L (by omega)).2.2 b hbc hs32 hearly).2.2.1.trans
          (ENNReal.ofReal_le_ofReal ?_)
        have hj1 : entryJ L ≤ 1 := by
          have := hjc1; rw [inv_mul_le_iff₀ hc₀, mul_one] at this; linarith only [this, hc₀₁]
        have : entryJ L ^ (1 + 1/250 : ℝ) ≤ 1 :=
          Real.rpow_le_one hj0.le hj1 (by norm_num)
        nlinarith only [this, hCabs]
      · have hPB := (H.1.2.2.2 (b : ℝ) hb0.le hbc' htb1 htb2).2.2.2.1
        simp only [Real.toNNReal_coe] at hPB
        exact le_trans (le_trans le_self_add le_self_add) hPB
      · rw [Aux3V2.vb_Z_pow hbc]
        refine ENNReal.ofReal_le_ofReal ((?_ : _ ≤ K' 2005).trans (le_max_left _ _))
        exact (H.2 b hbc htb1 hearly).2.2.2.2.2.2.2 2005 (by norm_num))
  have hpYZ' := hpYZ.trans (ENNReal.ofReal_le_ofReal (show
      (max (C₂f 1 (1/500)) 0 + 6 + Cabs + max (K' 2005) 0 + 4) *
        flowLambda L b ^ (1 - 1/500 : ℝ) ≤
      2 * (max (C₂f 1 (1/500)) 0 + 6 + Cabs + max (K' 2005) 0 + 4) *
        flowLambda L β ^ (1 - 1/500 : ℝ) by
    have := Aux3V2.rpow_two_le hlamb.le hlb (a := 1 - 1/500) (by norm_num) (by norm_num)
    have h0 : 0 ≤ max (C₂f 1 (1/500)) 0 + 6 + Cabs + max (K' 2005) 0 + 4 := by positivity
    nlinarith only [this, h0]))
  have hIJ0 := (h_separated_triple_source_formula L hL1 β hβ b hb2 hyz).2.1
  have hIJ := hIJ0.trans (ENNReal.ofReal_le_ofReal (show markedSquareIntegral L b ≤ max Ci Dc by
    by_cases hlate : entryS0 L ≤ flowTime L b
    · exact ((hen L (by omega) T (hsup L (by omega) δ M c₀ K K' T H) b hbc hlate
        htb2).1).trans (le_max_left _ _)
    · have hBR : B * entryR L ≤ flowTime L b := by
        have hR := hLR L (by omega)
        have h1 := one_le_entryR hL1
        have : B * entryR L ≤ entryS0 L / 2 := by rw [entryS0]; nlinarith only [hR, h1]
        linarith only [this, htb1]
      exact ((hco L (by omega)).2.1 b hbc hBR (le_of_lt (not_le.mp hlate))).2.trans
        (le_max_right _ _)))
  have hU := Aux3V2.U_total_le hc4 hcse hd0 hCpz
    (Aux3V2.U_factor_le hn hζb0 hd0 hlamb.le hlb (by positivity) hGcse hc4 hζ0.le hζle)
    hpYZ' hIJ
  have hm0 := Aux3V2.m_nonneg (d := flowLambda L β) hy0 hyz hd0
  have hem := Aux3V2.em_le hy0 hyz hzx hd0 hd1
  have htb' : Real.log (chiReal L b) = s := htb
  rw [htb'] at hem
  have he1 : Real.exp (-3 * (Real.log (chiReal L β) - s)) ≤ 1 :=
    Real.exp_le_one_iff.mpr (by linarith only [hs'.2])
  refine (Aux3V2.integrand_le (Real.exp_pos _).le he1 hm0 hem
    (Aux3V2.r_le hn hd0 hlamb.le hlb hCa.le hinv) (by positivity) (by positivity)
    (by positivity) (by positivity) (hns0.1 b ⟨hb1, hb2⟩) hU (hE s hs')).trans
    (ENNReal.ofReal_le_ofReal ?_)
  have h2 : flowLambda L β ^ 2 ≤ flowLambda L β ^ (2 : ℝ) := (Real.rpow_two _).ge
  have := Aux3V2.RCQ_le (Ca := Ca) (Cns := Cns) hd0 hχ
  exact add_le_add (add_le_add this le_rfl) h2

end Z6
