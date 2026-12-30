module

public import Mathlib
public import Z6.Combinatorics.PivotalMonotone
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.Defs.EntryStanding
public import Z6.Defs.Frontier
public import Z6.Defs.Sec3
public import Z6.Defs.Sec5
public import Z6.Defs.Sec7
public import Z6.Defs.Sec8
public import Z6.External.Russo
public import Z6.Foundations.EntryParameters
import Z6.Proofs.TripleContactExponentGainsV2
import Z6.Assembly.NonseparatedTripleContactBounds
import Z6.Assembly.SeparatedTripleSourceFormula
import Z6.Assembly.PairContactInterpolationBounds
import Z6.Assembly.StoppedScaleWindow
import Z6.Assembly.TripleContactRemovePoissonCap
import Z6.Assembly.ScaleExponentLowerBound
import Z6.Proofs.PairNormalizedContactMomentOnHistory
import Z6.Assembly.MomentGenerator

/-! # Collecting powers in the triple-contact bound, five-input form -/

public section

open MeasureTheory UnitAddTorus Filter
open Classical
open scoped NNReal ENNReal Topology ComplexConjugate DiscreteConvolution

namespace Z6

set_option linter.unusedVariables false in
theorem triple_contact_exponent_gains_of_inputs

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
  exact triple_contact_exponent_gains_of_inputs_v2 h_separated_triple_damped_transport
    nonseparated_triple_contact_bounds (fun L hL β hβ => separated_triple_source_formula hL hβ)
    h_stopped_marked_energy_and_late_fourier pair_contact_interpolation_bounds
    stopped_scale_window triple_contact_remove_poisson_cap scale_exponent_lower_bound
    pair_normalized_contact_moment_on_history (fun L hL β hβ => moment_generator hL hβ)
    h_entry_coarse_early_regime_v2 h_entry_early_analytic_estimates
    h_entry_strict_variance_bounded_moments_and_quantitative_profiles δ M c₀ K K' hδ hc₀ hc₀₁

end Z6
