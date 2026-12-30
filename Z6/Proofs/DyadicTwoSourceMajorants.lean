module

public import Mathlib
public import Z6.Defs.Sec6
public import Z6.Defs.Frontier
public import Z6.Foundations.EntryParameters
public import Z6.Defs.Sec3
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.Defs.Sec5
public import Z6.Combinatorics.PivotalMonotone
public import Z6.External.Russo
public import Z6.Defs.EntryStanding
public import Z6.Foundations.RootedLaw
public import Z6.Defs.Sec8
public import Z6.Defs.Sec7
import Z6.Proofs.ClockStoppedMMassBoundAux
import Z6.Proofs.EntryCalibratedScalarSlopesAux2
import Z6.Proofs.LargeContactLowFrequencyCap
import Z6.Evolution.MarkResidualAndKernelIdentities
import Z6.Proofs.CriticalDistanceIntegralInLogTime
import Z6.Model.CriticalFinite
import Z6.Proofs.DyadicAttachmentRowMassOfInputsAux
import Z6.Proofs.DyadicTwoSourceMajorantsAux
import Z6.Proofs.DyadicTwoSourceMajorantsAux2
import Z6.Proofs.DyadicTwoSourceMajorantsAux4
import Z6.Spatial.ConditionalSecondHighDerivativeAux

/-! # Dyadic two-source majorants, conditional form -/

public section

open MeasureTheory UnitAddTorus Filter
open Classical
open scoped NNReal ENNReal Topology ComplexConjugate DiscreteConvolution

set_option linter.unusedVariables false

namespace Z6

theorem dyadic_two_source_majorants_of_inputs_v3
    (h_marked_kernel_positive_norm_split_v2 :
      ∀ (ε : ℝ) (hε : 0 < ε) (Cb CopAbs : ℝ) (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (hδ : δ ≤ 1e-8) (hc₀ : 0 < c₀) (hc₀1 : c₀ ≤ 1) (rowLoss rowDecay rowWindow rowPower rowWidth : ℝ),
            ∃ τe₀ > (0 : ℝ), ∀ τe : ℝ, 0 < τe → τe ≤ τe₀ →
            ∀ (Klook : ℝ) (profileOrder rowContactOrder rowMomentOrder rowTailOrder : ℕ)
              (Re ae rowRadius rowThreshold rowCut CI Cweak Cop Cprofile Cmark : ℝ) (Cform : ℕ → ℝ)
              (rowCutConst rowPairConst rowTailConst rowPivotalConst rowSourceConst rowTraceConst
                rowSplitConst rowEnvelopeConst : ℝ),
            ∃ C₀ > (0 : ℝ), ∃ C₁ > (0 : ℝ), ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → ∀ T : ℝ,
              EntryStanding L δ M c₀ K K' T
                  Cb CopAbs Klook profileOrder Cop Cprofile Cmark Cform CI Cweak τe Re ae
                  rowLoss rowDecay rowWindow rowPower rowWidth rowContactOrder rowMomentOrder rowTailOrder
                  rowRadius rowThreshold rowCut rowCutConst rowPairConst rowTailConst rowPivotalConst
                  rowSourceConst rowTraceConst rowSplitConst rowEnvelopeConst →
            ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
              entryS0 L ≤ flowTime L β → flowTime L β ≤ T →
              let cut := {θ : UnitAddTorus (Fin 6) | torusFreqNorm θ * corrLength L β ≤
                flowLambda L β ^ (-(1/8) : ℝ)}
              let low (x : Fin 6 → ℤ) :=
                min (markedKernel L β x) ‖∫ θ in cut, markedKernelHat L β θ * conj (mFourier x θ)‖
              (∀ x, IntegrableOn (fun θ => markedKernelHat L β θ * conj (mFourier x θ)) cut ∧
                0 ≤ low x ∧ low x ≤ markedKernel L β x) ∧
                scaledNorm L β 3 low ≤ ENNReal.ofReal (C₀ * flowLambda L β ^ (-ε / 8)) ∧
                scaledNorm L β 2 (fun x => markedKernel L β x - low x) ≤
                  ENNReal.ofReal (C₁ * flowLambda L β ^ (7 / 100 : ℝ)))
    (h_dyadic_deleted_source_block_bounds :
      ∀ (W : ℝ) (hW : 0 < W) (P : ℝ) (hP : 0 < P) (Cb CopAbs : ℝ) (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (hδ : δ ≤ 1e-8) (hc₀ : 0 < c₀) (hc₀1 : c₀ ≤ 1) (rowLoss rowDecay rowWindow rowPower rowWidth : ℝ),
            ∃ τe₀ > (0 : ℝ), ∀ τe : ℝ, 0 < τe → τe ≤ τe₀ →
            ∀ (Klook : ℝ) (profileOrder rowContactOrder rowMomentOrder rowTailOrder : ℕ)
              (Re ae rowRadius rowThreshold rowCut CI Cweak Cop Cprofile Cmark : ℝ) (Cform : ℕ → ℝ)
              (rowCutConst rowPairConst rowTailConst rowPivotalConst rowSourceConst rowTraceConst
                rowSplitConst rowEnvelopeConst : ℝ),
            ∃ C > (0 : ℝ), ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → ∀ T : ℝ,
              EntryStanding L δ M c₀ K K' T
                  Cb CopAbs Klook profileOrder Cop Cprofile Cmark Cform CI Cweak τe Re ae
                  rowLoss rowDecay rowWindow rowPower rowWidth rowContactOrder rowMomentOrder rowTailOrder
                  rowRadius rowThreshold rowCut rowCutConst rowPairConst rowTailConst rowPivotalConst
                  rowSourceConst rowTraceConst rowSplitConst rowEnvelopeConst →
            ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
              entryS0 L ≤ flowTime L β → flowTime L β ≤ T →
            let x := chiReal L β
              let v₀ := flowLambda L β ^ W
              let x₀ := v₀ * x
              ∃ B : ℝ → ℝ≥0, B x = β ∧ ContinuousOn B (Set.Icc x₀ x) ∧
                (∀ y ∈ Set.Icc x₀ x, B y ≤ β ∧ chiReal L (B y) = y ∧
                  entryS0 L / 2 ≤ flowTime L (B y)) ∧
                let τ := fun (U : Finset (Fin 6 → ℤ)) (u v : (Fin 6 → ℤ)) y =>
                  (twoPointOff L (B y) U u v).toReal
                let σ := fun (U : Finset (Fin 6 → ℤ)) (u v : (Fin 6 → ℤ)) y => sigmaOff L (B y) U u v
                let H := fun y => Real.log (1 / flowLambda L (B y))
                let a := fun U u v y => if τ U u v y = 0 then 0
                  else min ((H y ^ 2)⁻¹) (y * σ U u v y / τ U u v y)
                let b := fun U u v y => σ U u v y - a U u v y * τ U u v y / y
                let E := fun U u v y => Real.exp (∫ z in y..x, a U u v z / z)
                ∃ err : Finset (Fin 6 → ℤ) → (Fin 6 → ℤ) → ℝ → (Fin 6 → ℤ) → ℝ,
                let major := fun u v y => C * H y ^ 4 * markedKernel L (B y) (v - u)
                (∀ (U : Finset (Fin 6 → ℤ)) u y, y ∈ Set.Icc x₀ x →
                  (∀ v, 0 ≤ err U u y v) ∧ scaledNorm L (B y) 2 (err U u y) ≤
                    ENNReal.ofReal (C * flowLambda L (B y) ^ P)) ∧
                (∀ (U : Finset (Fin 6 → ℤ)) u v y, y ∈ Set.Icc x₀ x →
                  0 ≤ b U u v y ∧ b U u v y ≤ σ U u v y ∧
                  b U u v y ≤ major u v y + err U u y v ∧
                  σ U u v y ≤ τ U u v y / (y * H y ^ 2) + major u v y + err U u y v) ∧
                (∀ z ∈ Set.Icc x₀ x,
                  ∃ k : (Fin 6 → ℤ) → ℝ, (∀ v, 0 ≤ k v) ∧
                    eLpNorm k 1 Measure.count + scaledNorm L (B z) 2 k ≤
                      ENNReal.ofReal (C * (H x) ^ 4 * z) ∧
                    ∀ l ∈ Set.Icc (max x₀ (z / 2)) z, ∀ (U : Finset (Fin 6 → ℤ)) u v,
                    let good := fun y => b U u v y * (major u v y / (major u v y + err U u y v))
                    let block := ∫ y in l..z, E U u v y * b U u v y
                    IntervalIntegrable (fun y => E U u v y * b U u v y) volume l z ∧
                    IntervalIntegrable (fun y => E U u v y * good y) volume l z ∧
                    0 ≤ block ∧ block ≤ 2 * (τ U u v z - τ U u v l) ∧
                    2 * (τ U u v z - τ U u v l) ≤ 2 * τ U u v z ∧
                    (∫ y in l..z, E U u v y * good y) ≤ k (v - u)))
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
    (h_entry_coarse_early_regime :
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
                twoPointMoment L β (2 * m) ≤ Cm * corrLength L β ^ (2 * m)))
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
    (k cSrc : ℝ) (hk : 0 < k) (hc : 0 < cSrc) (ς : ℝ) (hς : 0 < ς)
    (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (hδ : δ ≤ 1e-8) (hc₀ : 0 < c₀) (hc₀₁ : c₀ ≤ 1) :
    ∃ C : ℝ, 0 < C ∧ ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → ∀ T : ℝ,
      EntryHistory L δ M c₀ K K' T →
      ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L → entryS0 L ≤ flowTime L β →
        flowTime L β ≤ T →
        let χ := chiReal L β
        let d := flowLambda L β
        let qPart (i : Fin 2) (b : ℝ≥0) (x : Fin 6 → ℤ) :=
          let cut := {θ : UnitAddTorus (Fin 6) | torusFreqNorm θ * corrLength L b ≤
            flowLambda L b ^ (-(1/8) : ℝ)}
          let low := min (markedKernel L b x) ‖∫ θ in cut, markedKernelHat L b θ * conj (mFourier x θ)‖
          if i = 0 then low else markedKernel L b x - low
        let x₀ := d ^ k * χ
        ∀ atχ : ℝ → ℝ≥0, (∀ s ∈ Set.Icc x₀ χ, atχ s ≤ β ∧ chiReal L (atχ s) = s) →
        let H (s : ℝ) := Real.log (1 / flowLambda L (atχ s))
        let τ (s : ℝ) (A : Finset (Fin 6 → ℤ)) (x y : Fin 6 → ℤ) :=
          (twoPointOff L (atχ s) A x y).toReal
        let coeff (s : ℝ) (A : Finset (Fin 6 → ℤ)) (x y : Fin 6 → ℤ) :=
          if τ s A x y = 0 then 0 else min ((H s ^ 2)⁻¹)
            (s * sigmaOff L (atχ s) A x y / τ s A x y)
        let source (s : ℝ) (A : Finset (Fin 6 → ℤ)) (x y : Fin 6 → ℤ) :=
          sigmaOff L (atχ s) A x y - coeff s A x y * τ s A x y / s
        let factor (s : ℝ) (A : Finset (Fin 6 → ℤ)) (x y : Fin 6 → ℤ) :=
          Real.exp (∫ r in s..χ, coeff r A x y / r)
        (∀ s ∈ Set.Icc x₀ χ, ∀ A x y, IntervalIntegrable (fun r => coeff r A x y / r) volume s χ) ∧
        (∀ s ∈ Set.Icc x₀ χ, ∀ x : Fin 6 → ℤ,
          IntegrableOn (fun θ => markedKernelHat L (atχ s) θ * conj (mFourier x θ))
            {θ | torusFreqNorm θ * corrLength L (atχ s) ≤ flowLambda L (atχ s) ^ (-(1/8) : ℝ)}) ∧
        let good (i : Fin 2) (s : ℝ) (x : Fin 6 → ℤ) := cSrc * H s ^ 4 * qPart i (atχ s) x
        ∀ err : ℝ → Finset (Fin 6 → ℤ) → (Fin 6 → ℤ) → (Fin 6 → ℤ) → ℝ,
          (∀ A x y, AEMeasurable (fun s => err s A x y) (volume.restrict (Set.Icc x₀ χ))) →
          (∀ s ∈ Set.Icc x₀ χ, ∀ A x y, 0 ≤ err s A x y ∧
            source s A x y ≤ good 0 s (y-x) + good 1 s (y-x) + err s A x y) →
          ∀ z ∈ Set.Icc x₀ χ,
          let u := z/χ
          let block := Set.Icc (max x₀ (z/2)) z
          let mass (A : Finset (Fin 6 → ℤ)) (x y : Fin 6 → ℤ) (s : ℝ) :=
            factor s A x y * source s A x y / χ
          let ρ (i : Fin 2) (A : Finset (Fin 6 → ℤ)) (x y : Fin 6 → ℤ) :=
            ∫⁻ s in block, ENNReal.ofReal (mass A x y s *
              good i s (y-x) / (good 0 s (y-x) + good 1 s (y-x) + err s A x y))
          let major (i : Fin 2) (x : Fin 6 → ℤ) :=
            ∫⁻ s in block, ENNReal.ofReal (2 * good i s x / χ)
          let errRow (A : Finset (Fin 6 → ℤ)) (x y : Fin 6 → ℤ) :=
            ∫⁻ s in block, ENNReal.ofReal (mass A x y s * err s A x y /
              (good 0 s (y-x) + good 1 s (y-x) + err s A x y))
          (∀ A x y, ρ 0 A x y + ρ 1 A x y + errRow A x y =
            ∫⁻ s in block, ENNReal.ofReal (mass A x y s)) ∧
          (∀ A x y, ρ 0 A x y + ρ 1 A x y + errRow A x y ≤
            ENNReal.ofReal (2 * τ z A x y / χ)) ∧
          (∀ i A x y, ρ i A x y ≤ major i (y-x)) ∧
          (∀ i, (∑' x, major i x) ≤ ENNReal.ofReal (C * Real.log (1/d) ^ 4 * u)) ∧
          scaledNorm L β 3 (fun x => (major 0 x).toReal) ≤
            ENNReal.ofReal (C * Real.log (1/d) ^ 4 * d ^ (-ς/8) / u) ∧
          scaledNorm L β 2 (fun x => (major 1 x).toReal) ≤
            ENNReal.ofReal (C * Real.log (1/d) ^ 4 * d ^ (7/100 : ℝ) / Real.sqrt u) := by
  -- The scale window at W = k.
  obtain ⟨cw, hcw, Ct, hCt, Cw, hCw, Ca, hCa, Lw, hwin⟩ :=
    h_stopped_scale_window k 1 hk.le one_pos δ M c₀ K K' hc₀ hc₀₁
  
  have hcoarse : ∃ B D c : ℝ, 0 < c ∧ ∃ L₀ : ℕ, ∀ L ≥ L₀,
      EntryEarlyG B L ∧ EntryBoundedEnergy B D L ∧ EntryWeakThreeHalves B D L ∧
      ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L → B * entryR L ≤ flowTime L β →
        flowTime L β ≤ entryS0 L → c * entryJ L ≤ flowLambda L β := by
    obtain ⟨Cb, C, c, _, _, hc, L₀, _, hco, -⟩ := h_entry_coarse_early_regime
    refine ⟨Cb, C, c, hc, L₀, fun L hL => ?_⟩
    obtain ⟨hg, hi, hw, hbase⟩ := hco L hL
    exact ⟨hg, hi, hw, fun β hb ht hs => (hbase β hb ht hs).2.2.2.2.2.2.2.1⟩
  have hrows : ∀ τ > (0 : ℝ), ∃ R a cut D : ℝ, 0 < R ∧ 0 < a ∧
      ∃ L₀ : ℕ, ∀ L ≥ L₀, EntryEarlyRows 1 1 τ 1 1 1 1 1 0 R a cut D D D D D D D D L := by
    intro τ hτ
    obtain ⟨Cabs, _, hA⟩ := h_entry_early_analytic_estimates
    obtain ⟨Cb, C, radius, a, cut, A, _, _, hrad, ha, _, _, L₀, _, hL⟩ :=
      hA 1 1 τ 1 1 1 0 0 1 1 0 0 0 one_pos one_pos hτ one_pos one_pos one_pos le_rfl le_rfl
        le_rfl le_rfl
    exact ⟨radius, a, cut, C, hrad, ha, L₀, fun L hL' => (hL L hL').2.1⟩
  have hprofiles : ∃ B Abs P Q : ℝ, ∃ F : ℕ → ℝ, ∃ L₀ : ℕ, ∀ L ≥ L₀,
      EntryOperatorProfiles B Abs 0 P L ∧ EntryCycleProfiles 0 0 P Q F L := by
    obtain ⟨Cb, c, Ce', Cabs, _, _, _, _, hS⟩ :=
      h_entry_strict_variance_bounded_moments_and_quantitative_profiles
    obtain ⟨Cprof, Cmark, _, _, Cform, Cmom, hε⟩ := hS 0 0 0 le_rfl
    obtain ⟨L₀, _, hL⟩ := hε 1 one_pos
    exact ⟨Cb, Cabs, Cprof, Cmark, Cform, L₀,
      fun L hL' => ⟨(hL L hL').2.2.2.2.1, (hL L hL').2.2.2.2.2.1⟩⟩
  obtain ⟨Cb, CopAbs, hsup⟩ := Auxiliary1401.supply hcoarse hrows hprofiles
  obtain ⟨τ1, hτ1, hv2⟩ := h_marked_kernel_positive_norm_split_v2 ς hς Cb CopAbs δ M c₀ K K'
    hδ hc₀ hc₀₁ 1 1 1 1 1
  obtain ⟨τ2, hτ2, hbb⟩ := h_dyadic_deleted_source_block_bounds k hk 1 one_pos Cb CopAbs
    δ M c₀ K K' hδ hc₀ hc₀₁ 1 1 1 1 1
  obtain ⟨R, a, cut, CI, Cweak, Cop, Cprofile, Cmark, Cform, Crow, Ls, hst⟩ :=
    hsup (min τ1 τ2) (lt_min hτ1 hτ2)
  obtain ⟨C₀, hC₀, C₁, hC₁, Lv, hv⟩ := hv2 (min τ1 τ2) (lt_min hτ1 hτ2) (min_le_left _ _)
    0 0 1 1 0 R a R a cut CI Cweak Cop Cprofile Cmark Cform Crow Crow Crow Crow Crow Crow
    Crow Crow
  obtain ⟨CB, hCB, LB, hB⟩ := hbb (min τ1 τ2) (lt_min hτ1 hτ2) (min_le_right _ _)
    0 0 1 1 0 R a R a cut CI Cweak Cop Cprofile Cmark Cform Crow Crow Crow Crow Crow Crow
    Crow Crow
  -- The concrete split at entry-window history times (below s₀).
  obtain ⟨A0, hA0, A1, hA1, Le, hearly⟩ : ∃ A0 > (0 : ℝ), ∃ A1 > (0 : ℝ), ∃ Le : ℕ, ∀ L ≥ Le,
      ∀ b : ℝ≥0, (b : ℝ≥0∞) < criticalIntensity L → 0 < (b : ℝ) →
      entryS0 L / 2 ≤ flowTime L b →
      flowTime L b ≤ entryS0 L → c₀ * entryJ L ≤ flowLambda L b → flowLambda L b ≤ 1 →
      Auxiliary2527.SplitBounds L b ς A0 A1 := by
    set dd : ℝ := min (ς / 2) (1 / 10) with hdd
    have hdd0 : 0 < dd := lt_min (by positivity) (by norm_num)
    have hdd1 : dd ≤ 1 / 10 := min_le_right _ _
    have hdde : 2 * dd ≤ ς := by linarith [min_le_left (ς / 2) (1 / 10)]
    obtain ⟨D₁, hD₁, hprof1⟩ := Auxiliary2527.profile_bound (e := -2 - dd) (q := 3 / 2)
      (by norm_num) (by nlinarith)
    obtain ⟨D₂, hD₂, hprof2⟩ := Auxiliary2527.profile_bound (e := -(7 / 5) + dd) (q := 2)
      (by norm_num) (by nlinarith)
    obtain ⟨Cabs, _, hA⟩ := h_entry_early_analytic_estimates
    obtain ⟨_, Cr, _, _, _, _, _, hCr, _, _, _, _, Lr, hLr1, hLr⟩ :=
      hA 1 dd 1 1 1 1 0 0 1 1 0 0 0 one_pos hdd0 one_pos one_pos one_pos one_pos le_rfl le_rfl
        le_rfl le_rfl
    obtain ⟨Lj1, hLj1⟩ := eventually_atTop.mp (Auxiliary603.tendsto_entryJ.eventually
      (gt_mem_nhds (show (0 : ℝ) < 1 by norm_num)))
    refine ⟨Cr * c₀⁻¹ * (17 * 2 ^ (2 * dd)) * D₁, by positivity,
      Real.sqrt Cr * c₀⁻¹ + 17 * Cr * D₂, by positivity, max Lr Lj1, ?_⟩
    intro L hL b hb hb0 hs2 hs0 hlam hlam1
    have hLr' : Lr ≤ L := (le_max_left _ _).trans hL
    have hL1 : 1 ≤ L := hLr1.trans hLr'
    have hj := entryJ_pos hL1
    have hj1 : entryJ L ≤ 1 := (hLj1 L ((le_max_right _ _).trans hL)).le
    have hξ := Auxiliary92.corrLength_pos hL1 hb0 hb
    have hS0 := Auxiliary269.one_le_entryS0 hL1
    obtain ⟨-, -, htail, -, -, -, henv, -⟩ := (hLr L hLr').2.1 b hb (by linarith) hs0
    exact Auxiliary2527.early_split hL1 hb hdd0 hdd1 hdde hc₀ hc₀₁ hCr hCr hj hj1 hlam hlam1
      (fun θ => (henv θ).2.1) htail (hprof1 L b hξ) (hprof2 L b hξ) hD₂.le
  -- Smallness of the stopped scale.
  set dsm : ℝ := min (min (1 / 4) (c₀ ^ 2)) (min (Real.exp (-(6 * k))) (1 / (16 * Cw ^ 2)))
    with hdsm
  have hdsm0 : 0 < dsm := lt_min (lt_min (by norm_num) (by positivity))
    (lt_min (Real.exp_pos _) (by positivity))
  obtain ⟨Lj, hLj⟩ := eventually_atTop.mp ((Auxiliary603.tendsto_entryJ.const_mul c₀⁻¹).eventually
    (gt_mem_nhds (show c₀⁻¹ * 0 < dsm by rw [mul_zero]; exact hdsm0)))
  set A0' := max A0 C₀
  set A1' := max A1 C₁
  refine ⟨256 * cSrc * (1 + A0' * c₀ ^ (-ς / 4) + A1'), by positivity,
    max (max (max Lw Ls) (max Lv LB)) (max (max Le Lj) 1), ?_⟩
  intro L hL T hH β hβ hs hT χ d qPart x₀ atχ hatχ Hs τ coeff source factor
  simp only [max_le_iff] at hL
  obtain ⟨⟨⟨hLw, hLs⟩, hLv, hLB⟩, ⟨hLe, hLj'⟩, hL1⟩ := hL
  have hβc : ENNReal.ofReal (β : ℝ) < criticalIntensity L := by simpa using hβ
  obtain ⟨hβhalf, hdj⟩ := Auxiliary269.lambda_le_of_stopped hL1 hH hβ hs hT
  have hd0 : 0 < d := flowLambda_pos hL1 (by linarith) hβc
  have hdsm' : d ≤ dsm := hdj.trans (hLj L hLj').le
  have hd14 : d ≤ 1 / 4 := hdsm'.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hdc : d ≤ c₀ ^ 2 := hdsm'.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hdk : d ≤ Real.exp (-(6 * k)) := hdsm'.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hdw : d ≤ 1 / (16 * Cw ^ 2) := hdsm'.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hχ0 : 0 < χ := chiReal_pos hβc
  have hx0 : 0 < x₀ := mul_pos (Real.rpow_pos_of_pos hd0 _) hχ0
  have hx0χ : x₀ ≤ χ := mul_le_of_le_one_left hχ0.le
    (Real.rpow_le_one hd0.le (hd14.trans (by norm_num)) hk.le)
  have hlog2 : 0 < Real.log (1 / (2 * d)) :=
    Real.log_pos (by rw [lt_div_iff₀ (by positivity)]; linarith)
  -- The block-bounds input at this scale.
  obtain ⟨Bc, -, hBcont, hBfacts, hrest⟩ := hB L hLB T (hst L hLs δ M c₀ K K' T hH) β hβ hs hT
  have hcrit : (β : ℝ) < (criticalIntensity L).toReal :=
    ENNReal.toReal_strict_mono (criticalIntensity_lt_top L hL1).ne hβ
  have hchart : ∀ s ∈ Set.Icc x₀ χ, atχ s = Bc s := by
    intro s hs'
    obtain ⟨h1, h2⟩ := hatχ s hs'
    obtain ⟨h3, h4, -⟩ := hBfacts s hs'
    have hinj := (Auxiliary745.chi_strictMonoOn hL1).1.injOn
    exact NNReal.coe_injective (hinj ⟨(atχ s).coe_nonneg, (NNReal.coe_le_coe.mpr h1).trans_lt hcrit⟩
      ⟨(Bc s).coe_nonneg, (NNReal.coe_le_coe.mpr h3).trans_lt hcrit⟩ (h2.trans h4.symm))
  -- Per-scale facts on the history.
  obtain ⟨-, blk2, blk3⟩ := hwin L hLw T hH
  obtain ⟨-, -, hmono, hgapw, -⟩ := blk2 β hβ hs hT
  have hε : Cw * d * Real.log (1 / d) ≤ 1 / 2 := Auxiliary2527.eps_small hCw hd0 hdw
  have hc2 : c₀ ^ 2 ≤ 1 := pow_le_one₀ hc₀.le hc₀₁
  have hcd : c₀ ^ 2 * d ≤ c₀ * entryJ L := by
    have h1 : c₀ * d ≤ entryJ L := by
      have h2 := mul_le_mul_of_nonneg_left hdj hc₀.le
      rwa [← mul_assoc, mul_inv_cancel₀ hc₀.ne', one_mul] at h2
    calc c₀ ^ 2 * d = c₀ * (c₀ * d) := by ring
      _ ≤ c₀ * entryJ L := mul_le_mul_of_nonneg_left h1 hc₀.le
  have hcd0 : 0 < c₀ ^ 2 * d := mul_pos (pow_pos hc₀ 2) hd0
  have key : ∀ s ∈ Set.Icc x₀ χ,
      (atχ s : ℝ≥0∞) < criticalIntensity L ∧ entryS0 L / 2 ≤ flowTime L (atχ s) ∧
      c₀ ^ 2 * d ≤ flowLambda L (atχ s) ∧ flowLambda L (atχ s) ≤ 2 * d ∧
      0 < corrLength L (atχ s) ∧ corrLength L β ^ 2 ≤ 2 * (χ / s) * corrLength L (atχ s) ^ 2 ∧
      Auxiliary2527.SplitBounds L (atχ s) ς A0' A1' := by
    intro s hs'
    obtain ⟨hab, hchi⟩ := hatχ s hs'
    obtain ⟨-, -, hft⟩ := hBfacts s hs'
    rw [← hchart s hs'] at hft
    have hb : (atχ s : ℝ≥0∞) < criticalIntensity L :=
      lt_of_le_of_lt (by exact_mod_cast hab) hβ
    have hs0 : 0 < s := hx0.trans_le hs'.1
    have hftb : flowTime L (atχ s) = Real.log s := by rw [flowTime, hchi]
    have hftT : flowTime L (atχ s) ≤ T := by
      rw [hftb]
      exact (Real.log_le_log hs0 hs'.2).trans hT
    have hb0 : 0 < (atχ s : ℝ) := by
      have h3 := (blk3 (atχ s) hb hft hftT).1
      linarith
    have hgap : flowTime L β - flowTime L (atχ s) ≤ k * Real.log (1 / d) := by
      rw [hftb]
      exact Auxiliary2527.gap_le hχ0 hd0 hs'.1
    obtain ⟨hl2, -, hxi, -⟩ := hgapw (atχ s) hab hgap
    have hlam_lo : c₀ ^ 2 * d ≤ flowLambda L (atχ s) := by
      by_cases hge : entryS0 L ≤ flowTime L (atχ s)
      · exact (mul_le_of_le_one_left hd0.le hc2).trans (hmono (atχ s) hab hge).2.2.2
      · obtain ⟨-, hcj, -⟩ := hH.2 (atχ s) hb hft (le_of_not_ge hge)
        exact hcd.trans hcj
    have hl0 : 0 < flowLambda L (atχ s) := hcd0.trans_le hlam_lo
    have hξb : 0 < corrLength L (atχ s) := Auxiliary92.corrLength_pos hL1 hb0 hb
    refine ⟨hb, hft, hlam_lo, hl2, hξb, ?_, ?_⟩
    · have hXb : 0 ≤ xiSqReal L (atχ s) := by
        unfold xiSqReal chiReal
        positivity
      have hXβ : 0 ≤ xiSqReal L β := by
        unfold xiSqReal chiReal
        positivity
      rw [corrLength, corrLength, Real.sq_sqrt hXβ, Real.sq_sqrt hXb]
      have he : Real.exp (-(flowTime L β - flowTime L (atχ s))) = s / χ := by
        rw [hftb, neg_sub, Real.exp_sub, Real.exp_log hs0,
          show flowTime L β = Real.log χ from rfl, Real.exp_log hχ0]
      rw [he] at hxi
      exact Auxiliary2527.xi_compare hXβ hs0 hχ0 hε hxi
    · by_cases hge : entryS0 L ≤ flowTime L (atχ s)
      · obtain ⟨-, hn0, hn1⟩ := hv L hLv T (hst L hLs δ M c₀ K K' T hH) (atχ s) hb hge hftT
        exact Auxiliary2527.splitBounds_mono (le_max_right _ _) (le_max_right _ _) hl0.le
          (Auxiliary2527.splitBounds_iff.mpr ⟨hn0, hn1⟩)
      · obtain ⟨-, hcj, -⟩ := hH.2 (atχ s) hb hft (le_of_not_ge hge)
        have hle1 : flowLambda L (atχ s) ≤ 1 := by linarith
        exact Auxiliary2527.splitBounds_mono (le_max_left _ _) (le_max_left _ _) hl0.le
          (hearly L hLe (atχ s) hb hb0 hft (le_of_not_ge hge) hcj hle1)
  have hHs : ∀ s ∈ Set.Icc x₀ χ, Real.log (1 / (2 * d)) ≤ Hs s ∧ Hs s ≤ 2 * Real.log (1 / d) := by
    intro s hs'
    obtain ⟨-, -, hlo, hhi, -⟩ := key s hs'
    have hl0 : 0 < flowLambda L (atχ s) := lt_of_lt_of_le (by positivity) hlo
    refine ⟨Real.log_le_log (by positivity) (one_div_le_one_div_of_le hl0 hhi), ?_⟩
    rw [← Real.log_rpow (by positivity), show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num,
      Real.rpow_natCast]
    refine Real.log_le_log (by positivity) ?_
    rw [div_pow, one_pow, div_le_div_iff₀ hl0 (by positivity), one_mul]
    calc d ^ 2 = d * d := sq d
      _ ≤ c₀ ^ 2 * d := mul_le_mul_of_nonneg_right hdc hd0.le
      _ ≤ _ := by rw [one_mul]; exact hlo
  -- Measurability on the history (in the time variable).
  have hφ : AEMeasurable atχ (volume.restrict (Set.Icc x₀ χ)) :=
    (hBcont.aemeasurable measurableSet_Icc).congr
      ((ae_restrict_mem measurableSet_Icc).mono fun s hs' => (hchart s hs').symm)
  have hmeasQ : ∀ i x, AEMeasurable (fun s => qPart i (atχ s) x)
      (volume.restrict (Set.Icc x₀ χ)) := fun i x =>
    (Auxiliary2527.meas_qPart L i x).comp_aemeasurable hφ
  have hmeasH : AEMeasurable Hs (volume.restrict (Set.Icc x₀ χ)) :=
    (Real.measurable_log.comp (measurable_const.div
      ((Auxiliary2527.meas_lambda L).comp NNReal.continuous_coe.measurable))).comp_aemeasurable hφ
  have hmeasC : ∀ A x y, AEMeasurable (fun r => coeff r A x y)
      (volume.restrict (Set.Icc x₀ χ)) := fun A x y => Auxiliary2527.aemeas_coeff hφ A x y
  have hmeasSrc : ∀ A x y, AEMeasurable (fun r => source r A x y)
      (volume.restrict (Set.Icc x₀ χ)) := fun A x y => Auxiliary2527.aemeas_source hφ A x y
  have hσ : ∀ r ∈ Set.Icc x₀ χ, ∀ A x y, 0 ≤ sigmaOff L (atχ r) A x y := by
    intro r hr A x y
    have hmono : MonotoneOn (fun b : ℝ => (twoPointOff L b.toNNReal A x y).toReal)
        (Set.Ici 0) := fun a _ b _ hab =>
      ENNReal.toReal_mono (ne_top_of_le_ne_top ENNReal.one_ne_top prob_le_one)
        (Auxiliary2098.twoPointOff_mono L (Real.toNNReal_le_toNNReal hab) A x y)
    have hc : ENNReal.ofReal ((atχ r : ℝ)) < criticalIntensity L := by
      simpa using (key r hr).1
    exact div_nonneg hmono.derivWithin_nonneg (mul_nonneg (flowG_nonneg hc) (sq_nonneg _))
  set Kc : ℝ := (Real.log (1 / (2 * d)) ^ 2)⁻¹ with hKc
  have hcoeff : ∀ r ∈ Set.Icc x₀ χ, ∀ A x y, 0 ≤ coeff r A x y ∧ coeff r A x y ≤ Kc := by
    intro r hr A x y
    have hr0 : 0 < r := hx0.trans_le hr.1
    have hHr := hHs r hr
    have hτ0 : 0 ≤ τ r A x y := ENNReal.toReal_nonneg
    by_cases h0 : τ r A x y = 0
    · simp only [coeff, h0, ite_true]
      exact ⟨le_rfl, by positivity⟩
    · simp only [coeff, h0, ite_false]
      refine ⟨le_min (inv_nonneg.mpr (sq_nonneg _)) (div_nonneg (mul_nonneg hr0.le
        (hσ r hr A x y)) hτ0), (min_le_left _ _).trans ?_⟩
      exact inv_anti₀ (by positivity) (pow_le_pow_left₀ hlog2.le hHr.1 2)
  have hconjA : ∀ s ∈ Set.Icc x₀ χ, ∀ A x y,
      IntervalIntegrable (fun r => coeff r A x y / r) volume s χ := by
    intro s hs' A x y
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le hs'.2]
    have hsub : Set.Icc s χ ⊆ Set.Icc x₀ χ := Set.Icc_subset_Icc_left hs'.1
    have : IsFiniteMeasure (volume.restrict (Set.Icc s χ)) :=
      isFiniteMeasure_restrict.mpr measure_Icc_lt_top.ne
    refine Integrable.of_bound ?_ (Kc / x₀) ?_
    · exact (((hmeasC A x y).div aemeasurable_id).mono_measure
        (Measure.restrict_mono hsub le_rfl)).aestronglyMeasurable
    · filter_upwards [ae_restrict_mem measurableSet_Icc] with r hr
      have hr' := hsub hr
      have hr0 : 0 < r := hx0.trans_le hr'.1
      obtain ⟨h1, h2⟩ := hcoeff r hr' A x y
      rw [Real.norm_of_nonneg (div_nonneg h1 hr0.le)]
      calc coeff r A x y / r ≤ Kc / r := div_le_div_of_nonneg_right h2 hr0.le
        _ ≤ Kc / x₀ := div_le_div_of_nonneg_left (by positivity) hx0 hr'.1
  have hconjB : ∀ s ∈ Set.Icc x₀ χ, ∀ x : Fin 6 → ℤ,
      IntegrableOn (fun θ => markedKernelHat L (atχ s) θ * conj (mFourier x θ))
        {θ | torusFreqNorm θ * corrLength L (atχ s) ≤ flowLambda L (atχ s) ^ (-(1/8) : ℝ)} := by
    intro s hs' x
    have hb := (key s hs').1
    obtain ⟨hsum, -⟩ := Auxiliary75.marked_mass hb
    have hc := (Auxiliary269.fourier_facts (markedKernel L (atχ s)) (fun z => div_nonneg
      ENNReal.toReal_nonneg ENNReal.toReal_nonneg) hsum).2.1
    have he : markedKernelHat L (atχ s) =
        fun θ => ∑' z, (markedKernel L (atχ s) z : ℂ) * mFourier z θ := by
      funext θ
      simp only [markedKernelHat, smul_eq_mul]
    have hcont : Continuous (fun θ => markedKernelHat L (atχ s) θ * conj (mFourier x θ)) := by
      refine Continuous.mul ?_ (Complex.continuous_conj.comp (mFourier x).continuous)
      rw [he]
      exact hc
    exact (hcont.integrable_of_hasCompactSupport (.of_compactSpace _)).integrableOn
  have hmF : ∀ A x y, AEMeasurable (fun s => factor s A x y) (volume.restrict (Set.Icc x₀ χ)) := by
    intro A x y
    have hI := (intervalIntegrable_iff_integrableOn_Icc_of_le hx0χ).mp
      (hconjA x₀ ⟨le_rfl, hx0χ⟩ A x y)
    rw [← Set.uIcc_of_le hx0χ] at hI
    have hcont := intervalIntegral.continuousOn_primitive_interval_left hI
    rw [Set.uIcc_of_le hx0χ] at hcont
    exact (Real.continuous_exp.comp_continuousOn hcont).aemeasurable measurableSet_Icc
  -- The bound on the integrating factor.
  have hfactor : ∀ s ∈ Set.Icc x₀ χ, ∀ A x y, 0 < factor s A x y ∧ factor s A x y ≤ 2 := by
    intro s hs' A x y
    have hs0 : 0 < s := hx0.trans_le hs'.1
    refine ⟨Real.exp_pos _, ?_⟩
    refine Auxiliary2527.factor_le_two (f := fun r => coeff r A x y / r) hs0 hs'.2 hk hd0 hd14 hdk
      (hconjA s hs' A x y) (fun r hr => ?_) (Auxiliary2527.gap_le hχ0 hd0 hs'.1)
    have hr' : r ∈ Set.Icc x₀ χ := ⟨hs'.1.trans hr.1, hr.2⟩
    exact div_le_div_of_nonneg_right (hcoeff r hr' A x y).2 (hx0.trans_le hr'.1).le
  -- The block-bounds input in the variables of the target.
  obtain ⟨errB, -, hbnds, hzs⟩ := hrest
  let cf (φ : ℝ → ℝ≥0) (A : Finset (Fin 6 → ℤ)) (x y : Fin 6 → ℤ) (r : ℝ) : ℝ :=
    if (twoPointOff L (φ r) A x y).toReal = 0 then 0 else
      min ((Real.log (1 / flowLambda L (φ r)) ^ 2)⁻¹)
        (r * sigmaOff L (φ r) A x y / (twoPointOff L (φ r) A x y).toReal)
  have hcf : ∀ r ∈ Set.Icc x₀ χ, ∀ A x y, cf atχ A x y r = cf Bc A x y r := by
    intro r hr A x y
    simp only [cf]
    rw [hchart r hr]
  have hS0 : ∀ s ∈ Set.Icc x₀ χ, ∀ A x y, 0 ≤ source s A x y := by
    intro s hs' A x y
    have h := (hbnds A x y s hs').1
    show 0 ≤ sigmaOff L (atχ s) A x y - cf atχ A x y s * (twoPointOff L (atχ s) A x y).toReal / s
    rw [hcf s hs' A x y, hchart s hs']
    exact h
  have hFS : ∀ s ∈ Set.Icc x₀ χ, ∀ A x y, factor s A x y * source s A x y =
      Real.exp (∫ w in s..χ, cf Bc A x y w / w) *
        (sigmaOff L (Bc s) A x y - cf Bc A x y s * (twoPointOff L (Bc s) A x y).toReal / s) := by
    intro s hs' A x y
    have hint : (∫ w in s..χ, cf atχ A x y w / w) = ∫ w in s..χ, cf Bc A x y w / w := by
      refine intervalIntegral.integral_congr (fun w hw => ?_)
      rw [Set.uIcc_of_le hs'.2] at hw
      rw [hcf w ⟨hs'.1.trans hw.1, hw.2⟩ A x y]
    have h1 : factor s A x y = Real.exp (∫ w in s..χ, cf atχ A x y w / w) := rfl
    have h2 : source s A x y = sigmaOff L (atχ s) A x y -
        cf atχ A x y s * (twoPointOff L (atχ s) A x y).toReal / s := rfl
    rw [h1, h2, hint, hcf s hs' A x y, hchart s hs']
  have hblk : ∀ z ∈ Set.Icc x₀ χ, ∀ A x y,
      IntervalIntegrable (fun s => factor s A x y * source s A x y) volume (max x₀ (z / 2)) z ∧
      (∫ s in (max x₀ (z / 2))..z, factor s A x y * source s A x y) ≤ 2 * τ z A x y := by
    intro z hz A x y
    have hlz : max x₀ (z / 2) ≤ z := max_le hz.1 (by linarith [hx0.trans_le hz.1])
    obtain ⟨kk, -, -, hl⟩ := hzs z hz
    obtain ⟨hI, -, -, hle, hle2, -⟩ := hl (max x₀ (z / 2)) ⟨le_rfl, hlz⟩ A x y
    have hsub : ∀ s ∈ Set.uIcc (max x₀ (z / 2)) z, s ∈ Set.Icc x₀ χ := by
      intro s hs'
      rw [Set.uIcc_of_le hlz] at hs'
      exact ⟨(le_max_left _ _).trans hs'.1, hs'.2.trans hz.2⟩
    have hEq : Set.EqOn (fun s => Real.exp (∫ w in s..χ, cf Bc A x y w / w) *
        (sigmaOff L (Bc s) A x y - cf Bc A x y s * (twoPointOff L (Bc s) A x y).toReal / s))
        (fun s => factor s A x y * source s A x y) (Set.uIcc (max x₀ (z / 2)) z) :=
      fun s hs' => (hFS s (hsub s hs') A x y).symm
    have hτz : τ z A x y = (twoPointOff L (Bc z) A x y).toReal := by
      simp only [τ]
      rw [hchart z hz]
    refine ⟨(intervalIntegrable_congr (hEq.mono Set.uIoc_subset_uIcc)).mp hI, ?_⟩
    rw [← intervalIntegral.integral_congr hEq, hτz]
    exact hle.trans hle2
  have hq : ∀ i s x, s ∈ Set.Icc x₀ χ →
      0 ≤ qPart i (atχ s) x ∧ qPart i (atχ s) x ≤ markedKernel L (atχ s) x := by
    intro i s x hs'
    have hk0 : 0 ≤ markedKernel L (atχ s) x :=
      div_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg
    have hl : 0 ≤ min (markedKernel L (atχ s) x) ‖∫ θ in {θ : UnitAddTorus (Fin 6) |
        torusFreqNorm θ * corrLength L (atχ s) ≤ flowLambda L (atχ s) ^ (-(1/8) : ℝ)},
        markedKernelHat L (atχ s) θ * conj (mFourier x θ)‖ := le_min hk0 (norm_nonneg _)
    simp only [qPart]
    split_ifs
    · exact ⟨hl, min_le_left _ _⟩
    · exact ⟨sub_nonneg.mpr (min_le_left _ _), sub_le_self _ hl⟩
  refine ⟨hconjA, hconjB, ?_⟩
  exact Auxiliary2527.core hc hς hc₀ (hA0.le.trans (le_max_left _ _)) (hA1.le.trans (le_max_left _ _))
    hχ0 hx0 hd0 (fun s hs' => (key s hs').1)
    (fun s hs' => ⟨hlog2.le.trans (hHs s hs').1, (hHs s hs').2⟩) hq
    (fun s hs' => ⟨(key s hs').2.2.1, (key s hs').2.2.2.1⟩)
    (fun s hs' => ⟨(key s hs').2.2.2.2.1, (key s hs').2.2.2.2.2.1⟩)
    (fun s hs' => (Auxiliary2527.splitBounds_iff.mp (key s hs').2.2.2.2.2.2).1)
    (fun s hs' => (Auxiliary2527.splitBounds_iff.mp (key s hs').2.2.2.2.2.2).2)
    hmeasQ hmeasH hmeasSrc hmF hfactor hS0 hblk

end Z6
