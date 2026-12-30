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
public import Z6.Defs.Sec8
public import Z6.Defs.Sec7
public import Z6.Proofs.DyadicTwoSourceMajorants
import Z6.Assembly.StoppedScaleWindow

/-! ana:two-source-norms -/

public section

open MeasureTheory UnitAddTorus Filter
open Classical
open scoped NNReal ENNReal Topology ComplexConjugate DiscreteConvolution

namespace Z6

theorem dyadic_two_source_majorants_of_inputs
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
  exact dyadic_two_source_majorants_of_inputs_v3 h_marked_kernel_positive_norm_split_v2
    h_dyadic_deleted_source_block_bounds Z6.stopped_scale_window h_entry_coarse_early_regime
    h_entry_early_analytic_estimates
    h_entry_strict_variance_bounded_moments_and_quantitative_profiles
    k cSrc hk hc ς hς δ M c₀ K K' hδ hc₀ hc₀₁

end Z6
