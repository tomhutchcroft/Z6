module

public import Mathlib
public import Z6.Combinatorics.PivotalMonotone
public import Z6.Combinatorics.PivotalOrder
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.Defs.EntryStanding
public import Z6.Defs.Frontier
public import Z6.Defs.Sec2
public import Z6.Defs.Sec3
public import Z6.Defs.Sec7
public import Z6.Defs.Sec8
public import Z6.Defs.Sec9
public import Z6.External.Russo
public import Z6.Foundations.EntryParameters

public import Z6.Proofs.ClockStoppedMMassBoundAux
public import Z6.Proofs.ClockStoppedMMassBoundAux2

/-! # Volume clock mass on a forward unit interval, conditional form -/

public section

open MeasureTheory UnitAddTorus Filter Set Classical
open Z6.TreeWitnesses (Site)
open scoped NNReal ENNReal Topology ComplexConjugate DiscreteConvolution

namespace Z6

/-- Conditional form with the three entry-stage results as extra premises. -/
theorem clock_stopped_M_mass_bound_alt_of_inputs
    (h_exact_forcing_identities :
      ∀ (L : ℕ) (_hL : 1 ≤ L) (β : ℝ≥0) (_hβ0 : 0 < β)
      (_hβ : (β : ℝ≥0∞) < criticalIntensity L),
      let m₂ : ℝ → ℝ := fun b => (volumeSecondMoment L b.toNNReal).toReal
      let s₂ : ℝ → ℝ := fun b => (spatialSecondMoment L b.toNNReal).toReal
      (DifferentiableWithinAt ℝ (flowG L) (Set.Ici 0) β ∧
        lossP L β < ⊤ ∧ eta1 L β < ⊤ ∧
        Integrable (fun ω => finLift (fun A => boundaryDeficit L β A 1 1) (cluster ω 0) /
          ((cluster ω 0).encard : ℝ≥0∞).toReal) (percolationMeasure L β) ∧
        gRate L β = 2 * (eta1 L β).toReal -
          ((lossP L β).toReal + 2 * lossQ L β) / (flowG L β ^ 2 * chiReal L β ^ 3)) ∧
      ((∀ᶠ b in 𝓝[Set.Ici 0] (β : ℝ), DifferentiableWithinAt ℝ m₂ (Set.Ici 0) b) ∧
        DifferentiableWithinAt ℝ (derivWithin m₂ (Set.Ici 0)) (Set.Ici 0) β ∧
        lossP2 L β < ⊤ ∧
        Integrable (fun ω => finLift (fun A => (A.card : ℝ) * boundaryDeficit L β A 1 1 +
            boundaryDeficit L β A 1 2) (cluster ω 0) / ((cluster ω 0).encard : ℝ≥0∞).toReal)
          (percolationMeasure L β) ∧
        derivWithin (derivWithin m₂ (Set.Ici 0)) (Set.Ici 0) β /
              (flowG L β ^ 2 * chiReal L β ^ 2 * m₂ β) - 12 - 6 * vRate L β -
            2 / 3 * vRate L β ^ 2 =
          6 * secondBiasedVar L β (attachRate L β 1) +
            6 * vbCov L β (attachRate L β 1) (attachRate L β 2) -
            (3 * (lossP2 L β).toReal +
                6 * clusterAverageReal L β (finLift fun A => (A.card : ℝ) *
                  boundaryDeficit L β A 1 1 + boundaryDeficit L β A 1 2)) /
              (flowG L β ^ 2 * chiReal L β ^ 3 * zetaReal L β)) ∧
      ((∀ᶠ b in 𝓝[Set.Ici 0] (β : ℝ), DifferentiableWithinAt ℝ s₂ (Set.Ici 0) b) ∧
        DifferentiableWithinAt ℝ (derivWithin s₂ (Set.Ici 0)) (Set.Ici 0) β ∧
        Integrable (fun ω => finLift (fun A =>
            ((attachMoment L β A 1).toReal - flowG L β * chiReal L β * A.card) *
                ((attachSecondMoment L β A).toReal - flowG L β * chiReal L β * clusterInertia A) -
              ‖attachFirstMoment L β A‖ ^ 2) (cluster ω 0) /
            ((cluster ω 0).encard : ℝ≥0∞).toReal) (percolationMeasure L β) ∧
        Summable (fun z => ‖latticeEuclid z‖ ^ 2 * lossRDisp L β z) ∧
        derivWithin (derivWithin s₂ (Set.Ici 0)) (Set.Ici 0) β /
              (flowG L β ^ 2 * chiReal L β ^ 2 * s₂ β) - 6 - 4 * uRate L β =
          (4 * clusterAverageReal L β (finLift fun A =>
                ((attachMoment L β A 1).toReal - flowG L β * chiReal L β * A.card) *
                    ((attachSecondMoment L β A).toReal -
                      flowG L β * chiReal L β * clusterInertia A) -
                  ‖attachFirstMoment L β A‖ ^ 2) -
              ∑' z, ‖latticeEuclid z‖ ^ 2 * lossRDisp L β z) /
            (flowG L β ^ 2 * chiReal L β ^ 3 * xiSqReal L β)))
    (h_stopped_attachment_and_fourier_concentration :
      ∀ (δ c₀ Ce : ℝ) (K K' : ℕ → ℝ),
        0 < c₀ → c₀ ≤ 1 → δ ≤ 1e-8 →
      ∀ (Cb CopAbs rowLoss rowDecay rowWindow rowPower rowWidth : ℝ),
      ∃ c > (0 : ℝ), c = ((1 / 250 : ℝ) / 8) / 32 ∧
      ∀ M : ℝ,
      ∃ τe₀ > (0 : ℝ), ∀ τe : ℝ, 0 < τe → τe ≤ τe₀ →
      ∀ (Klook : ℝ) (profileOrder rowContactOrder rowMomentOrder rowTailOrder : ℕ)
        (Re ae rowRadius rowThreshold rowCut CI Cweak Cop Cprofile Cmark : ℝ) (Cform : ℕ → ℝ)
        (rowCutConst rowPairConst rowTailConst rowPivotalConst rowSourceConst rowTraceConst
          rowSplitConst rowEnvelopeConst : ℝ),
      ∃ C > (0 : ℝ), ∃ L₀ : ℕ,
        ∀ L : ℕ, L₀ ≤ L → ∀ T : ℝ, EntryStanding L δ M c₀ K K' T
            Cb CopAbs Klook profileOrder Cop Cprofile Cmark Cform CI Cweak τe Re ae
            rowLoss rowDecay rowWindow rowPower rowWidth rowContactOrder rowMomentOrder rowTailOrder
            rowRadius rowThreshold rowCut rowCutConst rowPairConst rowTailConst rowPivotalConst
            rowSourceConst rowTraceConst rowSplitConst rowEnvelopeConst →
          EntryStrictVariance Ce L →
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
            (eta1 L β + eta2 L β + (⨆ θ : UnitAddTorus (Fin 6), markVariance L β θ) ≤
              ENNReal.ofReal (C * lam ^ (1 + c))) ∧
            Integrable (b D₁) (percolationMeasure L β) ∧
            Integrable (b (fun A => (D₁ A - mean₁) ^ 2)) (percolationMeasure L β) ∧
            Integrable (p D₁) (percolationMeasure L β) ∧ Integrable (p D₂) (percolationMeasure L β) ∧
            Integrable (p (fun A => n₁ A * n₂ A)) (percolationMeasure L β) ∧
            secondBiasedVar L β D₁ + |vbCov L β D₁ D₂| ≤ C * lam ^ (1 + c))
    (h_scalar_evolution :
      ∀ (L : ℕ) (_hL : 1 ≤ L) (β : ℝ≥0) (_hβ0 : 0 < β)
      (_hβ : (β : ℝ≥0∞) < criticalIntensity L),
      let m₂ : ℝ → ℝ := fun b => (volumeSecondMoment L b.toNNReal).toReal
      let s₂ : ℝ → ℝ := fun b => (spatialSecondMoment L b.toNNReal).toReal
      ((∀ᶠ b in 𝓝[Set.Ici 0] (β : ℝ), DifferentiableWithinAt ℝ m₂ (Set.Ici 0) b) ∧
        DifferentiableWithinAt ℝ (derivWithin m₂ (Set.Ici 0)) (Set.Ici 0) β ∧
        DifferentiableWithinAt ℝ (vRate L) (Set.Ici 0) β ∧
        timeDeriv L (vRate L) β + (1 + gRate L β + vRate L β / 3) * vRate L β =
          (derivWithin (derivWithin m₂ (Set.Ici 0)) (Set.Ici 0) β /
                (flowG L β ^ 2 * chiReal L β ^ 2 * m₂ β) - 12 - 6 * vRate L β -
              2 / 3 * vRate L β ^ 2) - 3 * gRate L β) ∧
      ((∀ᶠ b in 𝓝[Set.Ici 0] (β : ℝ), DifferentiableWithinAt ℝ s₂ (Set.Ici 0) b) ∧
        DifferentiableWithinAt ℝ (derivWithin s₂ (Set.Ici 0)) (Set.Ici 0) β ∧
        DifferentiableWithinAt ℝ (uRate L) (Set.Ici 0) β ∧
        timeDeriv L (uRate L) β + (1 + gRate L β + uRate L β) * uRate L β =
          (derivWithin (derivWithin s₂ (Set.Ici 0)) (Set.Ici 0) β /
                (flowG L β ^ 2 * chiReal L β ^ 2 * s₂ β) - 6 - 4 * uRate L β) -
            2 * gRate L β) ∧
      (DifferentiableWithinAt ℝ (flowLambda L) (Set.Ici 0) β ∧
        timeDeriv L (flowLambda L) β = (2 * vRate L β - 3 * uRate L β) * flowLambda L β))
    (h_clock_stopped_scale_consequences :
      ∀ (δ M_B c₀ : ℝ) (K K' : ℕ → ℝ) (_hc₀ : 0 < c₀) (_hc₀₁ : c₀ ≤ 1),
      ∃ C cₑ : ℝ, 0 < C ∧ 0 < cₑ ∧
        ∀ A : ℝ, ∃ C_A > (0 : ℝ), ∃ L₀ : ℕ, ∀ L ≥ L₀, ∀ T : ℝ,
          EntryHistory L δ (max 2 M_B) c₀ K K' T →
          ClockStoppedBounds L δ M_B (entryS0 L) T →
          ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
            entryS0 L ≤ flowTime L β → flowTime L β ≤ T →
            let lam := flowLambda L β
            let dlam := timeDeriv L (flowLambda L) β
            DifferentiableAt ℝ (fun b => Real.log (flowG L b)) (β : ℝ) ∧
            DifferentiableAt ℝ (fun b => Real.log (flowV L b)) (β : ℝ) ∧
            DifferentiableAt ℝ (fun b => Real.log (flowS L b)) (β : ℝ) ∧
            DifferentiableAt ℝ (flowLambda L) (β : ℝ) ∧
            0 < lam ∧ 0 < clockScale L β ∧
            0 < (rangeCount L : ℝ) * flowG L β * chiReal L β ∧
            |gRate L β| + |vRate L β| + |uRate L β| ≤ C * lam ∧
            10 * lam ^ 2 ≤ -dlam ∧ -dlam ≤ C * lam ^ 2 ∧
            cₑ * lam ^ (2 / 7 + δ / 8 : ℝ) ≤ flowG L β ∧
            (clockScale L β)⁻¹ + ((rangeCount L : ℝ) * flowG L β * chiReal L β)⁻¹ ≤
              C_A * lam ^ A)
    (h_clock_scalar_and_volume_merger_generator :
      let equations (L : ℕ) (β : ℝ≥0) (φ : ℕ → ℝ) (RH RM : ℝ) : Prop :=
        let H (b : ℝ) := ∫ N, φ N ∂clockMuH L b.toNNReal
        let M (b : ℝ) := ∫ N, φ N ∂(clockMuZH L b.toNNReal + clockMuK L b.toNNReal)
        let Hstep (b : ℝ≥0) := ∫ N, clockGeneratorTest φ N ∂clockMuH L b
        let Mstep (b : ℝ≥0) := ∫ N, clockGeneratorTest φ N ∂(clockMuZH L b + clockMuK L b)
        let Hrhs (b : ℝ≥0) :=
          2 * flowG L b * chiReal L b * H b + switchingFactor L b * Hstep b +
            cycleUnitU L b 3 * clockCycleSource L b φ
        let Mrhs (b : ℝ≥0) :=
          3 * flowG L b * chiReal L b * M b + switchingFactor L b * Mstep b +
            flowG L b * (volumeMoment L b 2).toReal * (1 + vRate L b / 3) * H b +
            cycleUnitU L b 3 * zetaReal L b * clockVolumeSource L b φ
        let G := flowG L β
        let χ := chiReal L β
        let ζ := zetaReal L β
        let pair (f : Set Site → Set Site → ℝ≥0∞) :=
          rootBracket L β (fun ω A =>
            ∑' B : {B : Set Site // B ∈ clusters ω ∧ B ≠ A},
              (A.encard : ℝ≥0∞) * (B.val.encard : ℝ≥0∞) * mergeRate L A B * f A B) /
            ENNReal.ofReal (G * χ ^ 2)
        let Y (A B : Set Site) := mergeRate L A B / ENNReal.ofReal (G * χ)
        let Md (j : ℕ+) (A B : Set Site) :=
          ENNReal.ofReal (finLift (fun F => finLift (clockPairDeficit L β j F) B) A)
        let Z (A : Set Site) := ENNReal.ofReal (normalizedVolume L β A)
        let pairH := pair (fun A B => Y A B * Md 1 A B)
        let pairM := pair (fun A B => Y A B * ((Z A + Z B) * Md 1 A B + Md 2 A B))
        Integrable φ (clockMuH L β) ∧ Integrable (clockGeneratorTest φ) (clockMuH L β) ∧
        Integrable (fun p : ℕ × ℕ × Site => φ p.1) (F18.sourceLaw L β) ∧
        Integrable φ (clockMuZH L β + clockMuK L β) ∧
        Integrable (clockGeneratorTest φ) (clockMuZH L β + clockMuK L β) ∧
        Integrable (fun p : ℕ × ℕ × Site => (p.2.1 : ℝ) / zetaReal L β * φ p.1)
          (F18.sourceLaw L β) ∧
        DifferentiableAt ℝ (fun b => Real.log (flowV L b)) (β : ℝ) ∧
        clockDiscreteLip φ < ⊤ ∧ pairH < ⊤ ∧ pairM < ⊤ ∧
        HasDerivWithinAt H (Hrhs β + RH) (Set.Ici 0) (β : ℝ) ∧
        HasDerivWithinAt M (Mrhs β + RM) (Set.Ici 0) (β : ℝ) ∧
        |RH| ≤ (⨆ N, |φ N|) * clockRhoH L β +
          clockScale L β * (clockDiscreteLip φ).toReal * G ^ 3 * χ ^ 4 * pairH.toReal ∧
        |RM| ≤ (⨆ N, |φ N|) * clockRhoM L β +
          clockScale L β * (clockDiscreteLip φ).toReal * G ^ 3 * χ ^ 4 * ζ * pairM.toReal
      (∀ L : ℕ, 1 ≤ L → ∀ β : ℝ≥0, 0 < β → (β : ℝ≥0∞) < criticalIntensity L →
        ∀ φ : ℕ → ℝ, BddAbove (Set.range fun N => |φ N|) →
          ∃ RH RM : ℝ, equations L β φ RH RM) ∧
      (∀ (δ M_B c₀ : ℝ) (K K' : ℕ → ℝ), δ ≤ 1e-8 → 0 < c₀ → c₀ ≤ 1 →
      ∀ (Cb CopAbs rowLoss rowDecay rowWindow rowPower rowWidth : ℝ),
      ∃ c > (0 : ℝ),
      ∃ τe₀ > (0 : ℝ), ∀ τe : ℝ, 0 < τe → τe ≤ τe₀ →
      ∀ (Klook : ℝ) (profileOrder rowContactOrder rowMomentOrder rowTailOrder : ℕ)
        (Re ae rowRadius rowThreshold rowCut CI Cweak Cop Cprofile Cmark : ℝ) (Cform : ℕ → ℝ)
        (rowCutConst rowPairConst rowTailConst rowPivotalConst rowSourceConst rowTraceConst
          rowSplitConst rowEnvelopeConst : ℝ),
      ∃ C > (0 : ℝ), ∃ L₀ : ℕ, ∀ L ≥ L₀, ∀ T : ℝ,
          EntryStanding L δ (max 2 M_B) c₀ K K' T
              Cb CopAbs Klook profileOrder Cop Cprofile Cmark Cform CI Cweak τe Re ae
              rowLoss rowDecay rowWindow rowPower rowWidth rowContactOrder rowMomentOrder rowTailOrder
              rowRadius rowThreshold rowCut rowCutConst rowPairConst rowTailConst rowPivotalConst
              rowSourceConst rowTraceConst rowSplitConst rowEnvelopeConst →
          ClockStoppedBounds L δ M_B (entryS0 L) T →
          ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
            entryS0 L ≤ flowTime L β → flowTime L β ≤ T →
            ∀ φ : ℕ → ℝ, BddAbove (Set.range fun N => |φ N|) →
              let G := flowG L β
              let χ := chiReal L β
              let ζ := zetaReal L β
              let U₂ := cycleUnitU L β 2
              0 < G * χ ∧ 0 < U₂ ∧ 0 < ζ ∧
              ∃ RH RM : ℝ, equations L β φ RH RM ∧
                |RH| / (G * χ * U₂) + |RM| / (G * χ * U₂ * ζ) ≤
                  C * flowLambda L β ^ c * ((⨆ N, |φ N|) + clockScale L β * (clockDiscreteLip φ).toReal)))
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
    (δ M_B c₀ Ce : ℝ) (K K' : ℕ → ℝ) (hδ : δ ≤ 1e-8)
    (hc₀ : 0 < c₀) (hc₀₁ : c₀ ≤ 1) :
    ∃ C > (0 : ℝ), ∃ L₀ : ℕ, ∀ L ≥ L₀, ∀ T : ℝ,
      EntryHistory L δ (max 2 M_B) c₀ K K' T →
      ClockStoppedBounds L δ M_B (entryS0 L) T → EntryStrictVariance Ce L →
      ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
        entryS0 L ≤ flowTime L β → flowTime L β ≤ T - 1 →
        clockM L β Set.univ < ⊤ ∧ clockMTransform L β (0 : ℝ) ≤ C := by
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
  have hsup := Auxiliary1401.supply hcoarse hrows hprofiles
  have hred := Auxiliary1401.reduction h_exact_forcing_identities
    h_stopped_attachment_and_fourier_concentration h_scalar_evolution
    h_clock_stopped_scale_consequences h_clock_scalar_and_volume_merger_generator
    δ M_B c₀ Ce K K' hδ hc₀ hc₀₁
  exact Auxiliary1401.transfer hsup hred.2

end Z6
