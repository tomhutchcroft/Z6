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
import Z6.Proofs.CommonBoundaryBulkArmNormsAux2
import Z6.Proofs.CriticalDistanceIntegralInLogTime
import Z6.Evolution.MarkResidualAndKernelIdentities
import Z6.Proofs.SmoothedPivotalGoodPartBoundAux2
import Z6.Proofs.LargeContactLowFrequencyCap
import Z6.Spatial.ConditionalSecondHighDerivativeAux
import Z6.Proofs.DyadicDeletedSourceBlockBoundsAux
import Z6.Proofs.EntryCalibratedScalarSlopesAux2

public section

open MeasureTheory UnitAddTorus Filter
open scoped NNReal ENNReal Topology ComplexConjugate
open scoped DiscreteConvolution

namespace Z6

set_option linter.unusedVariables false in
theorem common_boundary_bulk_arm_norms_of_inputs_v3
    (h_incoming_two_point_positive_mixture : ∀ (W : ℝ) (hW : 0 < W) (P : ℝ) (hP : 0 < P) (Cb CopAbs : ℝ) (δ M c₀ : ℝ) (K K' : ℕ → ℝ)
    (hδ : δ ≤ 1e-8) (hc₀ : 0 < c₀) (hc₀1 : c₀ ≤ 1) (rowLoss rowDecay rowWindow rowPower rowWidth : ℝ),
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
        let errTot := fun (U : Finset (Fin 6 → ℤ)) u v =>
          x⁻¹ * ∫ y in x₀..x, E U u v y * err U u y v
        (∀ (U : Finset (Fin 6 → ℤ)) u,
          (∀ v, IntervalIntegrable (fun y => E U u v y * err U u y v) volume x₀ x) ∧
          scaledNorm L β 2 (errTot U u) ≤ ENNReal.ofReal (C * flowLambda L β ^ (P - W / 2))) ∧
        ∃ ϖ : Measure ℝ, ϖ (Set.Icc v₀ 1)ᶜ = 0 ∧
          ϖ (Set.Icc v₀ 1) ≤ ENNReal.ofReal (C * H x ^ 5) ∧
          ∀ z : (Fin 6 → ℤ), Integrable (fun v => v * markedKernel L (B (v * x)) z) ϖ ∧
            normalizedTwoPoint L β z ≤ 2 * v₀ * normalizedTwoPoint L (B x₀) z +
              (∫ v, v * markedKernel L (B (v * x)) z ∂ϖ) + errTot ∅ 0 z)
    (h_stopped_marked_energy_and_late_fourier : ∀ (Cb CopAbs : ℝ) (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (hδ : δ ≤ 1e-8) (hc₀ : 0 < c₀) (hc₀1 : c₀ ≤ 1)
    (rowLoss rowDecay rowWindow rowPower rowWidth : ℝ),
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
    (h_marked_kernel_positive_norm_split_v2 : ∀ (ε : ℝ) (hε : 0 < ε) (Cb CopAbs : ℝ) (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (hδ : δ ≤ 1e-8) (hc₀ : 0 < c₀)
    (hc₀1 : c₀ ≤ 1) (rowLoss rowDecay rowWindow rowPower rowWidth : ℝ),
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
    (h_stopped_scale_window : ∀ (W a : ℝ) (hW : 0 ≤ W) (ha : 0 < a)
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
    (k cMix ε : ℝ) (hk : 0 < k) (hc : 0 < cMix) (hε : 0 < ε)
    (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (hδ : δ ≤ 1e-8) (hc₀ : 0 < c₀) (hc₀₁ : c₀ ≤ 1) :
    ∃ C η : ℝ, 0 < C ∧ 0 < η ∧ ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → ∀ T : ℝ,
      EntryHistory L δ M c₀ K K' T →
      ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L → entryS0 L ≤ flowTime L β →
        flowTime L β ≤ T →
        let χ := chiReal L β
        let d := flowLambda L β
        let ξ := corrLength L β
        let a := twoSourceExponent
        let h := twoSourceHeight L β
        let qPart (i : Fin 2) (b : ℝ≥0) (x : Fin 6 → ℤ) :=
          let cut := {θ : UnitAddTorus (Fin 6) | torusFreqNorm θ * corrLength L b ≤
            flowLambda L b ^ (-(1/8) : ℝ)}
          let low := min (markedKernel L b x) ‖∫ θ in cut, markedKernelHat L b θ * conj (mFourier x θ)‖
          if i = 0 then low else markedKernel L b x - low
        let v₀ := d ^ k
        ∀ atχ : ℝ → ℝ≥0, (∀ s ∈ Set.Icc (v₀*χ) χ, atχ s ≤ β ∧ chiReal L (atχ s) = s) →
          let pv (v : ℝ) (x : Fin 6 → ℤ) := v * ∑' z, interaction L z * markedKernel L (atχ (v*χ)) (x-z)
          let rawBulk (x : Fin 6 → ℤ) := ∫⁻ v in Set.Icc v₀ 1, ENNReal.ofReal
            (cMix * Real.log (1 / flowLambda L (atχ (v*χ))) ^ 4 * markedKernel L (atχ (v*χ)) x)
          let bulk (x : Fin 6 → ℤ) := ∫⁻ v in Set.Icc v₀ 1, ENNReal.ofReal
            (pv v x * cMix * Real.log (1 / flowLambda L (atχ (v*χ))) ^ 4 / v)
          let distal (j : Fin 2) (x : Fin 6 → ℤ) := ∑' z, bulk z * ENNReal.ofReal (qPart j β (x-z))
          let Φ (v : ℝ) (j : Fin 2) (x : Fin 6 → ℤ) := ξ ^ 6 * pv v x * (distal j x).toReal
          (∑' x, rawBulk x) < ⊤ ∧ (∑' x, bulk x) < ⊤ ∧
          (∀ j, (∑' x, distal j x) < ⊤) ∧
          (∀ p : ℝ, |p-3/2| ≤ η →
            max (scaledNorm L β (ENNReal.ofReal p) (fun x => (rawBulk x).toReal))
                (scaledNorm L β (ENNReal.ofReal p) (fun x => (bulk x).toReal)) ≤
              ENNReal.ofReal (C * Real.log (1/d) ^ 5 * d ^ (-k * |2-3/p|))) ∧
          (∀ j, scaledNorm L β (if j = 0 then ⊤ else 6) (fun x => (distal j x).toReal) ≤
            ENNReal.ofReal (C * d ^ (-ε) * h j)) ∧
          ∀ v ∈ Set.Icc v₀ 1,
            (∀ p ∈ Set.Icc (1 : ℝ) 2, scaledNorm L β (ENNReal.ofReal p) (pv v) ≤
              ENNReal.ofReal (C * v ^ (3/p-2))) ∧
            ∀ j, scaledNorm L β 1 (Φ v j) ≤ ENNReal.ofReal (C*d ^ (-ε) * h j * v ^ (a j)) ∧
              ∀ q₀ ∈ Set.Icc (3 : ℝ) (3+η), scaledNorm L β (ENNReal.ofReal (q₀/2)) (Φ v j) ≤
                ENNReal.ofReal (C*d ^ (-ε) * h j * v ^ (a j-1)) := by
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
  obtain ⟨τi, hτi, hi⟩ := h_stopped_marked_energy_and_late_fourier Cb CopAbs δ M c₀ K K'
    hδ hc₀ hc₀₁ 1 1 1 1 1
  obtain ⟨τq, hτq, hqs⟩ := h_marked_kernel_positive_norm_split_v2 (2 * ε) (by positivity)
    Cb CopAbs δ M c₀ K K' hδ hc₀ hc₀₁ 1 1 1 1 1
  have hτ : 0 < min τi τq := lt_min hτi hτq
  obtain ⟨R, a₁, cut₁, CI, Cweak, Cop, Cprofile, Cmark, Cform, Crow, Ls, hS⟩ := hsup (min τi τq) hτ
  obtain ⟨Ci, hCi, _, _, hE⟩ := hi (min τi τq) hτ (min_le_left _ _) 0 0 1 1 0 R a₁ R a₁ cut₁
    CI Cweak Cop Cprofile Cmark Cform Crow Crow Crow Crow Crow Crow Crow Crow
  obtain ⟨_, _, Li, hE⟩ := hE 4 (by norm_num)
  obtain ⟨C₀, hC₀, C₁, hC₁, Lq, hQ⟩ := hqs (min τi τq) hτ (min_le_right _ _) 0 0 1 1 0 R a₁ R a₁
    cut₁ CI Cweak Cop Cprofile Cmark Cform Crow Crow Crow Crow Crow Crow Crow Crow
  obtain ⟨_, _, _, _, Cw, _, _, _, Lw, hw⟩ := h_stopped_scale_window k 1 hk.le one_pos δ M c₀ K K' hc₀ hc₀₁
  obtain ⟨Lsm, hsm⟩ := Auxiliary349.small_coupling c₀ Cw hc₀
  obtain ⟨Le, hLe⟩ := eventually_atTop.1 (Auxiliary603.tendsto_entryR.eventually_ge_atTop (2 * Cb))
  clear h_incoming_two_point_positive_mixture h_stopped_marked_energy_and_late_fourier hi hqs
    h_marked_kernel_positive_norm_split_v2 h_stopped_scale_window h_entry_coarse_early_regime
    h_entry_early_analytic_estimates hsup hcoarse hrows hprofiles
    h_entry_strict_variance_bounded_moments_and_quantitative_profiles
  set A := max Ci CI with hAdef
  have hA : 0 ≤ A := hCi.le.trans (le_max_left _ _)
  set Cq := 3 * (1 + A) with hCq; have hCq0 : 0 < Cq := by positivity
  set Kb := 16 * cMix * Cq * k with hKb; have hKb0 : 0 < Kb := by positivity
  set Lg := (20 / ε) ^ 5 with hLg; have hLg0 : 0 < Lg := by positivity
  set C := (1 + Cq) * (1 + Kb) * (1 + Lg) * (1 + C₀ + C₁) with hCdef
  set η := min (1 / 4 : ℝ) (ε / (4 * k)) with hηdef
  refine ⟨C, η, by positivity, by positivity,
    max 1 (max Ls (max Li (max Lq (max Lw (max Lsm Le))))), ?_⟩
  intro L hL T hH β hβ hstart hend χ d ξ a h qPart v₀ atχ hatχ pv rawBulk bulk distal Φ
  simp only [max_le_iff] at hL
  obtain ⟨hL1, hLs, hLi, hLq, hLw, hLsm, hLe'⟩ := hL
  have hStand := hS L hLs δ M c₀ K K' T hH
  obtain ⟨_, hwindow, hbelow⟩ := hw L hLw T hH
  have hentry := Auxiliary269.lambda_le_of_stopped hL1 hH hβ hstart hend
  have hβpos : 0 < (β : ℝ) := by linarith [hentry.1]
  have hd : 0 < d := flowLambda_pos hL1 hβpos (by simpa using hβ)
  obtain ⟨hdhalf, hdsmall, hεw⟩ := hsm L hLsm d hd hentry.2
  have hd1 : d ≤ 1 := by linarith
  have hχ : 0 < χ := chiReal_pos (by simpa using hβ)
  have hv₀ : 0 < v₀ := Real.rpow_pos_of_pos hd k
  have hv₀1 : v₀ ≤ 1 := Real.rpow_le_one hd.le hd1 hk.le
  have hlogd : 0 ≤ Real.log (1 / d) := Real.log_nonneg (by rw [le_div_iff₀ hd]; linarith)
  have henergy : ∀ b : ℝ≥0, (b : ℝ≥0∞) < criticalIntensity L → entryS0 L / 2 ≤ flowTime L b →
      flowTime L b ≤ T → markedSquareIntegral L b ≤ A := by
    intro b hb hb1 hb2
    by_cases hz' : entryS0 L ≤ flowTime L b
    · exact ((hE L hLi T hStand b hb hz' hb2).1).trans (le_max_left ..)
    · have hmargin : Cb * entryR L ≤ entryS0 L / 2 := by
        have hR := one_le_entryR hL1
        change _ ≤ entryR L ^ 2 / 2
        calc
          _ ≤ (entryR L / 2) * entryR L := mul_le_mul_of_nonneg_right
            ((le_div_iff₀ (by norm_num : (0 : ℝ) < 2)).2 (by simpa [mul_comm] using hLe L hLe'))
            (zero_le_one.trans hR)
          _ = entryR L ^ 2 / 2 := by ring
      exact (hStand.2.2.1 b hb (hmargin.trans hb1) (le_of_not_ge hz')).2.trans (le_max_right ..)
  have hpt : ∀ v ∈ Set.Icc v₀ 1,
      (0 ≤ Real.log (1 / flowLambda L (atχ (v * χ))) ∧
        Real.log (1 / flowLambda L (atχ (v * χ))) ≤ 2 * Real.log (1 / d)) ∧
      (∀ x, 0 ≤ markedKernel L (atχ (v * χ)) x) ∧ (∀ x, markedKernel L (atχ (v * χ)) x ≤ 1) ∧
      Summable (markedKernel L (atχ (v * χ))) ∧ ∑' x, markedKernel L (atχ (v * χ)) x = 1 ∧
      ∀ p : ℝ, 1 ≤ p → p ≤ 2 →
        scaledNorm L β (ENNReal.ofReal p) (markedKernel L (atχ (v * χ))) ≤
          ENNReal.ofReal (Cq * v ^ (3 / p - 3)) := by
    intro v hv
    have hvpos : 0 < v := hv₀.trans_le hv.1
    have hvχ : v * χ ∈ Set.Icc (v₀ * χ) χ :=
      ⟨mul_le_mul_of_nonneg_right hv.1 hχ.le, by nlinarith [hv.2]⟩
    obtain ⟨hbβ, hχb⟩ := hatχ (v * χ) hvχ
    have hb : (atχ (v * χ) : ℝ≥0∞) < criticalIntensity L :=
      (ENNReal.coe_le_coe.mpr hbβ).trans_lt hβ
    have htb : flowTime L (atχ (v * χ)) = Real.log (v * χ) := by rw [flowTime, hχb]
    have hdiff : flowTime L β - flowTime L (atχ (v * χ)) ≤ k * Real.log (1 / d) := by
      rw [htb]
      exact Auxiliary349.history_time hd hχ (mul_le_mul_of_nonneg_right hv.1 hχ.le)
    have hbT : flowTime L (atχ (v * χ)) ≤ T := by
      rw [htb]
      exact (Real.log_le_log (mul_pos hvpos hχ) hvχ.2).trans hend
    obtain ⟨βs, hβs, hβs1, hβs2⟩ := (hwindow β hβ hstart hend).2.2.2.2
    have hbhalf : entryS0 L / 2 ≤ flowTime L (atχ (v * χ)) := by
      have : flowTime L βs ≤ flowTime L (atχ (v * χ)) := by
        rw [hβs2]; change flowTime L β - k * Real.log (1 / d) ≤ _; linarith
      linarith
    have hbpos : 0 < (atχ (v * χ) : ℝ) :=
      (by norm_num : (0 : ℝ) < 1 / 2).trans_le (hbelow _ hb hbhalf hbT).1
    obtain ⟨hl, _, hxi, _⟩ := (hwindow β hβ hstart hend).2.2.2.1 (atχ (v * χ)) hbβ hdiff
    have hlow : d ^ 2 ≤ flowLambda L (atχ (v * χ)) := by
      apply Auxiliary2526.lambda_lower hc₀ hd hdhalf hdsmall hentry.2
      by_cases hlate : entryS0 L ≤ flowTime L (atχ (v * χ))
      · exact Or.inl ((hwindow β hβ hstart hend).2.2.1 _ hbβ hlate).2.2.2
      · exact Or.inr (hH.2 _ hb hbhalf (le_of_not_ge hlate)).2.1
    exact Auxiliary2526.point_facts hL1 hA hβ hβpos hd hdhalf hεw hb hbpos hvpos hχb hl hlow hxi
      (henergy _ hb hbhalf hbT)
  -- the concrete q-split at the stopped scale (the positive norm split, at the exponent `2ε`)
  have hQ' := hQ L hLq T hStand β hβ hstart hend
  simp only at hQ'
  obtain ⟨hqx, hq3, hq2⟩ := hQ'
  obtain ⟨hsβ, h1β⟩ := Auxiliary75.marked_mass hβ
  have hqP0 : ∀ j x, 0 ≤ qPart j β x := by
    intro j x
    fin_cases j
    · exact (hqx x).2.1
    · exact sub_nonneg.2 (hqx x).2.2
  have hqPle : ∀ j x, qPart j β x ≤ markedKernel L β x := by
    intro j x
    fin_cases j
    · exact (hqx x).2.2
    · exact sub_le_self _ (hqx x).2.1
  have hqn0 : scaledNorm L β (ENNReal.ofReal 3) (qPart 0 β) ≤
      ENNReal.ofReal (C₀ * d ^ (-ε / 4)) := by
    rw [ENNReal.ofReal_ofNat, show -ε / 4 = -(2 * ε) / 8 by ring]; exact hq3
  have hqn1 : scaledNorm L β (ENNReal.ofReal 2) (qPart 1 β) ≤
      ENNReal.ofReal (C₁ * d ^ (7 / 100 : ℝ)) := by
    rw [ENNReal.ofReal_ofNat]; exact hq2
  -- scale facts
  have hdpow : ∀ x y : ℝ, x ≤ y → d ^ (-x) ≤ d ^ (-y) := fun x y hxy =>
    Real.rpow_le_rpow_of_exponent_ge hd hd1 (by linarith)
  have hlog5 : Real.log (1 / d) ^ 5 ≤ Lg * d ^ (-ε / 4) := Auxiliary2526.log_pow_le hd hd1 hε
  have hlogv₀ : Real.log (1 / v₀) = k * Real.log (1 / d) := by
    change Real.log (1 / d ^ k) = _
    rw [one_div, ← Real.inv_rpow hd.le, Real.log_rpow (inv_pos.2 hd), one_div]
  -- the incoming arm `p_v`
  have hpv : ∀ v ∈ Set.Icc v₀ 1, ∀ p : ℝ, 1 ≤ p → p ≤ 2 →
      scaledNorm L β (ENNReal.ofReal p) (pv v) ≤ ENNReal.ofReal (Cq * v ^ (3 / p - 2)) := by
    intro v hv p hp1 hp2
    have hvpos : 0 < v := hv₀.trans_le hv.1
    obtain ⟨_, hq0, _, _, _, hqn⟩ := hpt v hv
    have hr : (1 : ℝ≥0∞) ≤ ENNReal.ofReal p := by
      rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hp1
    change scaledNorm L β (ENNReal.ofReal p)
      (fun x => v * ∑' z, interaction L z * markedKernel L (atχ (v * χ)) (x - z)) ≤ _
    rw [Auxiliary2526.scaledNorm_const_mul L β _ hvpos.le]
    calc ENNReal.ofReal v * scaledNorm L β (ENNReal.ofReal p)
          (fun x => ∑' z, interaction L z * markedKernel L (atχ (v * χ)) (x - z))
        ≤ ENNReal.ofReal v * ENNReal.ofReal (Cq * v ^ (3 / p - 3)) := by
          gcongr
          exact (Auxiliary2526.conv_scaled_le hL1 β hr _ hq0).trans (hqn p hp1 hp2)
      _ = ENNReal.ofReal (Cq * v ^ (3 / p - 2)) := by
          rw [← ENNReal.ofReal_mul hvpos.le]
          congr 1
          rw [show 3 / p - 2 = (3 / p - 3) + 1 by ring, Real.rpow_add_one hvpos.ne']
          ring
  -- Minkowski over the mixing variable
  have hmix : ∀ (g : ℝ → (Fin 6 → ℤ) → ℝ) (p : ℝ), 1 ≤ p → p ≤ 2 →
      (∀ v ∈ Set.Icc v₀ 1, ∀ x, g v x ≤ cMix * (16 * Real.log (1 / d) ^ 4)) →
      (∀ v ∈ Set.Icc v₀ 1, scaledNorm L β (ENNReal.ofReal p) (g v) ≤
        ENNReal.ofReal (cMix * (16 * Real.log (1 / d) ^ 4) * Cq * d ^ (-k * |2 - 3 / p|) / v)) →
      (∀ x, ∫⁻ v in Set.Icc v₀ 1, ENNReal.ofReal (g v x) ≠ ⊤) ∧
      scaledNorm L β (ENNReal.ofReal p)
        (fun x => (∫⁻ v in Set.Icc v₀ 1, ENNReal.ofReal (g v x)).toReal) ≤
        ENNReal.ofReal (Kb * Real.log (1 / d) ^ 5 * d ^ (-k * |2 - 3 / p|)) := by
    intro g p hp1 hp2 hgle hgn
    have hF : ∀ x, ∫⁻ v in Set.Icc v₀ 1, ENNReal.ofReal (g v x) ≠ ⊤ := by
      intro x
      refine ne_top_of_le_ne_top ?_ (setLIntegral_mono' measurableSet_Icc
        fun v hv => ENNReal.ofReal_le_ofReal (hgle v hv x))
      rw [setLIntegral_const, Real.volume_Icc]
      exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top
    refine ⟨hF, ?_⟩
    refine (Auxiliary2526.mix_scaled_le L β measurableSet_Icc hp1 g _ hF hgn).trans ?_
    refine (Auxiliary2526.lintegral_inv_le hv₀ hv₀1 (by positivity)).trans ?_
    refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
    rw [hlogv₀, hKb]
    ring
  have hH4 : ∀ v ∈ Set.Icc v₀ 1,
      Real.log (1 / flowLambda L (atχ (v * χ))) ^ 4 ≤ 16 * Real.log (1 / d) ^ 4 := by
    intro v hv
    obtain ⟨⟨h0, h2⟩, _⟩ := hpt v hv
    calc Real.log (1 / flowLambda L (atχ (v * χ))) ^ 4 ≤ (2 * Real.log (1 / d)) ^ 4 :=
          pow_le_pow_left₀ h0 h2 4
      _ = 16 * Real.log (1 / d) ^ 4 := by ring
  have hwin : ∀ v ∈ Set.Icc v₀ 1, ∀ p : ℝ, 0 < p →
      v ^ (3 / p - 2) ≤ d ^ (-k * |2 - 3 / p|) := by
    intro v hv p hp
    rw [abs_sub_comm]
    exact Auxiliary2526.pow_window hd hd1 hk.le hv.1 hv.2
  have hraw : ∀ p : ℝ, 1 ≤ p → p ≤ 2 →
      (∀ x, rawBulk x ≠ ⊤) ∧ scaledNorm L β (ENNReal.ofReal p) (fun x => (rawBulk x).toReal) ≤
        ENNReal.ofReal (Kb * Real.log (1 / d) ^ 5 * d ^ (-k * |2 - 3 / p|)) := by
    intro p hp1 hp2
    refine hmix (fun v x => cMix * Real.log (1 / flowLambda L (atχ (v * χ))) ^ 4 *
      markedKernel L (atχ (v * χ)) x) p hp1 hp2 ?_ ?_
    · intro v hv x
      obtain ⟨_, hq0, hq1, _⟩ := hpt v hv
      have := hH4 v hv
      have h4 : 0 ≤ Real.log (1 / flowLambda L (atχ (v * χ))) ^ 4 := by positivity
      calc cMix * Real.log (1 / flowLambda L (atχ (v * χ))) ^ 4 * markedKernel L (atχ (v * χ)) x
          ≤ cMix * Real.log (1 / flowLambda L (atχ (v * χ))) ^ 4 * 1 := by
            gcongr; exact hq1 x
        _ ≤ cMix * (16 * Real.log (1 / d) ^ 4) := by rw [mul_one]; gcongr
    · intro v hv
      have hvpos : 0 < v := hv₀.trans_le hv.1
      obtain ⟨_, hq0, _, _, _, hqn⟩ := hpt v hv
      rw [Auxiliary2526.scaledNorm_const_mul L β _ (by positivity)]
      calc ENNReal.ofReal (cMix * Real.log (1 / flowLambda L (atχ (v * χ))) ^ 4) *
            scaledNorm L β (ENNReal.ofReal p) (markedKernel L (atχ (v * χ)))
          ≤ ENNReal.ofReal (cMix * Real.log (1 / flowLambda L (atχ (v * χ))) ^ 4) *
            ENNReal.ofReal (Cq * v ^ (3 / p - 3)) := by gcongr; exact hqn p hp1 hp2
        _ ≤ _ := by
          rw [← ENNReal.ofReal_mul (by positivity)]
          refine ENNReal.ofReal_le_ofReal ?_
          have e : v ^ (3 / p - 3) = v ^ (3 / p - 2) / v := by
            rw [show 3 / p - 2 = (3 / p - 3) + 1 by ring, Real.rpow_add_one hvpos.ne']
            field_simp
          rw [e]
          have h1 := hH4 v hv
          have h2 := hwin v hv p (by linarith)
          have h3 : 0 ≤ v ^ (3 / p - 2) := Real.rpow_nonneg hvpos.le _
          have h4 : 0 ≤ Real.log (1 / flowLambda L (atχ (v * χ))) ^ 4 := by positivity
          rw [div_eq_mul_inv, div_eq_mul_inv]
          have hvi : 0 ≤ v⁻¹ := inv_nonneg.2 hvpos.le
          calc cMix * Real.log (1 / flowLambda L (atχ (v * χ))) ^ 4 *
                (Cq * (v ^ (3 / p - 2) * v⁻¹))
              ≤ cMix * (16 * Real.log (1 / d) ^ 4) * (Cq * (d ^ (-k * |2 - 3 / p|) * v⁻¹)) := by
                gcongr
            _ = _ := by ring
  have hblk : ∀ p : ℝ, 1 ≤ p → p ≤ 2 →
      (∀ x, bulk x ≠ ⊤) ∧ scaledNorm L β (ENNReal.ofReal p) (fun x => (bulk x).toReal) ≤
        ENNReal.ofReal (Kb * Real.log (1 / d) ^ 5 * d ^ (-k * |2 - 3 / p|)) := by
    intro p hp1 hp2
    refine hmix (fun v x => pv v x * cMix * Real.log (1 / flowLambda L (atχ (v * χ))) ^ 4 / v)
      p hp1 hp2 ?_ ?_
    · intro v hv x
      have hvpos : 0 < v := hv₀.trans_le hv.1
      obtain ⟨_, hq0, hq1, _⟩ := hpt v hv
      have hpvle : pv v x ≤ v := by
        change v * ∑' z, interaction L z * markedKernel L (atχ (v * χ)) (x - z) ≤ v
        exact mul_le_of_le_one_right hvpos.le (Auxiliary2526.conv_le_one hL1 _ hq0 hq1 x)
      have h4 : 0 ≤ Real.log (1 / flowLambda L (atχ (v * χ))) ^ 4 := by positivity
      have := hH4 v hv
      calc pv v x * cMix * Real.log (1 / flowLambda L (atχ (v * χ))) ^ 4 / v
          ≤ v * cMix * Real.log (1 / flowLambda L (atχ (v * χ))) ^ 4 / v := by gcongr
        _ = cMix * Real.log (1 / flowLambda L (atχ (v * χ))) ^ 4 := by field_simp
        _ ≤ cMix * (16 * Real.log (1 / d) ^ 4) := by gcongr
    · intro v hv
      have hvpos : 0 < v := hv₀.trans_le hv.1
      have e : (fun x => pv v x * cMix * Real.log (1 / flowLambda L (atχ (v * χ))) ^ 4 / v) =
          fun x => (cMix * Real.log (1 / flowLambda L (atχ (v * χ))) ^ 4 / v) * pv v x := by
        funext x; ring
      rw [e, Auxiliary2526.scaledNorm_const_mul L β _ (by positivity)]
      calc ENNReal.ofReal (cMix * Real.log (1 / flowLambda L (atχ (v * χ))) ^ 4 / v) *
            scaledNorm L β (ENNReal.ofReal p) (pv v)
          ≤ ENNReal.ofReal (cMix * Real.log (1 / flowLambda L (atχ (v * χ))) ^ 4 / v) *
            ENNReal.ofReal (Cq * v ^ (3 / p - 2)) := by gcongr; exact hpv v hv p hp1 hp2
        _ ≤ _ := by
          rw [← ENNReal.ofReal_mul (by positivity)]
          refine ENNReal.ofReal_le_ofReal ?_
          have h1 := hH4 v hv
          have h2 := hwin v hv p (by linarith only [hp1])
          have h3 : 0 ≤ v ^ (3 / p - 2) := Real.rpow_nonneg hvpos.le _
          have h4 : 0 ≤ Real.log (1 / flowLambda L (atχ (v * χ))) ^ 4 := by positivity
          rw [div_eq_mul_inv, div_eq_mul_inv]
          have hvi : 0 ≤ v⁻¹ := inv_nonneg.2 hvpos.le
          calc cMix * Real.log (1 / flowLambda L (atχ (v * χ))) ^ 4 * v⁻¹ *
                (Cq * v ^ (3 / p - 2))
              ≤ cMix * (16 * Real.log (1 / d) ^ 4) * v⁻¹ * (Cq * d ^ (-k * |2 - 3 / p|)) := by
                gcongr
            _ = _ := by ring
  have one_le : ∀ x : ℝ, 1 ≤ x → (1 : ℝ≥0∞) ≤ ENNReal.ofReal x := fun x hx => by
    rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hx
  have hbulkF : ∀ x, bulk x ≠ ⊤ := (hblk 1 le_rfl one_le_two).1
  have hrawF : ∀ x, rawBulk x ≠ ⊤ := (hraw 1 le_rfl one_le_two).1
  have hsum1 : ∀ F : (Fin 6 → ℤ) → ℝ≥0∞, (∀ x, F x ≠ ⊤) →
      scaledNorm L β (ENNReal.ofReal 1) (fun x => (F x).toReal) = ∑' x, F x := by
    intro F hF
    rw [Auxiliary2526.scaledNorm_eq_tsum L β one_pos]
    have e : ∀ x, ‖(F x).toReal‖ₑ = F x := fun x => by
      rw [Real.eNorm_eq_ofReal ENNReal.toReal_nonneg, ENNReal.ofReal_toReal (hF x)]
    simp only [e, inv_one, sub_self, mul_zero, Real.rpow_zero, ENNReal.ofReal_one, one_mul,
      ENNReal.rpow_one, div_one]
  have hrawS : (∑' x, rawBulk x) < ⊤ := by
    rw [← hsum1 rawBulk hrawF]; exact (hraw 1 le_rfl one_le_two).2.trans_lt ENNReal.ofReal_lt_top
  have hbulkS : (∑' x, bulk x) < ⊤ := by
    rw [← hsum1 bulk hbulkF]; exact (hblk 1 le_rfl one_le_two).2.trans_lt ENNReal.ofReal_lt_top
  have hdistfun : ∀ j, (fun x => (distal j x).toReal) =
      fun x => ∑' z, (bulk z).toReal * qPart j β (x - z) := by
    intro j
    funext x
    change (∑' z, bulk z * ENNReal.ofReal (qPart j β (x - z))).toReal = _
    rw [ENNReal.tsum_toReal_eq (fun z => ENNReal.mul_ne_top (hbulkF z) ENNReal.ofReal_ne_top)]
    refine tsum_congr fun z => ?_
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (hqP0 j _)]
  have hdistS : ∀ j, (∑' x, distal j x) < ⊤ := by
    intro j
    change (∑' x, ∑' z, bulk z * ENNReal.ofReal (qPart j β (x - z))) < ⊤
    rw [tsum_tsum_mul_sub bulk (fun y => ENNReal.ofReal (qPart j β y))]
    refine ENNReal.mul_lt_top hbulkS ?_
    calc ∑' y, ENNReal.ofReal (qPart j β y) ≤ ∑' y, ENNReal.ofReal (markedKernel L β y) :=
          CompleteLattice.summable.tsum_le_tsum (fun y => ENNReal.ofReal_le_ofReal (hqPle j y)) CompleteLattice.summable
      _ = 1 := by
          rw [← ENNReal.ofReal_tsum_of_nonneg (Auxiliary2526.markedKernel_nonneg L β) hsβ, h1β,
            ENNReal.ofReal_one]
      _ < ⊤ := ENNReal.one_lt_top
  have e32 : d ^ (-k * |2 - 3 / (3 / 2 : ℝ)|) = 1 := by norm_num
  have hb32 := (hblk (3 / 2) (by norm_num) (by norm_num)).2; rw [e32, mul_one] at hb32
  have hd0 : scaledNorm L β ⊤ (fun x => (distal 0 x).toReal) ≤
      ENNReal.ofReal (Kb * Real.log (1 / d) ^ 5 * (C₀ * d ^ (-ε / 4))) := by
    rw [hdistfun 0]
    refine (scaledNorm_convolution_le L β (one_le (3 / 2) (by norm_num)) (one_le 3 (by norm_num))
      le_top (Auxiliary2526.young_top (by norm_num : (0 : ℝ) < 3 / 2) (by norm_num : (0 : ℝ) < 3)
        (by norm_num)) _ _).trans ?_
    calc _ ≤ ENNReal.ofReal (Kb * Real.log (1 / d) ^ 5) * ENNReal.ofReal (C₀ * d ^ (-ε / 4)) := by
          gcongr
      _ = _ := by rw [← ENNReal.ofReal_mul (by positivity)]
  have hd1r : ∀ r : ℝ, 3 / 2 ≤ r → r ≤ 7 / 4 →
      scaledNorm L β (ENNReal.ofReal (2 * r / (2 - r))) (fun x => (distal 1 x).toReal) ≤
        ENNReal.ofReal (Kb * Real.log (1 / d) ^ 5 * d ^ (-k * |2 - 3 / r|) *
          (C₁ * d ^ (7 / 100 : ℝ))) := by
    intro r hr1 hr2
    have h2r : 0 < 2 - r := by linarith only [hr2]
    have hs1 : 1 ≤ 2 * r / (2 - r) := by rw [le_div_iff₀ h2r]; linarith only [hr1, hr2]
    rw [hdistfun 1]
    refine (scaledNorm_convolution_le L β (one_le r (by linarith only [hr1])) (one_le 2 (by norm_num))
      (one_le _ hs1) (Auxiliary2526.young_ofReal (by linarith only [hr1]) (by norm_num) (by positivity)
        (by field_simp; ring)) _ _).trans ?_
    calc _ ≤ ENNReal.ofReal (Kb * Real.log (1 / d) ^ 5 * d ^ (-k * |2 - 3 / r|)) *
          ENNReal.ofReal (C₁ * d ^ (7 / 100 : ℝ)) := by
          gcongr
          exact (hblk r (by linarith only [hr1]) (by linarith only [hr2])).2
      _ = _ := by rw [← ENNReal.ofReal_mul (by positivity)]
  have hd16 : scaledNorm L β (ENNReal.ofReal 6) (fun x => (distal 1 x).toReal) ≤
      ENNReal.ofReal (Kb * Real.log (1 / d) ^ 5 * (C₁ * d ^ (7 / 100 : ℝ))) := by
    have h := hd1r (3 / 2) le_rfl (by norm_num)
    rw [e32, mul_one, show 2 * (3 / 2 : ℝ) / (2 - 3 / 2) = 6 by norm_num] at h; exact h
  -- constants
  have hCbig : Cq * Kb * Lg * C₀ ≤ C ∧ Cq * Kb * Lg * C₁ ≤ C ∧ Kb * Lg * C₀ ≤ C ∧
      Kb * Lg * C₁ ≤ C ∧ Kb ≤ C ∧ Cq ≤ C :=
    Auxiliary2526.const_bounds hCq0.le hKb0.le hLg0.le hC₀.le hC₁.le
  obtain ⟨hC1, hC2, hC3, hC4, hC5, hC6⟩ := hCbig
  have hD4 : 0 < d ^ (-ε / 4) := Real.rpow_pos_of_pos hd _
  have hD6 : 0 < d ^ (-ε / 6) := Real.rpow_pos_of_pos hd _
  have hD : 0 < d ^ (-ε) := Real.rpow_pos_of_pos hd _
  have hDD : d ^ (-ε / 4) * d ^ (-ε / 4) ≤ d ^ (-ε) := by
    rw [← Real.rpow_add hd]; exact Real.rpow_le_rpow_of_exponent_ge hd hd1 (by linarith only [hε])
  have hDDD : d ^ (-ε / 4) * d ^ (-ε / 4) * d ^ (-ε / 6) ≤ d ^ (-ε) := by
    rw [← Real.rpow_add hd, ← Real.rpow_add hd]
    exact Real.rpow_le_rpow_of_exponent_ge hd hd1 (by linarith only [hε])
  have hD46 : d ^ (-ε / 4) * d ^ (-ε / 6) ≤ d ^ (-ε) := by
    rw [← Real.rpow_add hd]; exact Real.rpow_le_rpow_of_exponent_ge hd hd1 (by linarith only [hε])
  have hl5 : 0 ≤ Real.log (1 / d) ^ 5 := by positivity
  have hd7 : 0 < d ^ (7 / 100 : ℝ) := Real.rpow_pos_of_pos hd _
  have hη1 : η ≤ 1 / 4 := min_le_left _ _
  have hη2 : η ≤ ε / (4 * k) := min_le_right _ _
  have hkr : ∀ r : ℝ, 3 / 2 ≤ r → r ≤ 3 / 2 + η / 2 → d ^ (-k * |2 - 3 / r|) ≤ d ^ (-ε / 6) := by
    intro r hr1 hr2
    have hk' := Auxiliary2526.exp_bound hk hη2 hr1 hr2
    rw [show -k * |2 - 3 / r| = -(k * |2 - 3 / r|) by ring, show -ε / 6 = -(ε / 6) by ring]
    exact hdpow _ _ hk'
  refine ⟨hrawS, hbulkS, hdistS, ?_, ?_, ?_⟩
  · -- the bulk norms near `3/2`
    intro p hp
    have hp1 : 1 ≤ p := by linarith only [(abs_le.mp hp).1, hη1]
    have hp2 : p ≤ 2 := by linarith only [(abs_le.mp hp).2, hη1]
    have hX : 0 ≤ Real.log (1 / d) ^ 5 * d ^ (-k * |2 - 3 / p|) := by positivity
    refine max_le ((hraw p hp1 hp2).2.trans ?_) ((hblk p hp1 hp2).2.trans ?_) <;>
    · refine ENNReal.ofReal_le_ofReal ?_
      have hm := mul_le_mul_of_nonneg_right hC5 hX
      calc Kb * Real.log (1 / d) ^ 5 * d ^ (-k * |2 - 3 / p|)
          = Kb * (Real.log (1 / d) ^ 5 * d ^ (-k * |2 - 3 / p|)) := by ring
        _ ≤ C * (Real.log (1 / d) ^ 5 * d ^ (-k * |2 - 3 / p|)) := hm
        _ = C * Real.log (1 / d) ^ 5 * d ^ (-k * |2 - 3 / p|) := by ring
  · -- the distal arms
    refine Fin.forall_fin_two.2 ⟨?_, ?_⟩
    · show scaledNorm L β ⊤ (fun x => (distal 0 x).toReal) ≤
        ENNReal.ofReal (C * d ^ (-ε) * 1)
      refine hd0.trans (ENNReal.ofReal_le_ofReal ?_)
      calc Kb * Real.log (1 / d) ^ 5 * (C₀ * d ^ (-ε / 4))
          ≤ Kb * (Lg * d ^ (-ε / 4)) * (C₀ * d ^ (-ε / 4)) := by gcongr
        _ = (Kb * Lg * C₀) * (d ^ (-ε / 4) * d ^ (-ε / 4)) := by ring
        _ ≤ C * d ^ (-ε) := by gcongr
        _ = C * d ^ (-ε) * 1 := by ring
    · show scaledNorm L β 6 (fun x => (distal 1 x).toReal) ≤
        ENNReal.ofReal (C * d ^ (-ε) * d ^ (7 / 100 : ℝ))
      rw [← ENNReal.ofReal_ofNat 6]
      refine hd16.trans (ENNReal.ofReal_le_ofReal ?_)
      calc Kb * Real.log (1 / d) ^ 5 * (C₁ * d ^ (7 / 100 : ℝ))
          ≤ Kb * (Lg * d ^ (-ε / 4)) * (C₁ * d ^ (7 / 100 : ℝ)) := by gcongr
        _ = (Kb * Lg * C₁) * d ^ (-ε / 4) * d ^ (7 / 100 : ℝ) := by ring
        _ ≤ C * d ^ (-ε) * d ^ (7 / 100 : ℝ) := by
            have hx : d ^ (-ε / 4) ≤ d ^ (-ε) :=
              Real.rpow_le_rpow_of_exponent_ge hd hd1 (by linarith only [hε])
            exact mul_le_mul_of_nonneg_right (mul_le_mul hC4 hx hD4.le (by positivity)) hd7.le
  · -- the incoming arms and the products
    intro v hv
    exact Auxiliary2526.phi_part (pv v) (fun j x => (distal j x).toReal) rfl hd hd1 hε hk hη1 hη2
      (hv₀.trans_le hv.1) hv.2 hv.1 hCq0 hKb0 hLg0 hC₀ hC₁ hC1 hC2 hC6 hlog5
      (hpv v hv) hd0 hd16 hd1r

end Z6
