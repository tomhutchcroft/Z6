module

public import Mathlib
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.Defs.Sec8
public import Z6.Defs.Sec7
import Z6.Proofs.EntryStrictVarianceBoundedMomentsAndQuantitativeProfilesAux
import Z6.Proofs.EntryStrictVarianceBoundedMomentsAndQuantitativeProfilesAux2
import Z6.Proofs.EntryStrictVarianceBoundedMomentsAndQuantitativeProfilesAux3
import Z6.Proofs.EntryStrictVarianceBoundedMomentsAndQuantitativeProfilesAux4
import Z6.Proofs.EntryCorrelationLengthDominatesInteractionRange
import Z6.Foundations.EntryParameters
import Z6.Foundations.FlowVariables
import Z6.Foundations.TwoPoint
import Z6.Proofs.MarkedRowCrudeSquareBound
import Z6.Evolution.StoppedLowNormalizedVolumeMomentsAux
import Z6.Assembly.ScalarEvolution
import Z6.Assembly.MarkedAttachmentMeans
import Z6.Bridge.Law
import Z6.Bridge.Sharpness
import PercLib.Percolation.Bond.Intensity
import Z6.Proofs.LargeContactLowFrequencyCap

/-!
# Entry strict variance, bounded moments and quantitative profiles

The conditional form `entry_strict_variance_bounded_moments_and_quantitative_profiles_alt_of_inputs`
takes four statements as hypotheses.
-/

public section

open MeasureTheory Filter Set UnitAddTorus
open Classical
open scoped NNReal ENNReal DiscreteConvolution Topology ComplexConjugate

namespace Z6
open Auxiliary2227

set_option linter.unusedVariables false in
/-- Both profile families have lookbacks above s₀/4. The asymptotic strictness is relative to the
actual coupling. -/
theorem entry_strict_variance_bounded_moments_and_quantitative_profiles_alt_of_inputs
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
    (h_entry_early_alternating_operator :
    ∃ Cb Cabs : ℝ, 0 < Cb ∧ 0 < Cabs ∧
    (∃ L₀ : ℕ, 1 ≤ L₀ ∧ ∀ L : ℕ, L₀ ≤ L →
      ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
      Cb * entryR L ≤ flowTime L β → flowTime L β ≤ entryS0 L →
      let Jhat := fun θ : UnitAddTorus (Fin 6) => ∑' z, (interaction L z : ℂ) * mFourier z θ
      let d := fun θ => 1 - (Jhat θ).re
      let G := flowG L β
      let B := markedBlock L β (fun _ _ _ _ => 1)
      let raw (θ : UnitAddTorus (Fin 6)) :=
        F22.clusterOperatorNorm L β θ (fun f => B f -
          (Jhat θ ^ 2 * ((phi L β θ ^ 2 / G ^ 2 : ℝ) : ℂ)) • markProjection L β θ f)
      0 < G ∧ 0 ≤ 1 - G + entryJ L ^ 2 ∧
      boundaryMass L β ≤ ENNReal.ofReal (Cabs * entryJ L ^ 2) ∧
      ∀ θ, raw θ ≤ ENNReal.ofReal (Cabs * Real.sqrt (1 - G + entryJ L ^ 2))) ∧
    ∀ Klook ≥ (0 : ℝ), ∃ C > (Cb : ℝ), ∃ L₀ : ℕ, 1 ≤ L₀ ∧ ∀ L : ℕ, L₀ ≤ L →
      C * entryR L ≤ entryS0 L / 32 ∧ EntryOperatorProfiles Cb Cabs Klook C L ∧
      ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
        C * entryR L ≤ flowTime L β → flowTime L β < entryS0 L / 32 →
        let j := entryJ L
        let Ω := j ^ (-(1 / 128 : ℝ))
        let ξ := corrLength L β
        let B := markedBlock L β (fun _ _ _ _ => 1)
        let hsB θ := volumeBiased L β (finLift fun A => volumeBiased L β (finLift fun D =>
          ‖(∑' z : Fin 6 → ℤ, mFourier z θ *
            markedContactKernel L β (fun _ _ _ _ => 1) A (D.image (· + z))) /
            ((flowG L β ^ 2 * chiReal L β * A.card * D.card : ℝ) : ℂ)‖ₑ ^ 2))
        Cb * entryR L ≤ flowTime L β - Klook * Real.log (1 / j) ∧
        boundaryMass L β ≤ ENNReal.ofReal (Cabs * j ^ 2) ∧
        (∀ θ, let R := max 1 (torusFreqNorm θ * ξ)
          R ≤ 4 * Ω →
          let ψ := F22.psiAtFrequency L β θ
          Summable (fun z => (sigmaLaw L β z : ℂ) • mFourier z θ) ∧
          ψ / C ≤ phi L β θ ∧ phi L β θ ≤ C * ψ ∧ ‖markRayleigh L β θ‖ ≤ C * ψ ∧
          |(phi L β θ)⁻¹ - 1 - (torusFreqNorm θ * ξ) ^ 2 / 12| ≤ C * R ^ 4 * Real.sqrt j ∧
          |F22.scalarAttachmentRatio L β θ - 1| ≤ C * R ^ 4 * j * Real.log (1 / j)) ∧
        (∀ θ, torusFreqNorm θ * ξ ≤ 2 * Ω →
          F22.operatorProfileError L β θ ≤ ENNReal.ofReal (C * j ^ (1 / 288 : ℝ))) ∧
        (∀ θ, Ω < torusFreqNorm θ * ξ →
          F22.clusterOperatorNorm L β θ B ≤ ENNReal.ofReal (C * j ^ (1 / 288 : ℝ))) ∧
        (∀ θ, F22.clusterOperatorNorm L β θ B ≤ 33 / 32) ∧
        (∫⁻ θ, hsB θ ∂nuMeasure L β) ≤ ENNReal.ofReal Cabs ∧
        (∫⁻ θ, ENNReal.ofReal (phi L β θ ^ 4) ∂nuMeasure L β) ≤ ENNReal.ofReal Cabs)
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
    (h_entry_early_finite_marked_profiles :
    ∃ Cb > (0 : ℝ), ∀ Klook ≥ (0 : ℝ), ∃ K ≥ max 1 Klook,
    ∃ C > (0 : ℝ), ∃ L₀ : ℕ, 1 ≤ L₀ ∧ ∀ L : ℕ, L₀ ≤ L →
      ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
      entryS0 L / 32 ≤ flowTime L β → flowTime L β ≤ entryS0 L →
      let j := entryJ L
      let Ω := j ^ (-(1 / 1000000 : ℝ))
      let ψ := F22.psiAtFrequency L β
      Cb * entryR L ≤ flowTime L β - K * Real.log (1 / j) ∧
      (∀ θ, torusFreqNorm θ * corrLength L β ≤ 2 * Ω →
        let Φ := volumeBiased L β (fun A =>
          ENNReal.ofReal (normalizedVolume L β A ^ 2 * ‖fourierMark θ A‖ ^ 2))
        let u := normalizedMark L β θ
        let p (n : ℕ) := clusterInner L β u (fun A => (normalizedVolume L β A ^ n : ℂ) * u A)
        let err := F22.operatorProfileError L β θ
        0 < phi L β θ ∧ Summable (fun z => (sigmaLaw L β z : ℂ) • mFourier z θ) ∧
        Φ < ⊤ ∧ err < ⊤ ∧
        (∀ n ∈ [1, 2], Integrable (fun q => conj (u q.1) * (normalizedVolume L β q.1 ^ n : ℂ) * u q.1)
          (rootedLaw L β)) ∧
        |(phi L β θ)⁻¹ - 1 - (torusFreqNorm θ * corrLength L β) ^ 2 / 12| +
          |F22.scalarAttachmentRatio L β θ - 1| +
          |(markedKernelHat L β θ).re / phi L β θ ^ 2 - 1| +
          |Φ.toReal / phi L β θ ^ 2 - 1 - 2 * ψ θ| + err.toReal ≤ C * j ^ (2 / 100000 : ℝ) ∧
        ‖p 1 - (ψ θ : ℂ)‖ + ‖p 2 - (ψ θ * (1 + 2 * ψ θ) : ℝ)‖ ≤ C * j ^ (2 / 100000 : ℝ) ∧
        markVariance L β θ ≤ ENNReal.ofReal (C * j ^ (3 / 5 - 4 / 1000000 : ℝ))) ∧
      (∀ k : Fin 3 → UnitAddTorus (Fin 6), ∑ i, k i = 0 →
        (∀ i, torusFreqNorm (k i) * corrLength L β ≤ 2 * Ω) →
        let F (A : Set (Fin 6 → ℤ)) := (normalizedVolume L β A : ℂ) * ∏ i, fourierMark (k i) A
        Integrable (fun q => F q.1) (rootedLaw L β) ∧
        ‖volumeBiasedComplex L β (fun _ => F) - (∏ i, ψ (k i) : ℝ)‖ ≤ C * j ^ (2 / 100000 : ℝ)) ∧
      let square := ∑' (x : Fin 6 → ℤ) (y : Fin 6 → ℤ) (z : Fin 6 → ℤ),
        twoPoint L β x * twoPoint L β (y - x) * twoPoint L β (z - y) * twoPoint L β (-z)
      let Δ := flowV L β ^ 2 * square.toReal / chiReal L β
      square < ⊤ ∧ 0 < flowLambda L β ∧ |Δ / flowLambda L β - 1| ≤ C * j ^ (1 / 4000000 : ℝ)) :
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
      (entryS0 L / 2 ≤ flowTime L β → entryS0 L / 4 ≤ flowTime L β - Klook * Real.log (1 / j)) := by
  clear h_entry_early_analytic_estimates
  obtain ⟨Cb3, hCb3, L03, hL03, hrng⟩ :=
    entry_correlation_length_dominates_interaction_range_of_inputs h_entry_coarse_early_regime
  obtain ⟨Cb1, C1, c1, hCb1, hC1, hc1, L01, hL01, hcoarse, hclose, hvol, hmomtp⟩ :=
    h_entry_coarse_early_regime
  obtain ⟨Cb2, Cabs2, hCb2, hCabs2, hraw, hprof⟩ := h_entry_early_alternating_operator
  obtain ⟨Cb4, hCb4, hmk⟩ := h_entry_early_finite_marked_profiles
  obtain ⟨Cb, hCbdef⟩ : ∃ Cb : ℝ, Cb = max Cb1 (max Cb2 (max Cb3 Cb4)) := ⟨_, rfl⟩
  obtain ⟨Cabs, hCabsdef⟩ : ∃ Cabs : ℝ, Cabs = max C1 Cabs2 := ⟨_, rfl⟩
  have hCb1le : Cb1 ≤ Cb := by rw [hCbdef]; exact le_max_left _ _
  have hCb2le : Cb2 ≤ Cb := by
    rw [hCbdef]; exact le_trans (le_max_left _ _) (le_max_right _ _)
  have hCb3le : Cb3 ≤ Cb := by
    rw [hCbdef]; exact le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_max_right _ _)
  have hCb4le : Cb4 ≤ Cb := by
    rw [hCbdef]; exact le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (le_max_right _ _)
  have hCbpos : 0 < Cb := lt_of_lt_of_le hCb1 hCb1le
  have hC1le : C1 ≤ Cabs := by rw [hCabsdef]; exact le_max_left _ _
  have hCabs2le : Cabs2 ≤ Cabs := by rw [hCabsdef]; exact le_max_right _ _
  have hCabspos : 0 < Cabs := lt_of_lt_of_le hC1 hC1le
  -- moment constants
  have hvol' : ∀ k : ℕ, ∃ Ck : ℝ, 0 < Ck ∧ ∃ Lk : ℕ, L01 ≤ Lk ∧ ∀ L : ℕ, Lk ≤ L →
      ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
        Cb1 * entryR L ≤ flowTime L β → flowTime L β ≤ entryS0 L → 1 ≤ k →
        volumeMoment L β k < ⊤ ∧
        (volumeMoment L β k).toReal / (chiReal L β * zetaReal L β ^ (k - 1)) ≤ Ck := by
    intro k
    by_cases hk : 1 ≤ k
    · obtain ⟨Ck, hCk, Lk, hLk, h⟩ := hvol k hk
      exact ⟨Ck, hCk, Lk, hLk, fun L hL β hβ h1 h2 _ => h L hL β hβ h1 h2⟩
    · exact ⟨1, one_pos, L01, le_rfl, fun L _ β _ _ _ h => absurd h hk⟩
  choose Ck hCk Lk hLk0 hLk using hvol'
  have hmom' : ∀ m : ℕ, ∃ Cm : ℝ, 0 < Cm ∧ ∃ Lm : ℕ, L01 ≤ Lm ∧ ∀ L : ℕ, Lm ≤ L →
      ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
        Cb1 * entryR L ≤ flowTime L β → flowTime L β ≤ entryS0 L →
        Summable (fun z => ‖latticeEuclid z‖ ^ (2 * m) * normalizedTwoPoint L β z) ∧
        twoPointMoment L β (2 * m) ≤ Cm * corrLength L β ^ (2 * m) := hmomtp
  choose Cm hCm Lm hLm0 hLm using hmom'
  obtain ⟨Ms, hMs⟩ : ∃ Ms : ℕ → ℝ, ∀ n, Ms n = Cm n + 2 * (4 ^ n * (1 + 4 ^ n * (Cm n + Cm n))) :=
    ⟨_, fun _ => rfl⟩
  -- the moment package on the whole coarse window
  have hmomk : ∀ n : ℕ, 1 ≤ n → ∃ Ln : ℕ, 1 ≤ Ln ∧ ∀ L : ℕ, Ln ≤ L → ∀ β : ℝ≥0,
      (β : ℝ≥0∞) < criticalIntensity L →
      Cb * entryR L ≤ flowTime L β → flowTime L β ≤ entryS0 L →
      volumeMoment L β n < ⊤ ∧
      (volumeMoment L β n).toReal / (chiReal L β * zetaReal L β ^ (n - 1)) ≤ Ck n ∧
      Summable (fun z => ‖latticeEuclid z‖ ^ (2 * n) * normalizedTwoPoint L β z) ∧
      Summable (fun z => ‖latticeEuclid z‖ ^ (2 * n) * sigmaLaw L β z) ∧
      twoPointMoment L β (2 * n) + sigmaMoment L β (2 * n) ≤ Ms n * corrLength L β ^ (2 * n) := by
    intro n hn
    refine ⟨Lk n + Lm n + L01 + L03 + 1, by omega, ?_⟩
    intro L hL β hβ h1 h2
    have hLk' : Lk n ≤ L := by omega
    have hLm' : Lm n ≤ L := by omega
    have hL01' : L01 ≤ L := by omega
    have hL03' : L03 ≤ L := by omega
    have hL1 : 1 ≤ L := by omega
    have hR0 : 0 ≤ entryR L := le_trans zero_le_one (one_le_entryR hL1)
    have h1a : Cb1 * entryR L ≤ flowTime L β :=
      le_trans (mul_le_mul_of_nonneg_right hCb1le hR0) h1
    have h1c : Cb3 * entryR L ≤ flowTime L β :=
      le_trans (mul_le_mul_of_nonneg_right hCb3le hR0) h1
    obtain ⟨hv1, hv2⟩ := hLk n L hLk' β hβ h1a h2 hn
    obtain ⟨hs1, ht1⟩ := hLm n L hLm' β hβ h1a h2
    have hG := (hcoarse L hL01').1 β hβ h1a h2
    have hrg := hrng L hL03' β hβ h1c h2
    have hGhalf : 1 / 2 ≤ flowG L β := hG
    obtain ⟨hss, hsb⟩ := entryStrictVar_sigma_moment_bound hL1 hβ hGhalf hrg n (hCm n).le ht1
    refine ⟨hv1, hv2, hs1, hss, ?_⟩
    have hξ : 0 ≤ corrLength L β ^ (2 * n) := (even_two_mul n).pow_nonneg _
    rw [hMs n, add_mul]
    exact add_le_add ht1 hsb
  refine ⟨Cb, c1, 2 * C1, Cabs, hCbpos, hc1, by positivity, hCabspos, ?_⟩
  intro Klook momentOrder profileOrder hKlook
  obtain ⟨Cop, hCop, Lop, hLop1, hop⟩ := hprof Klook hKlook
  obtain ⟨K4, hK4, C4, hC4, L4, hL41, hmkL⟩ := hmk Klook hKlook
  have hCop0 : 0 < Cop := lt_trans hCb2 hCop
  obtain ⟨H, hHdef⟩ : ∃ H : ℝ, H = 1 / c1 + 2 + C1 + 3 * C1 ^ 2 + Cop + 6 * Cabs2 + 1 :=
    ⟨_, rfl⟩
  have hH1 : 1 ≤ H := by
    rw [hHdef]
    have : 0 ≤ 1 / c1 := by positivity
    have : 0 ≤ C1 ^ 2 := by positivity
    linarith
  have hHc1 : 1 / c1 ≤ H := by
    rw [hHdef]; have : 0 ≤ C1 ^ 2 := by positivity
    linarith
  have hH2 : 2 ≤ H := by
    rw [hHdef]; have : 0 ≤ 1 / c1 := by positivity
    have : 0 ≤ C1 ^ 2 := by positivity
    linarith
  have hHC1 : C1 ≤ H := by
    rw [hHdef]; have : 0 ≤ 1 / c1 := by positivity
    have : 0 ≤ C1 ^ 2 := by positivity
    linarith
  have hHC1' : 3 * C1 ^ 2 ≤ H := by
    rw [hHdef]; have : 0 ≤ 1 / c1 := by positivity
    linarith
  have hHCop : Cop ≤ H := by
    rw [hHdef]; have : 0 ≤ 1 / c1 := by positivity
    have : 0 ≤ C1 ^ 2 := by positivity
    linarith
  have hHCabs : 6 * Cabs2 ≤ H := by
    rw [hHdef]; have : 0 ≤ 1 / c1 := by positivity
    have : 0 ≤ C1 ^ 2 := by positivity
    linarith
  -- the window facts on [s0/32, s0], used for the polynomial test bound
  obtain ⟨Lε, hLε01, hLε⟩ := hclose (1 / 2) (by norm_num)
  obtain ⟨LR, hLR1, hLR⟩ := entryStrictVarFresh_R_large (32 * (Cb + Klook + 1))
  obtain ⟨LjR, hLjR1, hLjR⟩ := entryStrictVarFresh_jR_small (1 / C1) (by positivity)
  have hrest : ∃ L2 : ℕ, ∀ L : ℕ, L2 ≤ L → ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
      entryS0 L / 32 ≤ flowTime L β → flowTime L β ≤ entryS0 L →
      let j := entryJ L
      let hsB (θ : UnitAddTorus (Fin 6)) := volumeBiased L β (finLift fun A =>
        volumeBiased L β (finLift fun D =>
          ‖(∑' z : Fin 6 → ℤ, mFourier z θ *
            markedContactKernel L β (fun _ _ _ _ => 1) A (D.image (· + z))) /
            ((flowG L β ^ 2 * chiReal L β * A.card * D.card : ℝ) : ℂ)‖ₑ ^ 2))
      j / H ≤ flowLambda L β ∧ flowLambda L β ≤ H * j ∧
      H⁻¹ ≤ flowG L β ∧ flowG L β ≤ H ∧ H⁻¹ ≤ flowV L β ∧ flowV L β ≤ H ∧
      |gRate L β| + |vRate L β| + |uRate L β| ≤ H * j ∧
      |timeDeriv L (flowLambda L) β| ≤ H * j ^ 2 ∧
      eta1 L β + eta2 L β + (⨆ k, markVariance L β k) ≤ ENNReal.ofReal (H * j) ∧
      boundaryMass L β ≤ ENNReal.ofReal (H * j ^ (3 / 5 : ℝ)) ∧
      (∫⁻ k, ENNReal.ofReal (phi L β k ^ 4) ∂nuMeasure L β) ≤ ENNReal.ofReal H ∧
      (∀ k, torusFreqNorm k * corrLength L β ≤ 2 * j ^ (-(1 / 128 : ℝ)) →
        F22.operatorProfileError L β k ≤ ENNReal.ofReal (H * j ^ (1 / 288 : ℝ))) ∧
      (∀ k, j ^ (-(1 / 128 : ℝ)) < torusFreqNorm k * corrLength L β →
        F22.clusterOperatorNorm L β k (markedBlock L β (fun _ _ _ _ => 1)) ≤
          ENNReal.ofReal (H * j ^ (1 / 288 : ℝ))) ∧
      (∀ k, F22.clusterOperatorNorm L β k (markedBlock L β (fun _ _ _ _ => 1)) ≤ 33 / 32) ∧
      (∫⁻ k, hsB k ∂nuMeasure L β) ≤ ENNReal.ofReal (H / flowG L β ^ 4) := by
    refine ⟨Lop + L01 + Lε + L03 + LR + LjR + 1, ?_⟩
    intro L hL β hβ h1 h2
    have hLop' : Lop ≤ L := by omega
    have hL01' : L01 ≤ L := by omega
    have hLε' : Lε ≤ L := by omega
    have hLR' : LR ≤ L := by omega
    have hLjR' : LjR ≤ L := by omega
    have hL1 : 1 ≤ L := by omega
    dsimp only
    have hRL := hLR L hLR'
    have hR1 := one_le_entryR hL1
    have hR0 : 0 ≤ entryR L := by linarith
    have hS0 : entryS0 L = entryR L ^ 2 := rfl
    have hCbR : Cb * entryR L ≤ entryS0 L / 32 := by
      have hscale : Cb ≤ entryR L / 32 := by linarith only [hRL, hKlook]
      rw [show entryS0 L = entryR L * entryR L from sq _, mul_div_right_comm]
      exact mul_le_mul_of_nonneg_right hscale hR0
    have hcb1 : Cb1 * entryR L ≤ flowTime L β :=
      le_trans (mul_le_mul_of_nonneg_right hCb1le hR0) (le_trans hCbR h1)
    have hjpos : 0 < entryJ L := entryJ_pos hL1
    have hjle : entryJ L ≤ 1 := by
      have := Auxiliary269.entryJ_le hL1
      have hL' : (1 : ℝ) ≤ L := by exact_mod_cast hL1
      refine le_trans this ?_
      rw [div_le_one (by positivity)]
      linarith
    obtain ⟨-, -, -, -, -, -, -, hlam1, hlam2, hrates, hvar1, hvar2, -, -⟩ :=
      (hcoarse L hL01').2.2.2 β hβ hcb1 h2
    have hcl := hLε L hLε' β hβ hcb1 h2
    have hG1 : |flowG L β - 1| ≤ 1 / 2 := by
      have := abs_nonneg (flowV L β - 1); have := abs_nonneg (flowS L β / entryQJ L - 1)
      linarith
    have hV1 : |flowV L β - 1| ≤ 1 / 2 := by
      have := abs_nonneg (flowG L β - 1); have := abs_nonneg (flowS L β / entryQJ L - 1)
      linarith
    have hop' := (hop L (by omega)).2.1 β hβ h1 h2
    dsimp only at hop'
    obtain ⟨-, hbm, -, herr, hopΩ, hop33, hhsB, hphi4⟩ := hop'
    have hjR := hLjR L hLjR'
    have hjR' : C1 * (entryJ L * (1 + entryR L ^ 2)) ≤ 1 := by
      have := mul_le_mul_of_nonneg_left hjR hC1.le
      rwa [mul_one_div_cancel hC1.ne'] at this
    have hβ0 : 0 < β := by
      apply entryStrictVarFresh_pos_of_time (L := L)
      have hR32 : 32 ≤ entryR L := by linarith
      have h32 : (1 : ℝ) ≤ entryS0 L / 32 := by
        have := mul_le_mul hR32 hR32 (by norm_num) hR0
        rw [hS0, sq]; linarith
      linarith
    have hSE := scalar_evolution hL1 hβ0 hβ
    exact entryStrictVarFresh_rest_facts hL1 hc1 hC1 hCabs2 hHc1 hH2 hHC1 hHC1' hHCop hHCabs
      hlam1 hlam2 hG1 hV1 hrates hvar1 hvar2 hjR' hSE.2.2.2 hbm herr hopΩ hop33 hhsB hphi4
  have hmomk' : ∀ n : ℕ, ∃ Ln : ℕ, 1 ≤ Ln ∧ ∀ L : ℕ, Ln ≤ L → ∀ β : ℝ≥0,
      (β : ℝ≥0∞) < criticalIntensity L →
      Cb * entryR L ≤ flowTime L β → flowTime L β ≤ entryS0 L → 1 ≤ n →
      volumeMoment L β n < ⊤ ∧
      (volumeMoment L β n).toReal / (chiReal L β * zetaReal L β ^ (n - 1)) ≤ Ck n ∧
      Summable (fun z => ‖latticeEuclid z‖ ^ (2 * n) * normalizedTwoPoint L β z) ∧
      Summable (fun z => ‖latticeEuclid z‖ ^ (2 * n) * sigmaLaw L β z) ∧
      twoPointMoment L β (2 * n) + sigmaMoment L β (2 * n) ≤ Ms n * corrLength L β ^ (2 * n) := by
    intro n
    by_cases hn : 1 ≤ n
    · obtain ⟨Ln, hLn1, hLn⟩ := hmomk n hn
      exact ⟨Ln, hLn1, fun L hL β hβ h1 h2 _ => hLn L hL β hβ h1 h2⟩
    · exact ⟨1, le_rfl, fun L _ β _ _ _ h => absurd h hn⟩
  choose Ln hLn1 hLn using hmomk'
  have hmomN : ∀ N : ℕ, ∃ L1 : ℕ, ∀ L : ℕ, L1 ≤ L → ∀ β : ℝ≥0,
      (β : ℝ≥0∞) < criticalIntensity L →
      entryS0 L / 32 ≤ flowTime L β → flowTime L β ≤ entryS0 L →
      ∀ n : ℕ, 1 ≤ n → n ≤ N →
        volumeMoment L β n ≤ ENNReal.ofReal (Ck n * chiReal L β * zetaReal L β ^ (n - 1)) ∧
        twoPointMoment L β (2 * n) + sigmaMoment L β (2 * n) ≤
          Ms n * corrLength L β ^ (2 * n) := by
    intro N
    refine ⟨(∑ n ∈ Finset.range (N + 1), Ln n) + LR + 1, ?_⟩
    intro L hL β hβ h1 h2 n hn hnN
    have hLnL : Ln n ≤ L := by
      have := Finset.single_le_sum (f := Ln) (fun _ _ => Nat.zero_le _)
        (Finset.mem_range.2 (by omega : n < N + 1))
      omega
    have hLR' : LR ≤ L := by omega
    have hL1 : 1 ≤ L := by omega
    have hRL := hLR L hLR'
    have hR0 : 0 ≤ entryR L := le_trans zero_le_one (one_le_entryR hL1)
    have hR32 : 32 ≤ entryR L := by linarith
    have hCbR : Cb * entryR L ≤ entryS0 L / 32 := by
      have hscale : Cb ≤ entryR L / 32 := by linarith only [hRL, hKlook]
      rw [show entryS0 L = entryR L * entryR L from sq _, mul_div_right_comm]
      exact mul_le_mul_of_nonneg_right hscale hR0
    obtain ⟨hv1, hv2, -, -, hv5⟩ := hLn n L hLnL β hβ (le_trans hCbR h1) h2 hn
    refine ⟨?_, hv5⟩
    have hb : (β : ℝ) ≥ 0 := β.coe_nonneg
    have hβ' : ENNReal.ofReal (β : ℝ) < criticalIntensity L := by simpa using hβ
    have hχ := chiReal_pos hβ'
    have hζ : 0 < zetaReal L β := lt_of_lt_of_le zero_lt_one (one_le_zetaReal hβ')
    have hden : 0 < chiReal L β * zetaReal L β ^ (n - 1) := by positivity
    have h3 : (volumeMoment L β n).toReal ≤ Ck n * (chiReal L β * zetaReal L β ^ (n - 1)) :=
      (div_le_iff₀ hden).1 hv2
    rw [← ENNReal.ofReal_toReal hv1.ne]
    exact ENNReal.ofReal_le_ofReal (by rw [mul_assoc]; exact h3)
  have hcf : ∀ m : ℕ, ∃ C : ℝ, 0 < C ∧ ∃ L0 : ℕ, 1 ≤ L0 ∧ ∀ L : ℕ, L0 ≤ L → ∀ β : ℝ≥0,
      (β : ℝ≥0∞) < criticalIntensity L →
      entryS0 L / 2 ≤ flowTime L β → flowTime L β ≤ entryS0 L →
      ∀ (θ : UnitAddTorus (Fin 6)) (c : ℝ), 0 < c → c ≤ phi L β θ →
      torusFreqNorm θ * corrLength L β ≤ 2 * entryJ L ^ (-(1 / 128 : ℝ)) →
      let X := fourierMark θ
      let inner := clusterInner L β
      Summable (fun z => (sigmaLaw L β z : ℂ) • mFourier z θ) ∧
      ∀ f g : Set (Fin 6 → ℤ) → ℂ, IsCovariant θ f → IsCovariant θ g →
        (∀ A : Finset (Fin 6 → ℤ), A.Nonempty →
          max ‖f A‖ ‖g A‖ ≤ 1 + normalizedVolume L β A ^ m) →
        Integrable (fun q => conj (f q.1) * contactOperator L β g q.1) (rootedLaw L β) ∧
        Integrable (fun q => conj (f q.1) * X q.1) (rootedLaw L β) ∧
        Integrable (fun q => conj (X q.1) * g q.1) (rootedLaw L β) ∧
        ‖inner f (contactOperator L β g) -
          (F22.scalarAttachmentRatio L β θ : ℂ) * inner f X * inner X g‖ ≤
            C / c * entryJ L ^ (1 / 600 : ℝ) :=
    fun m => entryStrictVar_cform m H hH1 Ck Ms hrest hmomN
  choose Cform hCform Lcf hLcf1 hLcf using hcf
  obtain ⟨Bm, hBmdef⟩ : ∃ Bm : ℝ, Bm = Ck 3 + Ck 5 := ⟨_, rfl⟩
  have hBm : 0 < Bm := by rw [hBmdef]; exact add_pos (hCk 3) (hCk 5)
  have hHpos : 0 < H := by linarith
  obtain ⟨L2, hL2⟩ := hrest
  obtain ⟨cq, Cq, hcq, -, hq⟩ := entry_parameters.2
  refine ⟨Cop + C4, 8 * Real.sqrt (Bm * H), by linarith, by positivity, Cform,
    fun k => Ck k + Ms k, ?_⟩
  intro ε hε
  obtain ⟨δ, hδ, hδcl⟩ := entryStrictVarFresh_scalar_closeness ε hε
  obtain ⟨Lε2, hLε2_01, hLε2⟩ := hclose δ hδ
  obtain ⟨LjR2, hLjR2_1, hLjR2⟩ := entryStrictVarFresh_jR_small (ε * c1 / C1) (by positivity)
  refine ⟨L2 + Lε2 + LjR2 + (∑ n ∈ Finset.range (momentOrder + 1), Ln n) + Lk 3 + Lk 5 +
    (∑ m ∈ Finset.range (profileOrder + 1), Lcf m) + L4 + Lop + L03 + L01 + LR + 1,
    by omega, ?_⟩
  intro L hL
  have hL2' : L2 ≤ L := by omega
  have hLε2' : Lε2 ≤ L := by omega
  have hLjR2' : LjR2 ≤ L := by omega
  have hLk3 : Lk 3 ≤ L := by omega
  have hLk5 : Lk 5 ≤ L := by omega
  have hL4' : L4 ≤ L := by omega
  have hLop' : Lop ≤ L := by omega
  have hL01' : L01 ≤ L := by omega
  have hLR' : LR ≤ L := by omega
  have hL1 : 1 ≤ L := by omega
  have hRL := hLR L hLR'
  have hR1 := one_le_entryR hL1
  have hR0 : 0 ≤ entryR L := by linarith
  have hS0 : entryS0 L = entryR L * entryR L := sq _
  have hS0nn : 0 ≤ entryS0 L := by rw [hS0]; exact mul_nonneg hR0 hR0
  obtain ⟨hR32, hCbR0, hbig0, hKR0⟩ := entryStrictVarFresh_R_facts hCbpos hKlook hRL
  have hCbR : Cb * entryR L ≤ entryS0 L / 32 := by rw [hS0]; exact hCbR0
  have hbig : (Cb + Klook) * entryR L ≤ entryS0 L / 32 := by rw [hS0]; exact hbig0
  have hKR : Klook * entryR L ≤ entryS0 L / 32 := by rw [hS0]; exact hKR0
  have hjpos : 0 < entryJ L := entryJ_pos hL1
  have hqJ : 0 < entryQJ L := by
    have h := (hq L hL1).1
    have hL' : (0 : ℝ) < L := by exact_mod_cast hL1
    exact lt_of_lt_of_le (by positivity) h
  have hcoarseL := hcoarse L hL01'
  have hjR2 := hLjR2 L hLjR2'
  refine ⟨hCbR, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine entryStrictVarFresh_strict hC1 hL1 ?_
    intro β hβ h1 h2
    have hs0 : Cb1 * entryR L ≤ flowTime L β :=
      le_trans (mul_le_mul_of_nonneg_right hCb1le hR0)
        (le_trans hCbR (le_trans (by linarith) h1))
    obtain ⟨-, -, -, -, -, -, -, -, -, -, hv1, hv2, -, -⟩ := hcoarseL.2.2.2 β hβ hs0 h2
    exact ⟨hv1, hv2⟩
  · exact entryStrictVarFresh_energy_mono hCb1le hC1le hR0 hcoarseL.2.1
  · exact entryStrictVarFresh_weak_mono hCb1le hC1le hR0 hcoarseL.2.2.1
  · exact entryStrictVarFresh_op_mono hL1 hCop0 hCabs2le (by linarith) hbig hKlook
      ((hop L hLop').2.1)
  · intro β hβ h1 h2
    have h132 : entryS0 L / 32 ≤ flowTime L β := by linarith
    have hm := hmkL L hL4' β hβ h132 h2
    dsimp only at hm
    obtain ⟨-, hper, htri, hsq, -, hΔ⟩ := hm
    have hrest' := hL2 L hL2' β hβ h132 h2
    dsimp only at hrest'
    obtain ⟨-, -, -, -, -, -, -, -, hvarH, -, hphi4H, -, -, -, -⟩ := hrest'
    have hs1 : Cb1 * entryR L ≤ flowTime L β :=
      le_trans (mul_le_mul_of_nonneg_right hCb1le hR0) (le_trans hCbR h132)
    have hv3 := (hLk 3 L hLk3 β hβ hs1 h2 (by norm_num)).2
    have hv5 := (hLk 5 L hLk5 β hβ hs1 h2 (by norm_num)).2
    have hm2 := entryStrictVarFresh_vb_pow_le hβ 2 (C := Bm)
      (hv3.trans (by rw [hBmdef]; linarith [hCk 5]))
    have hm4 := entryStrictVarFresh_vb_pow_le hβ 4 (C := Bm)
      (hv5.trans (by rw [hBmdef]; linarith [hCk 3]))
    have hjC : 0 ≤ entryJ L ^ (2 / 100000 : ℝ) := by positivity
    have hjC' : 0 ≤ entryJ L ^ (1 / 4000000 : ℝ) := by positivity
    have hCC : C4 ≤ Cop + C4 := by linarith
    refine ⟨?_, hsq, entryStrictVarFresh_integrable_phi4 hβ hphi4H,
      entryStrictVarFresh_mono_C hΔ hCC hjC', ?_, ?_, ?_, ?_⟩
    · obtain ⟨hl0, hl1⟩ := entryStrictVarFresh_log_le_R hL1
      have : Klook * Real.log (1 / entryJ L) ≤ Klook * entryR L :=
        mul_le_mul_of_nonneg_left hl1 hKlook
      linarith
    · intro θ hθ
      obtain ⟨-, a, b, c, d, e, f, g⟩ := hper θ hθ
      refine ⟨a, b, c, entryStrictVarFresh_mono_C e hCC hjC, d,
        entryStrictVarFresh_mono_C f hCC hjC, ?_⟩
      refine g.trans (ENNReal.ofReal_le_ofReal ?_)
      exact mul_le_mul_of_nonneg_right hCC (by positivity)
    · intro k hk hk2
      have := htri k hk hk2
      dsimp only at this ⊢
      obtain ⟨a, b⟩ := this
      exact ⟨a, entryStrictVarFresh_mono_C b hCC hjC⟩
    · exact entryStrictVarFresh_marked_clause hL1 hβ hBm hHpos rfl hm2 hm4 hvarH
    · intro m hm θ c hc hcphi hθ
      have hmL : Lcf m ≤ L := by
        have := Finset.single_le_sum (f := Lcf) (fun _ _ => Nat.zero_le _)
          (Finset.mem_range.2 (by omega : m < profileOrder + 1))
        omega
      exact hLcf m L hmL β hβ h1 h2 θ c hc hcphi hθ
  · intro β hβ h1 h2
    dsimp only
    have h132 : entryS0 L / 32 ≤ flowTime L β := by linarith
    have hs1 : Cb1 * entryR L ≤ flowTime L β :=
      le_trans (mul_le_mul_of_nonneg_right hCb1le hR0) (le_trans hCbR h132)
    have hβ' : ENNReal.ofReal (β : ℝ) < criticalIntensity L := by simpa using hβ
    have hχ := chiReal_pos hβ'
    have hζ : 0 < zetaReal L β := lt_of_lt_of_le zero_lt_one (one_le_zetaReal hβ')
    obtain ⟨-, -, hSp, -, -, -, -, hlam1, hlam2, hrates, hvar1, hvar2, -, -⟩ :=
      hcoarseL.2.2.2 β hβ hs1 h2
    have hcl := hLε2 L hLε2' β hβ hs1 h2
    obtain ⟨hBc, hlc⟩ := entryStrictVarFresh_B_lambda hqJ hSp hδcl hcl
    have hlam0 : 0 < flowLambda L β := lt_of_lt_of_le (mul_pos hc1 hjpos) hlam1
    refine ⟨hlam0, hχ, hζ, entryStrictVarFresh_corrLength_pos hβ hSp, hqJ, hlam1,
      hlam2.trans (mul_le_mul_of_nonneg_right hC1le hjpos.le),
      entryStrictVarFresh_var_eps hC1 hε hL1 hlam1 hvar1 hvar2 hjR2, hBc, hlc, ?_, ?_⟩
    · intro k hk hkm
      have hLn' : Ln k ≤ L := by
        have := Finset.single_le_sum (f := Ln) (fun _ _ => Nat.zero_le _)
          (Finset.mem_range.2 (by omega : k < momentOrder + 1))
        omega
      obtain ⟨v1, v2, s1, s2, v5⟩ := hLn k L hLn' β hβ
        (le_trans hCbR (le_trans (by linarith) h1)) h2 hk
      have hMs0 : 0 ≤ Ms k := by
        rw [hMs k]
        have := hCm k
        positivity
      have hξ : 0 ≤ corrLength L β ^ (2 * k) := (even_two_mul k).pow_nonneg _
      refine ⟨v1, v2.trans (by linarith [hCk k]), s1, s2, ?_⟩
      refine v5.trans ?_
      exact mul_le_mul_of_nonneg_right (by linarith [hCk k]) hξ
    · intro h2'
      obtain ⟨hl0, hl1⟩ := entryStrictVarFresh_log_le_R hL1
      have : Klook * Real.log (1 / entryJ L) ≤ Klook * entryR L :=
        mul_le_mul_of_nonneg_left hl1 hKlook
      linarith

end Z6
