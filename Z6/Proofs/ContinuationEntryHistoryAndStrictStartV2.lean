module
public import Mathlib
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.Defs.EntryStanding
public import Z6.Defs.Sec7
public import Z6.Defs.Sec8
public import Z6.Defs.Sec9
public import Z6.Defs.Sec10
import Z6.Proofs.ContinuationEntryHistoryAndStrictStartAux
import Z6.Assembly.BetaLeFlowB
import Z6.Assembly.VFlow
import Z6.Assembly.UFlow
import Z6.Assembly.LambdaFlow
import Z6.Proofs.EntryCalibratedScalarSlopes
import Z6.Proofs.EntryWalkInitialScalarLimits

public section
open Classical MeasureTheory Filter Set UnitAddTorus
open scoped DiscreteConvolution NNReal ENNReal Topology ComplexConjugate RealInnerProductSpace
namespace Z6
open Auxiliary1840
set_option linter.unusedVariables false in
/-- boot:continuation -/
theorem continuation_entry_history_and_strict_start_of_inputs_v2
    (_h_entry_history_sigma_fourth_moment : ∀ (δ M c₀ : ℝ) (K K' : ℕ → ℝ),
    ∃ Cσ : ℝ, ∀ (L : ℕ) (T : ℝ), EntryHistory L δ M c₀ K K' T → EntrySigmaFourthMoment Cσ L)
    (h_entry_coarse_stopped_intensity_range :
    ∃ L₀ : ℕ, 1 ≤ L₀ ∧ ∀ L : ℕ, L₀ ≤ L →
    ∀ ε₀ Cstar T : ℝ, 0 < ε₀ → ε₀ ≤ 1 / 2 → 0 < Cstar →
      let βe := (1 - entryJ L ^ (1 / 100 : ℝ)).toNNReal
      let te := flowTime L βe
      let J := fun z => ENNReal.ofReal (interaction L z)
      let K4 := fun β : ℝ≥0 =>
        let τ := twoPoint L β
        let τ2 := τ ⋆ᵣ₊ τ
        J ⋆ᵣ₊ (τ2 ⋆ᵣ₊ τ2)
      let stop₁ := fun β : ℝ≥0 =>
        |flowG L β - 1| + |flowV L β - 1| + |flowS L β / entryQJ L - 1|
      let stop₂ := fun β : ℝ≥0 => |gRate L β| + |vRate L β| + |uRate L β|
      let stop₃ := fun β : ℝ≥0 => ⨆ z, K4 β z
      let good := fun β : ℝ≥0 => stop₁ β ≤ ε₀ ∧ stop₂ β ≤ ε₀ ∧ stop₃ β ≤ ENNReal.ofReal (Cstar * entryJ L * chiReal L β)
      te ≤ T → T ≤ entryS0 L →
      (∀ γ : ℝ≥0, (γ : ℝ≥0∞) < criticalIntensity L → te ≤ flowTime L γ → flowTime L γ ≤ T → good γ) →
      ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L → te ≤ flowTime L β → flowTime L β ≤ T → βe ≤ β ∧ (β : ℝ) - βe ≤ 2 * Real.exp (-te) ∧ (β : ℝ) ≤ 2 ∧
        1 / 2 ≤ (β : ℝ) ∧ (β : ℝ) ≤ 3 / 2)
    (h_entry_correlation_length_dominates_interaction_range :
    ∃ Cb > (0 : ℝ), ∃ L₀ : ℕ, 1 ≤ L₀ ∧ ∀ L : ℕ, L₀ ≤ L → ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L → Cb * entryR L ≤ flowTime L β → flowTime L β ≤ entryS0 L →
      ∀ z : Fin 6 → ℤ, 0 < interaction L z → ‖latticeEuclid z‖ ≤ corrLength L β)
    (h_entry_coarse_early_regime :
    ∃ Cb C c : ℝ, 0 < Cb ∧ 0 < C ∧ 0 < c ∧ ∃ L₀ : ℕ, 1 ≤ L₀ ∧
    (∀ L : ℕ, L₀ ≤ L → EntryEarlyG Cb L ∧ EntryBoundedEnergy Cb C L ∧ EntryWeakThreeHalves Cb C L ∧
      ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L → Cb * entryR L ≤ flowTime L β → flowTime L β ≤ entryS0 L →
        let J := fun z => ENNReal.ofReal (interaction L z)
        let τ := twoPoint L β
        let τ2 := τ ⋆ᵣ₊ τ
        let Jhat := fun θ : UnitAddTorus (Fin 6) => ∑' z, (interaction L z : ℂ) * mFourier z θ
        let d := fun θ => 1 - (Jhat θ).re
        0 < flowG L β ∧ 0 < flowV L β ∧ 0 < flowS L β ∧ DifferentiableWithinAt ℝ (flowTime L) (Set.Ici 0) β ∧
        DifferentiableWithinAt ℝ (fun b => Real.log (flowG L b)) (Set.Ici 0) β ∧ DifferentiableWithinAt ℝ (fun b => Real.log (flowV L b)) (Set.Ici 0) β ∧
        DifferentiableWithinAt ℝ (fun b => Real.log (flowS L b)) (Set.Ici 0) β ∧ c * entryJ L ≤ flowLambda L β ∧ flowLambda L β ≤ C * entryJ L ∧
        |gRate L β| + |vRate L β| + |uRate L β| ≤ C * entryJ L ∧ eta1 L β + (⨆ θ, markVariance L β θ) ≤ ENNReal.ofReal (C * entryJ L ^ 2) ∧
        eta2 L β ≤ ENNReal.ofReal (C * entryJ L ^ 2 * entryR L ^ 2) ∧
        (∀ θ, phi L β θ ≤ C / (1 + chiReal L β * d θ)) ∧
        (⨆ z, (J ⋆ᵣ₊ (τ2 ⋆ᵣ₊ τ2)) z) ≤ ENNReal.ofReal (C * entryJ L * chiReal L β)) ∧
    (∀ ε : ℝ, 0 < ε → ∃ Lε : ℕ, L₀ ≤ Lε ∧ ∀ L : ℕ, Lε ≤ L →
      ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L → Cb * entryR L ≤ flowTime L β → flowTime L β ≤ entryS0 L →
        |flowG L β - 1| + |flowV L β - 1| + |flowS L β / entryQJ L - 1| ≤ ε) ∧
    (∀ k : ℕ, 1 ≤ k → ∃ Ck : ℝ, 0 < Ck ∧ ∃ Lk : ℕ, L₀ ≤ Lk ∧ ∀ L : ℕ, Lk ≤ L →
      ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L → Cb * entryR L ≤ flowTime L β → flowTime L β ≤ entryS0 L → volumeMoment L β k < ⊤ ∧
        (volumeMoment L β k).toReal / (chiReal L β * zetaReal L β ^ (k - 1)) ≤ Ck) ∧
    (∀ m : ℕ, ∃ Cm : ℝ, 0 < Cm ∧ ∃ Lm : ℕ, L₀ ≤ Lm ∧ ∀ L : ℕ, Lm ≤ L →
      ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L → Cb * entryR L ≤ flowTime L β → flowTime L β ≤ entryS0 L →
        Summable (fun z => ‖latticeEuclid z‖ ^ (2 * m) * normalizedTwoPoint L β z) ∧ twoPointMoment L β (2 * m) ≤ Cm * corrLength L β ^ (2 * m)))
    (_h_entry_early_analytic_estimates :
    ∃ Cabs > (0 : ℝ),
    ∀ (ε ς τ W P wide Klook C₀ : ℝ) (h r N order rankMax : ℕ),
      0 < ε → 0 < ς → 0 < τ → 0 < W → 0 < P → 0 < wide → 0 ≤ Klook → 0 ≤ C₀ → 1 ≤ h → 1 ≤ r →
    ∃ Cb C radius a cut A : ℝ,
      0 < Cb ∧ 0 < C ∧ 0 < radius ∧ 0 < a ∧ 0 < cut ∧ 0 < A ∧
    ∃ L₀ : ℕ, 1 ≤ L₀ ∧ ∀ L : ℕ, L₀ ≤ L → Cb * entryR L ≤ entryS0 L / 32 - max W Klook * Real.log (1 / entryJ L) ∧
      EntryEarlyRows ε ς τ W P wide h r N radius a cut C C C C C C C C L ∧ ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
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
          (∀ A, f A ≤ ENNReal.ofReal (C₀ / G)) → volumeBiased L β (fun A => f A ^ 2) ≤ ENNReal.ofReal j₀ →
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
        (∀ A : Finset Site, A.Nonempty → f A ≤ ENNReal.ofReal (C₀ / G)) → volumeBiased L β (fun A => finLift f A ^ 2) ≤ ENNReal.ofReal j₀ →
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
          (∀ i : Fin q, cycleSum L β q (markVector [0, i]) < ⊤ ∧ |normalizedCycleSum L β q (markVector [0, i])| + |spatialCycleCoeff L β q i| ≤ bound) ∧
          ∀ m : Fin 3 → Fin q, 2 ≤ (Finset.univ.image m).card → cycleSum L β q (markVector (List.ofFn m)) < ⊤ ∧
            |normalizedCycleSum L β q (markVector (List.ofFn m))| ≤ bound) ∧
        (∀ (n : ℕ) [NeZero n], n ≤ rankMax → ∀ i : Fin n,
          |normalizedPathDeficit L β n| + |normalizedMarkedPathDeficit L β n i| +
            |normalizedSecondMomentPathDeficit L β n| + |spatialPathDeficitCoeff L β n| ≤ bound)))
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
        (∫⁻ θ, ENNReal.ofReal (phi L β θ ^ 4) ∂nuMeasure L β) ≤ ENNReal.ofReal Cabs
    )
    (h_entry_coarse_inputs_for_early_analytic_estimates :
    ∃ Cb c Cabs : ℝ, 0 < Cb ∧ 0 < c ∧ 0 < Cabs ∧ ∀ (Klook A : ℝ) (order : ℕ), 0 ≤ Klook → 0 < A → ∃ Cmom : ℕ → ℝ, ∃ C Cσ : ℝ, 0 < C ∧ 0 < Cσ ∧
    ∃ L₀ : ℕ, 1 ≤ L₀ ∧ ∀ L : ℕ, L₀ ≤ L → EntryEarlyG Cb L ∧ EntryBoundedEnergy Cb Cabs L ∧ EntryWeakThreeHalves Cb Cabs L ∧ EntrySigmaFourthMoment Cσ L ∧
      (∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L → Cb * entryR L ≤ flowTime L β → flowTime L β ≤ entryS0 L →
        let H := Real.log (1 / entryJ L)
        ∀ γ : ℝ≥0, (γ : ℝ≥0∞) < criticalIntensity L → Cb * entryR L ≤ flowTime L γ → flowTime L γ ≤ entryS0 L → |flowTime L β - flowTime L γ| ≤ Klook * H →
          let r := chiReal L γ / chiReal L β
          0 < flowG L β ∧ 0 < chiReal L β ∧ 0 < chiReal L γ ∧ 0 < xiSqReal L β ∧ c * entryJ L ≤ flowLambda L γ ∧ flowLambda L γ ≤ C * entryJ L ∧
          |(xiSqReal L γ / xiSqReal L β) / r - 1| ≤ C * entryJ L * H ∧ |flowG L γ / flowG L β - 1| ≤ C * entryJ L * H) ∧
      ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L → entryS0 L / 32 ≤ flowTime L β → flowTime L β ≤ entryS0 L →
      let j := entryJ L
      let H := Real.log (1 / j)
      let G := flowG L β
      let χ := chiReal L β
      let ξ := corrLength L β
      let ζ := zetaReal L β
      let lam := flowLambda L β
      Cb * entryR L ≤ flowTime L β - Klook * H ∧ c ≤ G ∧ c ≤ flowV L β ∧ flowB L β ≤ Cabs ∧ 0 < ξ ∧ 0 < ζ ∧ 0 < lam ∧ 1 / 2 ≤ (β : ℝ) ∧ (β : ℝ) ≤ 3 / 2 ∧
      DifferentiableWithinAt ℝ (flowTime L) (Set.Ici 0) β ∧ DifferentiableWithinAt ℝ (fun b => Real.log (flowG L b)) (Set.Ici 0) β ∧
      DifferentiableWithinAt ℝ (fun b => Real.log (flowV L b)) (Set.Ici 0) β ∧ DifferentiableWithinAt ℝ (fun b => Real.log (flowS L b)) (Set.Ici 0) β ∧
      DifferentiableWithinAt ℝ (flowLambda L) (Set.Ici 0) β ∧
      |gRate L β| + |vRate L β| + |uRate L β| +
        |timeDeriv L (flowLambda L) β / lam| ≤ Cabs * j ∧ eta1 L β + eta2 L β + (⨆ θ, markVariance L β θ) ≤ ENNReal.ofReal (Cabs * j) ∧
      lossP L β < ⊤ ∧ ((lossP L β).toReal + lossQ L β) / (G ^ 2 * χ ^ 3) ≤ Cabs * j ∧
      (∀ k : ℕ, 1 ≤ k → k ≤ order → volumeMoment L β k < ⊤ ∧ (volumeMoment L β k).toReal / (χ * ζ ^ (k - 1)) ≤ Cmom k ∧
        Summable (fun z => ‖latticeEuclid z‖ ^ (2 * k) * normalizedTwoPoint L β z) ∧ Summable (fun z => ‖latticeEuclid z‖ ^ (2 * k) * sigmaLaw L β z) ∧
        twoPointMoment L β (2 * k) + sigmaMoment L β (2 * k) ≤ Cmom k * ξ ^ (2 * k) ∧
        volumeBiased L β (finLift fun A => ENNReal.ofReal (shapeSpread L β A ^ k)) ≤
          ENNReal.ofReal (Cmom k)) ∧ j ^ (-A) ≤ χ ∧ 0 < clockScale L β ∧
      (clockScale L β)⁻¹ + ((entryJ L)⁻¹ * G * χ)⁻¹ ≤ min (j ^ A) (j ^ (20 : ℕ)) ∧
      ∀ γ : ℝ≥0, γ ≤ β → flowTime L β - Klook * H ≤ flowTime L γ →
        let r := chiReal L γ / χ
        let scale := (1 - r) / (G * r * χ)
        0 < r ∧ scale / 2 ≤ (β : ℝ) - γ ∧ (β : ℝ) - γ ≤ 2 * scale ∧ |((β : ℝ) - γ) - scale| ≤ C * j * H * scale)
    (_h_entry_early_pivotal_and_small_seed_estimates : ∀ (C₀ Klook : ℝ) (hKlook : 0 ≤ Klook),
    (∀ (L : ℕ), 1 ≤ L → ∀ (β : ℝ≥0),
            (β : ℝ≥0∞) < criticalIntensity L → entryS0 L / 32 ≤ flowTime L β → flowTime L β ≤ entryS0 L →
      ∀ (U : Finset (Fin 6 → ℤ)) (u : Fin 6 → ℤ) (R : ℝ), 2 ≤ R →
      let a := entryJ L / (Real.exp ((β : ℝ) * entryJ L) - 1)
      (∫⁻ ω in {ω | ((clusterOff U ω u).encard : ℝ≥0∞) ≤ ENNReal.ofReal R},
          ∑' v : clusterOff U ω u,
            ENNReal.ofReal (Real.exp ((β : ℝ) * a * pivotalDist (closeAt U ω) u v /
              (4 * Real.sqrt R))) ∂percolationMeasure L β) ≤
        ENNReal.ofReal (2 * Real.exp 1) * offMoment L β U 1 u) ∧
    (∀ j : ℕ, 1 ≤ j → ∃ C : ℝ,
      ∀ (L : ℕ), 1 ≤ L → ∀ (β : ℝ≥0),
            (β : ℝ≥0∞) < criticalIntensity L → entryS0 L / 32 ≤ flowTime L β → flowTime L β ≤ entryS0 L → ∀ (U : Finset (Fin 6 → ℤ)) (u : Fin 6 → ℤ),
      let a := entryJ L / (Real.exp ((β : ℝ) * entryJ L) - 1)
      let z := volumeBiased L β (fun A =>
        ((A.encard : ℝ≥0∞) / ENNReal.ofReal (zetaReal L β)) ^ (j + 1))
      (∫⁻ ω, ∑' v : clusterOff U ω u,
          ENNReal.ofReal (((β : ℝ) * a * pivotalDist (closeAt U ω) u v) ^ j)
            ∂percolationMeasure L β) ≤
        ENNReal.ofReal (C * zetaReal L β ^ ((j : ℝ) / 2)) * susceptibility L β *
          (1 + z) ^ (1 / 2 : ℝ)) ∧
    (∀ (L : ℕ), 1 ≤ L → ∀ (β : ℝ≥0),
            (β : ℝ≥0∞) < criticalIntensity L → entryS0 L / 32 ≤ flowTime L β → flowTime L β ≤ entryS0 L →
      ∀ (U : Finset (Fin 6 → ℤ)) (u : Fin 6 → ℤ) (m : ℕ) (R : ℝ), 8 ≤ m → 2 ≤ R →
      let a := entryJ L / (Real.exp ((β : ℝ) * entryJ L) - 1)
      let E : (Bond → Bool) → (Fin 6 → ℤ) → Prop := fun ω v =>
        let σ := closeAt U ω
        ∃ p : (TreeWitnesses.openGraph σ).Walk u v, p.IsPath ∧
          ∃ e₁ e₂ : Bond, e₁ ∈ pivotalBonds σ u v ∧ e₂ ∈ pivotalBonds σ u v ∧ p.edges.idxOf e₁.1 < p.edges.idxOf e₂.1 ∧
            m ≤ ({e ∈ pivotalBonds σ u v |
              p.edges.idxOf e₁.1 ≤ p.edges.idxOf e.1 ∧ p.edges.idxOf e.1 ≤ p.edges.idxOf e₂.1} : Set Bond).ncard ∧
            ∃ w ∈ e₁.1, w ∉ cluster (Function.update σ e₁ false) u ∧
              ((cluster (Function.update (Function.update σ e₁ false) e₂ false) w).encard :
                ℝ≥0∞) ≤ ENNReal.ofReal R
      (∫⁻ ω, ∑' v : clusterOff U ω u,
          (if E ω v then 1 else 0 : ℝ≥0∞) ∂percolationMeasure L β) / susceptibility L β ≤
        ENNReal.ofReal (128 * Real.exp 1 * Real.exp (-((β : ℝ) * a * m / (8 * Real.sqrt R)))) *
          (susceptibility L β / ENNReal.ofReal (a * m)) ^ 2) ∧
    (
    (∀ q₀ : ℝ, 1 < q₀ → ∃ C : ℝ, ∃ L₀ : ℕ, 1 ≤ L₀ ∧ ∀ (L : ℕ), L₀ ≤ L → ∀ (βy βx : ℝ≥0) (R : ℝ),
      (βx : ℝ≥0∞) < criticalIntensity L → βy < βx → entryS0 L / 32 ≤ flowTime L βx → flowTime L βx ≤ entryS0 L →
      flowTime L βx - Klook * Real.log (1 / entryJ L) ≤ flowTime L βy → 0 ≤ R →
      ((βx : ℝ) - βy) * Real.sqrt R ≤ C₀ → ∀ f : Set (Fin 6 → ℤ) → ℝ≥0∞, (∀ A, f A ≤ 1) →
      volumeBiased L βx (fun A =>
          if (A.encard : ℝ≥0∞) ≤ ENNReal.ofReal R then f A else 0) ≤
        ENNReal.ofReal C * (susceptibility L βy / susceptibility L βx) *
          volumeBiased L βy f ^ (1 - 1 / q₀)) ∧
    ∀ r : ℝ, 1 ≤ r → ∃ C : ℝ, ∃ L₀ : ℕ, 1 ≤ L₀ ∧ ∀ (L : ℕ), L₀ ≤ L → ∀ (βy βx : ℝ≥0) (R : ℝ),
      (βx : ℝ≥0∞) < criticalIntensity L → βy < βx → entryS0 L / 32 ≤ flowTime L βx → flowTime L βx ≤ entryS0 L →
      flowTime L βx - Klook * Real.log (1 / entryJ L) ≤ flowTime L βy → 0 ≤ R →
      ((βx : ℝ) - βy) * Real.sqrt R ≤ C₀ → ∀ (U : Finset (Fin 6 → ℤ)) (u : Fin 6 → ℤ), u ∉ U → ∀ next : List (Bond × Bool) → Option Bond,
      let run : (Bond → Bool) → ℕ → List (Bond × Bool) := fun ω m =>
        (fun T : List (Bond × Bool) => (next T).elim T fun e => T ++ [(e, closeAt U ω e)])^[m] []
      let disc : List (Bond × Bool) → Set (Fin 6 → ℤ) := fun T =>
        insert u {v | ∃ p ∈ T, p.2 = true ∧ v ∈ p.1.1}
      let cap := ⌊R⌋₊ + 1
      let N := rangeCount L * cap
      (∀ ω m e, next (run ω m) = some e →
        e ∉ (run ω m).map Prod.fst ∧ 0 < bondRate L e ∧
          (∀ x ∈ e.1, x ∉ U) ∧ ∃ v w, e.1 = s(v, w) ∧ v ∈ disc (run ω m) ∧ w ∉ disc (run ω m)) →
      (∀ ω m, cap ≤ (disc (run ω m)).ncard → next (run ω m) = none) →
      (∀ ω, next (run ω N) = none) →
      (∀ ω : Bond → Bool, (∀ e, ω e = true → 0 < bondRate L e) →
        (disc (run ω N)).ncard < cap → disc (run ω N) = clusterOff U ω u) →
      let p := fun b : ℝ≥0 => 1 - Real.exp (-((b : ℝ) * entryJ L))
      let ratio := fun T : List (Bond × Bool) =>
        (T.map fun ans => if ans.2 = true then p βx / p βy else (1 - p βx) / (1 - p βy)).prod
      (∫⁻ ω in {ω | ((clusterOff U ω u).encard : ℝ≥0∞) ≤ ENNReal.ofReal R},
        ((clusterOff U ω u).encard : ℝ≥0∞) *
          ENNReal.ofReal (ratio (run ω N) ^ r) ∂percolationMeasure L βy) ≤
        ENNReal.ofReal C * offMoment L βy U 1 u))
    (_h_entry_early_finite_marked_profiles :
    ∃ Cb > (0 : ℝ), ∀ Klook ≥ (0 : ℝ), ∃ K ≥ max 1 Klook,
    ∃ C > (0 : ℝ), ∃ L₀ : ℕ, 1 ≤ L₀ ∧ ∀ L : ℕ, L₀ ≤ L → ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L → entryS0 L / 32 ≤ flowTime L β → flowTime L β ≤ entryS0 L →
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
        0 < phi L β θ ∧ Summable (fun z => (sigmaLaw L β z : ℂ) • mFourier z θ) ∧ Φ < ⊤ ∧ err < ⊤ ∧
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
        Integrable (fun q => F q.1) (rootedLaw L β) ∧ ‖volumeBiasedComplex L β (fun _ => F) - (∏ i, ψ (k i) : ℝ)‖ ≤ C * j ^ (2 / 100000 : ℝ)) ∧
      let square := ∑' (x : Fin 6 → ℤ) (y : Fin 6 → ℤ) (z : Fin 6 → ℤ),
        twoPoint L β x * twoPoint L β (y - x) * twoPoint L β (z - y) * twoPoint L β (-z)
      let Δ := flowV L β ^ 2 * square.toReal / chiReal L β
      square < ⊤ ∧ 0 < flowLambda L β ∧ |Δ / flowLambda L β - 1| ≤ C * j ^ (1 / 4000000 : ℝ))
    (_h_entry_large_contact_hilbert_schmidt_from_coarse_history : ∀ (Cb Cenv Ctail : ℝ) (Kvol : ℕ → ℝ) (ς : ℝ) (hς : 0 < ς) (hς₁ : ς ≤ 1 / 100),
    ∃ m : ℕ, 1 ≤ m ∧ ∃ Chs > (0 : ℝ), ∃ L₀ : ℕ, ∀ L ≥ L₀,
      EntryEarlyG Cb L →
      (∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L → entryS0 L / 32 ≤ flowTime L β → flowTime L β ≤ entryS0 L →
        let j := entryJ L
        let w := fun θ : UnitAddTorus (Fin 6) => torusFreqNorm θ * corrLength L β
        volumeBiased L β (fun A => ENNReal.ofReal (normalizedVolume L β A) ^ m) ≤
          ENNReal.ofReal (Kvol m) ∧
        (∀ θ, w θ ≤ j ^ (-(1 / 8) : ℝ) →
          (markedKernelHat L β θ).re ≤ Cenv * (1 + w θ) ^ (-4 + ς)) ∧
        (∫⁻ θ in {θ | j ^ (-(1 / 8) : ℝ) < w θ},
          ENNReal.ofReal ((markedKernelHat L β θ).re ^ 2) ∂nuMeasure L β) ≤
          ENNReal.ofReal (Ctail * j ^ (14 / 100 : ℝ))) → EntryLargeContact Chs L)
    (h_entry_apply_coarse_history_calibration :
    ∃ Cboundary > (0 : ℝ),
    ∀ (n₀ rankMax : ℕ) (ε ν : ℝ), 1 ≤ n₀ → 0 < ε → 0 < ν →
    ∃ N : ℕ, max 2701 (n₀ + 1) ≤ N ∧ Odd N ∧ Cboundary / N ≤ ε / 3 ∧
    ∃ γ₀ > (0 : ℝ), ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ →
    ∃ c > (0 : ℝ), ∀ order : ℕ, 1 ≤ order →
    ∃ K₁ K C : ℝ, 0 < K₁ ∧ K₁ ≤ K ∧ 0 < C ∧
    ∃ j₀ ∈ Set.Ioo (0 : ℝ) 1, ∃ L₀ : ℕ, 1 ≤ L₀ ∧ ∀ L : ℕ, L₀ ≤ L →
      let j := entryJ L
      let H := Real.log (1 / j)
      let a := entryS0 L / 16
      let aStar := a + K₁ * H
      let finalStart := a + K * H
      let ranks := max rankMax (N + 3)
      0 < j ∧ j < j₀ ∧ 1 + entryS0 L ≤ j⁻¹ ∧ finalStart ≤ entryS0 L / 8 ∧
      EntryFixedRank Cboundary ranks ν γ c order C L ∧
      (∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
        aStar ≤ flowTime L β → flowTime L β ≤ entryS0 L →
        F20b.EarlyTopRank ranks γ c C L β ∧ F20b.EarlyCycleSystem ranks ν c order C L β ∧
        F20b.EarlyLossSystem Cboundary ranks ν c order C L β ∧
        ∀ (n : ℕ) [NeZero n], n ≤ n₀ → ∀ i : Fin n,
          let Θ := C * j ^ c + C * Real.exp (-(flowTime L β - aStar) / 2) * j ^ (-C)
          |normalizedPathDeficit L β n - cycleConst (n + 1)| +
          |normalizedMarkedPathDeficit L β n i - cycleConst (n + 2)| +
          |normalizedSecondMomentPathDeficit L β n - cycleConst (n + 1) - 2 * cycleConst (n + 2)| +
          |spatialPathDeficitCoeff L β n -
            (2 * cycleConst (n + 1) + ((n : ℝ) + 2) * spatialConst (n + 3))| ≤
            Cboundary / N + Θ) ∧
      ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
      finalStart ≤ flowTime L β → flowTime L β ≤ entryS0 L →
      (∀ (q : ℕ) [NeZero q], 2 ≤ q → q ≤ n₀ + 2 →
        (∀ i : Fin q, i ≠ 0 →
          cycleSum L β q (markVector [0, i]) < ⊤ ∧
          |normalizedCycleSum L β q (markVector [0, i]) - cycleConst q| ≤ ε ∧
          |spatialCycleCoeff L β q i - spatialCycleConst q i.val| ≤ ε) ∧
        (∀ m : Fin 3 → Fin q, 2 ≤ (Finset.univ.image m).card →
          let target := if Function.Injective m then threeMarkConstDistinct q else threeMarkConstDoubled q
          cycleSum L β q (markVector (List.ofFn m)) < ⊤ ∧
          |normalizedCycleSum L β q (markVector (List.ofFn m)) - target| ≤ ε) ∧
        (2700 ≤ q → Even q →
          cycleSum L β q (markVector [0, 0]) < ⊤ ∧
          |normalizedCycleSum L β q (markVector [0, 0]) - (cycleConst (q - 1) + 2 * cycleConst q)| ≤ ε ∧
          ∀ i : Fin q, i ≠ 0 → ∀ w : EuclideanSpace ℝ (Fin 6), ‖w‖ ≤ 1 →
            let f (p : EuclideanSpace ℝ (Fin 6)) := profilePsi p ^ (q - i.val + 1) *
              profilePsi (p + w) ^ (i.val + 1)
            Integrable f omegaMeasure ∧
            ‖phasedCycleSum L β q i ((corrLength L β)⁻¹ • w) / (cycleUnitU L β q : ℂ) -
              (profilePsi w ^ 2 * ∫ p, f p ∂omegaMeasure : ℝ)‖ ≤ ε)) ∧
      (∀ (n : ℕ) [NeZero n], n ≤ n₀ → ∀ i : Fin n,
        |normalizedPathDeficit L β n - cycleConst (n + 1)| +
        |normalizedMarkedPathDeficit L β n i - cycleConst (n + 2)| +
        |normalizedSecondMomentPathDeficit L β n - cycleConst (n + 1) - 2 * cycleConst (n + 2)| +
        |spatialPathDeficitCoeff L β n -
          (2 * cycleConst (n + 1) + ((n : ℝ) + 2) * spatialConst (n + 3))| ≤ ε) ∧
      let U := cycleUnitU L β 2
      let ζ := zetaReal L β
      0 < U ∧ 0 < ζ ∧ lossP L β < ⊤ ∧ lossP2 L β < ⊤ ∧
      ContDiffAt ℝ 2 (phasedCycleSum L β 2 1) 0 ∧ ContDiffAt ℝ 2 (phasedPathDeficit L β 1) 0 ∧
      |(lossP L β).toReal / U - 1| + |lossQ L β / U - 1| +
        |(lossP2 L β).toReal / (U * ζ) - 3 / 2| +
        |normalizedMarkedPathDeficit L β 1 0 - 1 / 4| +
        |normalizedSecondMomentPathDeficit L β 1 - 3 / 2| ≤ ε ∧
      |spatialCycleCoeff L β 2 1 - 11 / 5| + |spatialPathDeficitCoeff L β 1 - 43 / 20| ≤ ε
    )
    (_h_entry_early_rows_boundary_and_mixed_return : ∀ (W cSrc ς τ wide C₀ : ℝ) (hW : 0 < W) (hcSrc : 0 < cSrc) (hς : 0 < ς) (hτ : 0 < τ) (hwide : 0 < wide) (hC₀ : 0 < C₀),
    ∃ Cb C radius a : ℝ, 0 < Cb ∧ 0 < C ∧ 0 < radius ∧ 0 < a ∧
    ∃ L₀ : ℕ, 1 ≤ L₀ ∧ ∀ L : ℕ, L₀ ≤ L → ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L → entryS0 L / 32 ≤ flowTime L β → flowTime L β ≤ entryS0 L →
      let j := entryJ L
      let w (θ : UnitAddTorus (Fin 6)) := torusFreqNorm θ * corrLength L β
      let row (θ : UnitAddTorus (Fin 6)) :=
        volumeBiased L β (fun A => ENNReal.ofReal
          (((A.encard : ℝ≥0∞).toReal / zetaReal L β) * ‖contactOperator L β (fourierMark θ) A‖ ^ 2))
      let tail (cut : ℝ) := ∫⁻ θ in {θ | cut < w θ},
        ENNReal.ofReal ((markedKernelHat L β θ).re ^ 2) ∂nuMeasure L β
      let ball := {θ | w θ ≤ j ^ (-(1 / 8) : ℝ)}
      let low (z : Fin 6 → ℤ) := min (markedKernel L β z)
        ‖∫ θ in ball, markedKernelHat L β θ * star (mFourier z θ)‖
      (∫⁻ θ, row θ ∂nuMeasure L β) ≤ ENNReal.ofReal (C * j ^ (-(1 / 1000) : ℝ) *
        flowG L β ^ (-(3 / 2) : ℝ)) ∧ tail (2 * j ^ (-(3 / 20) : ℝ)) ≤ ENNReal.ofReal (C * j ^ (14 / 100 : ℝ)) ∧
      tail (j ^ (-(1 / 8) : ℝ)) ≤ ENNReal.ofReal (C * j ^ (14 / 100 : ℝ)) ∧
      (∀ z, IntegrableOn (fun θ => markedKernelHat L β θ * star (mFourier z θ)) ball ∧ 0 ≤ low z ∧ low z ≤ markedKernel L β z) ∧
      scaledNorm L β 3 low ≤ ENNReal.ofReal (C * j ^ (-ς / 8)) ∧
      scaledNorm L β 2 (fun z => markedKernel L β z - low z) ≤
        ENNReal.ofReal (C * j ^ (7 / 100 : ℝ)) ∧
      volumeBiased L β (fun A => boundaryOverlapWeight L β A ^ (100 : ℕ)) ^ (1 / 100 : ℝ) ≤
        ENNReal.ofReal (C * entryJ L ^ (1 / 20 : ℝ)) ∧
      (entryS0 L / 2 ≤ flowTime L β →
        ∀ θ : UnitAddTorus (Fin 6),
          (∀ b : ℝ≥0, b ≤ β → flowTime L β - Real.log (1 / j) / 2 ≤ flowTime L b → radius ≤ torusFreqNorm θ * corrLength L b → a * j ^ 2 ≤ phi L b θ →
            ‖markRayleigh L b θ‖ ≤ τ) ∧
          (markedKernelHat L β θ).re ≤ C * ((1 + w θ) ^ (-4 + ς) + j ^ (1 - ς)) ∧ phi L β θ ≤ C * ((1 + min (w θ) (j ^ (-(1 / 4) : ℝ))) ^ (-2 + ς) + j ^ 2) ∧
          (w θ ≤ wide * j ^ (-(9 / 40) : ℝ) →
            (markedKernelHat L β θ).re ≤ C * (1 + w θ) ^ (-4 + ς) ∧ phi L β θ ≤ C * (1 + w θ) ^ (-2 + ς))) ∧
      (
      let χ := chiReal L β
      let d := entryJ L
      let qPart (i : Fin 2) (b : ℝ≥0) (x : Fin 6 → ℤ) :=
        let cut := {θ : UnitAddTorus (Fin 6) | torusFreqNorm θ * corrLength L b ≤
          d ^ (-(1/8) : ℝ)}
        let low := min (markedKernel L b x) ‖∫ θ in cut, markedKernelHat L b θ * conj (mFourier x θ)‖
        if i = 0 then low else markedKernel L b x - low
      let x₀ := d ^ W * χ
      ∀ atχ : ℝ → ℝ≥0, (∀ s ∈ Set.Icc x₀ χ, atχ s ≤ β ∧ chiReal L (atχ s) = s ∧ Cb * entryR L ≤ flowTime L (atχ s)) →
      let H := Real.log (1 / d)
      let τ (s : ℝ) (A : Finset (Fin 6 → ℤ)) (x y : Fin 6 → ℤ) :=
        (twoPointOff L (atχ s) A x y).toReal
      let coeff (s : ℝ) (A : Finset (Fin 6 → ℤ)) (x y : Fin 6 → ℤ) :=
        if τ s A x y = 0 then 0 else min ((H ^ 2)⁻¹)
          (s * sigmaOff L (atχ s) A x y / τ s A x y)
      let source (s : ℝ) (A : Finset (Fin 6 → ℤ)) (x y : Fin 6 → ℤ) :=
        sigmaOff L (atχ s) A x y - coeff s A x y * τ s A x y / s
      let factor (s : ℝ) (A : Finset (Fin 6 → ℤ)) (x y : Fin 6 → ℤ) :=
        Real.exp (∫ r in s..χ, coeff r A x y / r)
      (∀ s ∈ Set.Icc x₀ χ, ∀ A x y, IntervalIntegrable (fun r => coeff r A x y / r) volume s χ) ∧
      (∀ s ∈ Set.Icc x₀ χ, ∀ x : Fin 6 → ℤ,
        IntegrableOn (fun θ => markedKernelHat L (atχ s) θ * conj (mFourier x θ))
          {θ | torusFreqNorm θ * corrLength L (atχ s) ≤ d ^ (-(1/8) : ℝ)}) ∧
      let good (i : Fin 2) (s : ℝ) (x : Fin 6 → ℤ) := cSrc * H ^ 4 * qPart i (atχ s) x
      ∀ err : ℝ → Finset (Fin 6 → ℤ) → (Fin 6 → ℤ) → (Fin 6 → ℤ) → ℝ,
        (∀ A x y, AEMeasurable (fun s => err s A x y) (volume.restrict (Set.Icc x₀ χ))) →
        (∀ s ∈ Set.Icc x₀ χ, ∀ A x y, 0 ≤ err s A x y ∧ source s A x y ≤ good 0 s (y-x) + good 1 s (y-x) + err s A x y) → ∀ z ∈ Set.Icc x₀ χ,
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
          ENNReal.ofReal (C * Real.log (1/d) ^ 4 * d ^ (7/100 : ℝ) / Real.sqrt u)) ∧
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
          (∀ A, f A ≤ ENNReal.ofReal (C₀ / G)) → volumeBiased L β (fun A => f A ^ 2) ≤ ENNReal.ofReal j₀ →
          E (fun A D => Z A ^ i * Z D ^ l * f D * loss m A D) ≤
            ENNReal.ofReal (C * j₀ ^ (1 + 1 / 200 : ℝ))))
    (h_entry_history_in_choice_order : ∀ (δ Bbar : ℝ) (hδ : 0 < δ) (hδ₁ : δ ≤ 1e-8) (hBbar : 1 < Bbar),
    let M := 4 * Bbar
    let cPath : ℝ := min ((1 / (1000 * (1794 + 1))) / 32) (2e-5 / 4)
    let γstar : ℝ := min 2e-6 (min (cPath / 2) (1 / 1000))
    ∃ c₀ Ce Cb CopAbs : ℝ, 0 < c₀ ∧ c₀ ≤ 1 ∧ 0 < Ce ∧ ∃ K K' : ℕ → ℝ,
    ∃ C_M > (0 : ℝ), ∃ Cboundary > (0 : ℝ),     ∀ εloss ∈ Set.Ioo (0 : ℝ) (δ / 20), ∀ n₀ : ℕ, 1 ≤ n₀ → ∃ Nloss : ℕ, max 2701 (n₀ + 1) ≤ Nloss ∧ Odd Nloss ∧ C_M / εloss ≤ (Nloss : ℝ) ∧
    ∀ q : ℕ, IsClockCutOrder q →
    ∀ spatialRanks decoratedHalfRanks : Finset ℕ,
      (∀ k ∈ decoratedHalfRanks, 2700 ≤ 2 * k) →
    let rankFloor := max (max (Nloss + 3) (clockMaxRank q))
      (max (spatialRanks.sup id) (decoratedHalfRanks.sup fun k => 2 * k))
    ∃ rankMax : ℕ, rankFloor ≤ rankMax ∧ 2700 ≤ rankMax ∧ Even rankMax ∧ ∃ γ₀ ∈ Set.Ioc (0 : ℝ) γstar, ∀ γ ∈ Set.Ioc (0 : ℝ) γ₀,
    ∀ (ε ς τ W P wide : ℝ),
      0 < ε → 0 < ς → 0 < τ → 0 < W → 0 < P → 0 < wide → ∃ ce > (0 : ℝ), ∃ Cfixed > (0 : ℝ),
    ∀ (h r N profileOrder : ℕ),
    ∀ Klook : ℝ, 0 ≤ Klook →
    ∃ radius₁Min a₁Min radius₂Min a₂Min : ℝ,
      0 < radius₁Min ∧ 0 < a₁Min ∧ 0 < radius₂Min ∧ 0 < a₂Min ∧
    ∀ (radius₁ a₁ radius₂ a₂ : ℝ),
      radius₁Min ≤ radius₁ → a₁Min ≤ a₁ → radius₂Min ≤ radius₂ → a₂Min ≤ a₂ → ∃ Cσ Cop Cprofile Cmark : ℝ, ∃ Cform : ℕ → ℝ,
    ∃ CI Cweak cut Ccut Cpair Ctail Cpiv Csrc Crow Csplit Cenv Chs : ℝ,
    ∃ L₀ : ℕ, 1 ≤ L₀ ∧ ∀ L ≥ L₀,
      1 + entryS0 L ≤ (entryJ L)⁻¹ ∧
      EntryHistoryFull δ M c₀ Ce Cboundary Cb CopAbs (1 / 2) ε ς τ W P wide
        rankMax h γ ce r N 1 K K' Klook profileOrder Cσ Cop Cprofile Cmark Cform
        CI Cweak radius₁ a₁ radius₂ a₂ cut Ccut Cpair Ctail Cpiv Csrc Crow Csplit Cenv Chs Cfixed
        L (entryS0 L) ∧
      ∀ β₀ : ℝ≥0, (β₀ : ℝ≥0∞) < criticalIntensity L → flowTime L β₀ = entryS0 L → flowB L β₀ ≤ Bbar)
    (δ Bbar : ℝ) (hδ : 0 < δ) (hδ₁ : δ ≤ 1e-8) (hBbar : 1 < Bbar)
    (δe : ℝ) (hδe : 0 < δe) (hmargin : 2 * (δe / 4) < δ / 20) :
    let M := 4 * Bbar
    Tendsto (fun L : ℕ => entryS0 L / Real.log (rangeCount L : ℝ)) atTop atTop ∧
    (∀ A > (0 : ℝ), ∃ L₀ : ℕ, ∀ L ≥ L₀,
      Real.exp (-(entryS0 L) / 4) ≤ entryJ L ^ A) ∧
    (∃ c₀ Ce Cboundary Cb CopAbs : ℝ, 0 < c₀ ∧ c₀ ≤ 1 ∧ 0 < Ce ∧ 0 < Cboundary ∧ ∃ K K' : ℕ → ℝ,
    ∀ (ε ς τ W P wide : ℝ),
      0 < ε → 0 < ς → 0 < τ → 0 < W → 0 < P → 0 < wide → ∀ rankFloor : ℕ,
    ∃ rankMax : ℕ, rankFloor ≤ rankMax ∧ 2700 ≤ rankMax ∧ Even rankMax ∧ ∃ γ ce : ℝ, 0 < γ ∧ 0 < ce ∧ ∀ (momentOrder h r N profileOrder : ℕ),
    ∀ Klook : ℝ, 0 ≤ Klook →
    ∃ radius₁Min a₁Min radius₂Min a₂Min : ℝ,
      0 < radius₁Min ∧ 0 < a₁Min ∧ 0 < radius₂Min ∧ 0 < a₂Min ∧
    ∀ (radius₁ a₁ radius₂ a₂ : ℝ),
      radius₁Min ≤ radius₁ → a₁Min ≤ a₁ → radius₂Min ≤ radius₂ → a₂Min ≤ a₂ → ∃ Cσ Cop Cprofile Cmark : ℝ, ∃ Cform : ℕ → ℝ,
    ∃ CI Cweak cut Ccut Cpair Ctail Cpiv Csrc Crow Csplit Cenv Chs : ℝ,
    ∃ Cfixed > (0 : ℝ),
    ∃ Ccoarse Cmom : ℝ, 0 < Ccoarse ∧ 0 < Cmom ∧
    ∀ η > (0 : ℝ), ∃ L₀ : ℕ, 1 ≤ L₀ ∧ ∀ L ≥ L₀,
      EntryHistoryFull δ M c₀ Ce Cboundary Cb CopAbs (1 / 2) ε ς τ W P wide
        rankMax h γ ce r N 1 K K' Klook profileOrder Cσ Cop Cprofile Cmark Cform
        CI Cweak radius₁ a₁ radius₂ a₂ cut Ccut Cpair Ctail Cpiv Csrc Crow Csplit Cenv Chs Cfixed L (entryS0 L) ∧ ProvisionalBounds L δ M (entryS0 L) (entryS0 L) ∧
      (∃ β₀ : ℝ≥0, (β₀ : ℝ≥0∞) < criticalIntensity L ∧ flowTime L β₀ = entryS0 L) ∧
      (∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L → flowTime L β ∈ Set.Icc (flowTime L ((1 - entryJ L ^ (1 / 100 : ℝ)).toNNReal)) (entryS0 L) →
        1 / 2 ≤ (β : ℝ) ∧ (β : ℝ) ≤ 3 / 2) ∧
      (∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L → flowTime L β ∈ Set.Icc (Cb * entryR L) (entryS0 L) →
        let j := entryJ L
        let J := fun z => ENNReal.ofReal (interaction L z)
        let τ₂ := twoPoint L β ⋆ᵣ₊ twoPoint L β
        let Jhat := fun θ : UnitAddTorus (Fin 6) => ∑' z, (interaction L z : ℂ) * mFourier z θ
        let d := fun θ => 1 - (Jhat θ).re
        0 < entryQJ L ∧ |flowG L β - 1| + |flowV L β - 1| + |flowS L β / entryQJ L - 1| ≤ η ∧ c₀ * j ≤ flowLambda L β ∧ flowLambda L β ≤ c₀⁻¹ * j ∧
        |gRate L β| + |vRate L β| + |uRate L β| ≤ Ccoarse * j ∧ eta1 L β + (⨆ θ, markVariance L β θ) ≤ ENNReal.ofReal (Ccoarse * j ^ 2) ∧
        eta2 L β ≤ ENNReal.ofReal (Ccoarse * j ^ 2 * entryR L ^ 2) ∧
        (∀ θ, 0 < 1 + chiReal L β * d θ ∧ phi L β θ ≤ Ccoarse / (1 + chiReal L β * d θ)) ∧
        (⨆ z, (J ⋆ᵣ₊ (τ₂ ⋆ᵣ₊ τ₂)) z) ≤ ENNReal.ofReal (Ccoarse * j * chiReal L β) ∧
        (∀ z, 0 < interaction L z → ‖latticeEuclid z‖ ≤ corrLength L β) ∧
        ∀ k : ℕ, 1 ≤ k → k ≤ momentOrder → volumeMoment L β k < ⊤ ∧
          (volumeMoment L β k).toReal / (chiReal L β * zetaReal L β ^ (k - 1)) ≤ Cmom ∧ Summable (fun z => ‖latticeEuclid z‖ ^ (2 * k) * normalizedTwoPoint L β z) ∧
          twoPointMoment L β (2 * k) ≤ Cmom * corrLength L β ^ (2 * k)) ∧
      (∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L → flowTime L β ∈ Set.Icc (entryS0 L / 4) (entryS0 L) →
        let lam := flowLambda L β
        0 < lam ∧ 0 < entryQJ L ∧ |flowB L β - 1| ≤ η ∧ |lam / (continuumC4 / entryQJ L ^ 3) - 1| ≤ η ∧ DifferentiableWithinAt ℝ (flowLambda L) (Set.Ici 0) β ∧
        |gRate L β / lam + 3| + |vRate L β / lam + 6| + |uRate L β / lam + 1 / 2| +
          |timeDeriv L (flowLambda L) β / lam ^ 2 + 21 / 2| ≤ δe / 4) ∧
      ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L → flowTime L β = entryS0 L →
        let lam := flowLambda L β
        c₀ * entryJ L ≤ lam ∧ lam ≤ c₀⁻¹ * entryJ L ∧ 0 < lam ∧ |gRate L β / lam + 3| < δ ∧ |vRate L β / lam + 6| < δ ∧
        |timeDeriv L (flowLambda L) β / lam ^ 2 + 21 / 2| < δ ∧ |vRate L β + 6 * lam| + |uRate L β + lam / 2| ≤ (δe / 4) * lam ∧
        eta1 L β + eta2 L β + (⨆ θ, markVariance L β θ) < ENNReal.ofReal lam ∧ flowB L β ≤ Bbar) := by
  intro M
  refine ⟨tendsto_entryS0_div_log, fun A _ => entry_decay A, ?_⟩
  have hCoarse := h_entry_coarse_early_regime
  obtain ⟨Bc, C, c, _, hC, hc, Lc, _, hcoarse, hnear, hvol, hspatial⟩ := hCoarse
  obtain ⟨Bx, _, Lx, _, hxi⟩ := h_entry_correlation_length_dominates_interaction_range
  obtain ⟨_, _, _, _, _, _, hA⟩ := h_entry_coarse_inputs_for_early_analytic_estimates
  obtain ⟨Cm, _, _, _, _, La, _, hA⟩ := hA 0 1 3 le_rfl one_pos
  let D := 1 + |Cm 3|
  have hD : 0 < D := by dsimp [D]; positivity
  have hForcing := calibrated_forcings_on_window hC hc hD (by
    obtain ⟨Ln, hLn, hn⟩ := hnear (1 / 4) (by norm_num)
    filter_upwards [eventually_ge_atTop Ln, early_window (B := Bc) (K := 0) le_rfl] with L hL hw β hb ht hs
    have hS : 0 ≤ entryS0 L := sq_nonneg _
    have ht' := (show Bc * entryR L ≤ entryS0 L / 32 by simpa only [zero_mul, add_zero] using hw).trans
      ((div_le_div_of_nonneg_left hS (by norm_num : (0 : ℝ) < 8) (by norm_num : (8 : ℝ) ≤ 32)).trans ht)
    have h := hn L hL β hb ht' hs
    obtain ⟨_, _, _, _, _, _, _, hlo, _, _, hv, hv₂, _⟩ := (hcoarse L (hLn.trans hL)).2.2.2 β hb ht' hs
    exact ⟨by linarith [neg_le_abs (flowG L β - 1), abs_nonneg (flowV L β - 1), abs_nonneg (flowS L β / entryQJ L - 1)],
      by linarith [neg_le_abs (flowV L β - 1), abs_nonneg (flowG L β - 1), abs_nonneg (flowS L β / entryQJ L - 1)], hlo, hv, hv₂⟩)
    (by
      filter_upwards [eventually_ge_atTop La] with L hL β hb ht hs
      have ht' := (div_le_div_of_nonneg_left (show 0 ≤ entryS0 L from sq_nonneg _)
        (by norm_num : (0 : ℝ) < 8) (by norm_num : (8 : ℝ) ≤ 32)).trans ht
      obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hm, _⟩ := (hA L hL).2.2.2.2.2 β hb ht' hs
      obtain ⟨_, _, _, _, hsum, _⟩ := hm 3 (by decide) le_rfl
      exact hsum.trans (mul_le_mul_of_nonneg_right (by dsimp [D]; linarith [le_abs_self (Cm 3)]) (by positivity)))
    (by
      intro t ht
      obtain ⟨Cbd, _, hcal⟩ := h_entry_apply_coarse_history_calibration
      obtain ⟨_, _, _, _, γ₀, hγ₀, hcal⟩ := hcal 1 2 t 1 le_rfl ht one_pos
      obtain ⟨_, _, hcal⟩ := hcal γ₀ hγ₀ le_rfl
      obtain ⟨_, _, _, _, _, _, _, _, Lcal, _, hcal⟩ := hcal 1 le_rfl
      filter_upwards [eventually_ge_atTop Lcal] with L hL β hb hs hT
      obtain ⟨_, _, _, hstart, _, _, hcal⟩ := hcal L hL
      exact (hcal β hb (hstart.trans hs) hT).2.2)
  obtain ⟨_, _, hslopes⟩ := entry_calibrated_scalar_slopes_of_inputs hForcing
    (fun _ hL _ hb => v_flow hL hb) (fun _ hL _ hb₀ hb => u_flow hL hb₀ hb)
    (fun _ hL _ hb₀ hb => lambda_flow hL hb₀ hb) h_entry_coarse_early_regime
  obtain ⟨Ls, _, hslopes⟩ := hslopes δe hδe
  obtain ⟨c₀, Ce, B₀, CopAbs, hc₀, hc₀₁, hCe, K, K', CM, _, Cboundary, hboundary, hentry⟩ :=
    h_entry_history_in_choice_order δ Bbar hδ hδ₁ hBbar
  let k := min c₀ (min c C⁻¹)
  let B := max B₀ (max Bc Bx)
  have hBcB : Bc ≤ B := (le_max_left _ _).trans (le_max_right _ _)
  have hBxB : Bx ≤ B := (le_max_right _ _).trans (le_max_right _ _)
  obtain ⟨hk, hkc₀, hkc, hCk⟩ := lower_coupling hc₀ hc hC
  refine ⟨k, Ce, Cboundary, B, CopAbs, hk, hkc₀.trans hc₀₁, hCe, hboundary, K, K', ?_⟩
  intro ε ς τ W P wide hε hς hτ hW hP hwide rankFloor
  obtain ⟨_, _, _, _, hcat⟩ := hentry (δ / 40) ⟨by positivity, by linarith⟩ 1 le_rfl
  obtain ⟨rankMax, hrank, hr2700, hre, γ, hγ, hcat⟩ :=
    hcat 2702 ⟨⟨1351, by decide⟩, by decide, by decide⟩ {rankFloor} ∅ (by simp)
  have hfloor : rankFloor ≤ rankMax := (le_max_of_le_right (le_max_of_le_left (by simp : rankFloor ≤ ({rankFloor} : Finset ℕ).sup id))).trans hrank
  obtain ⟨ce, hce, Cfixed, hfixed, hcat⟩ := hcat γ ⟨hγ.1, le_rfl⟩ ε ς τ W P wide hε hς hτ hW hP hwide
  refine ⟨rankMax, hfloor, hr2700, hre, γ, ce, hγ.1, hce, ?_⟩
  intro momentOrder h r N profileOrder Klook hKlook
  obtain ⟨R₁, A₁, R₂, A₂, hR₁, hA₁, hR₂, hA₂, hcat⟩ := hcat h r N profileOrder Klook hKlook
  refine ⟨R₁, A₁, R₂, A₂, hR₁, hA₁, hR₂, hA₂, ?_⟩
  intro radius₁ a₁ radius₂ a₂ h₁ h₂ h₃ h₄
  obtain ⟨Cσ, Cop, Cp, Cmark, Cform, CI, Cweak, cut, Ccut, Cpair, Ctail, Cpiv, Csrc, Crow, Csplit, Cenv, Chs, Le, _, hentryL⟩ :=
    hcat radius₁ a₁ radius₂ a₂ h₁ h₂ h₃ h₄
  obtain ⟨CMom, hCMom, hmom⟩ := finite_constants (n := momentOrder)
    (P := fun i C' L => ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L → Bc * entryR L ≤ flowTime L β →
      flowTime L β ≤ entryS0 L → volumeMoment L β i < ⊤ ∧
      (volumeMoment L β i).toReal / (chiReal L β * zetaReal L β ^ (i - 1)) ≤ C' ∧
      Summable (fun z => ‖latticeEuclid z‖ ^ (2 * i) * normalizedTwoPoint L β z) ∧
      twoPointMoment L β (2 * i) ≤ C' * corrLength L β ^ (2 * i))
    (fun i L a b hab hp β hb ht hs => by
      obtain ⟨hf, hv, hsum, hx⟩ := hp β hb ht hs
      exact ⟨hf, hv.trans hab, hsum, hx.trans (mul_le_mul_of_nonneg_right hab (pow_nonneg (corrLength_nonneg L β) _))⟩)
    (fun i hi => by
      obtain ⟨CV, hCV, LV, _, hv⟩ := hvol i hi
      obtain ⟨CS, _, LS, _, hx⟩ := hspatial i
      refine ⟨max CV CS, hCV.trans_le (le_max_left _ _), ?_⟩
      filter_upwards [eventually_ge_atTop LV, eventually_ge_atTop LS] with L hlv hls β hb ht hs
      obtain ⟨hf, hv⟩ := hv L hlv β hb ht hs
      obtain ⟨hsum, hx⟩ := hx L hls β hb ht hs
      exact ⟨hf, hv.trans (le_max_left _ _), hsum, hx.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (pow_nonneg (corrLength_nonneg L β) _))⟩)
  refine ⟨Cσ, Cop, Cp, Cmark, Cform, CI, Cweak, cut, Ccut, Cpair, Ctail, Cpiv, Csrc, Crow, Csplit, Cenv, Chs,
    Cfixed, hfixed, C, CMom, hC, hCMom, ?_⟩
  intro η hη
  obtain ⟨ρ, hρ, hscale⟩ := scale_errors (lt_min hη (by norm_num : (0 : ℝ) < 1 / 2))
  obtain ⟨Ln, hLn, hnearL⟩ := hnear (min η ρ) (lt_min hη hρ)
  let Lmin := max Le (max Lx (max Ls Ln))
  have hE := (eventually_ge_atTop Lmin).and ((early_window (B := B) hKlook).and
    (walk_end_lower_bound.and (hmom.and (strict_variance hC hc))))
  obtain ⟨L₀, hL₀⟩ := eventually_atTop.mp hE
  refine ⟨max 1 L₀, le_max_left _ _, fun L hL => ?_⟩
  obtain ⟨hmin, hwindow, ⟨he, hehalf⟩, hmoment, hsmall⟩ := hL₀ L ((le_max_right _ _).trans hL)
  have hL₁ : 1 ≤ L := (le_max_left _ _).trans hL
  have hS : 0 ≤ entryS0 L := sq_nonneg _
  have hR := zero_le_one.trans (one_le_entryR hL₁)
  have hq := Auxiliary521.entryQJ_pos hL₁; have hj := entryJ_pos hL₁
  have hB32 : B * entryR L ≤ entryS0 L / 32 :=
    le_trans (le_add_of_nonneg_right (mul_nonneg hKlook (Real.log_nonneg
      (by rw [one_div]; exact (one_le_inv₀ hj).mpr (Auxiliary521.entryJ_lt_one hL₁).le)))) hwindow
  have hcB := mul_le_mul_of_nonneg_right hBcB hR
  have hxB := mul_le_mul_of_nonneg_right hBxB hR
  have hLnL : Ln ≤ L := by dsimp [Lmin] at hmin; omega
  have hnearB β hb ht hs := hnearL L hLnL β hb (hcB.trans ht) hs
  have hdata β hb ht hs := (hcoarse L (hLn.trans hLnL)).2.2.2 β hb (hcB.trans ht) hs
  obtain ⟨_, hist, hBat⟩ := hentryL L (by dsimp [Lmin] at hmin; omega)
  obtain ⟨β₀, hβ₀, ht₀⟩ := entry_realized hL₁
  have hb32 : B * entryR L ≤ entryS0 L := hB32.trans (by linarith)
  refine ⟨?_, ?_, ⟨β₀, hβ₀, ht₀⟩, ?_, ?_, ?_, ?_⟩
  · obtain ⟨⟨hPB, hhist⟩, hG, hI, hW, hσ, hOp, hTh, hRows, hHS, hVar, hLoss, hProf, hRank⟩ := hist
    refine ⟨⟨hPB, ?_⟩, fun b hb ht hs => hG b hb ((mul_le_mul_of_nonneg_right (le_max_left _ _) hR).trans ht) hs,
      fun b hb ht hs => hI b hb ((mul_le_mul_of_nonneg_right (le_max_left _ _) hR).trans ht) hs,
      fun b hb ht hs => hW b hb ((mul_le_mul_of_nonneg_right (le_max_left _ _) hR).trans ht) hs,
      hσ, ?_, hTh, hRows, hHS, hVar, hLoss, hProf, hRank⟩
    · intro b hb ht hs
      obtain ⟨hG, hlo, hhi, hrest⟩ := hhist b hb ht hs
      exact ⟨hG, (mul_le_mul_of_nonneg_right hkc₀ hj.le).trans hlo,
        hhi.trans (mul_le_mul_of_nonneg_right (inv_anti₀ hk hkc₀) hj.le), hrest⟩
    · intro b hb ht hs
      exact ⟨(le_sub_iff_add_le.mpr (hwindow.trans ht)), (hOp b hb ht hs).2⟩
  · obtain ⟨hδ', hδmax, hM, hPB⟩ := hist.1.1
    exact ⟨hδ', hδmax, hM, fun b hb hbc ht hs => hPB b hb hbc ((by linarith : entryS0 L / 2 ≤ entryS0 L).trans ht) hs⟩
  · intro β hb ht
    have hstart := time_order hL₁ he hb ht.1
    have hstop := time_order hL₁ hb hβ₀ (by rw [ht₀]; exact ht.2)
    exact ⟨hehalf.trans (NNReal.coe_le_coe.mpr hstart), (NNReal.coe_le_coe.mpr hstop).trans ((beta_le_flowB hL₁ hβ₀).trans (by
      have h := (hscale L β₀ hq ((hnearB β₀ hβ₀ (by rwa [ht₀]) ht₀.le).trans (min_le_right _ _))).1
      linarith only [(abs_le.mp h).2, min_le_right η (1 / 2)]) )⟩
  · intro β hb ht
    obtain ⟨_, _, _, _, _, _, _, hlo, hhi, hrates, hv, hv₂, hphi, hconv⟩ := hdata β hb ht.1 ht.2
    exact ⟨hq, (hnearB β hb ht.1 ht.2).trans (min_le_left _ _), (mul_le_mul_of_nonneg_right hkc hj.le).trans hlo,
      hhi.trans (mul_le_mul_of_nonneg_right hCk hj.le), hrates, hv, hv₂, fun θ => ⟨fourier_denominator_pos hL₁ hb θ, hphi θ⟩,
      hconv, hxi L (by dsimp [Lmin] at hmin; omega) β hb (hxB.trans ht.1) ht.2, fun i hi hn => hmoment i hi hn β hb (hcB.trans ht.1) ht.2⟩
  · intro β hb ht
    obtain ⟨hpos, _, _, _, hdiff, _, _, _, _, _, hs⟩ := hslopes L (by dsimp [Lmin] at hmin; omega) β hb ht.1 ht.2
    have h := hnearB β hb ((hB32.trans (by linarith only [hS] : entryS0 L / 32 ≤ entryS0 L / 4)).trans ht.1) ht.2
    obtain ⟨hB, hlam⟩ := hscale L β hq (h.trans (min_le_right _ _))
    exact ⟨hpos, hq, hB.trans (min_le_left _ _), hlam.trans (min_le_left _ _), hdiff, hs⟩
  · intro β hb ht
    obtain ⟨_, _, _, _, _, _, _, hlo, hhi, _, hv, hv₂, _⟩ := hdata β hb (by rwa [ht]) ht.le
    obtain ⟨hlam, _, _, _, _, _, _, _, _, _, hs⟩ := hslopes L (by dsimp [Lmin] at hmin; omega) β hb (by rw [ht]; linarith only [hS]) ht.le
    obtain ⟨hg, hvr, hd, hm⟩ := slope_margin hlam hδ hmargin hs
    exact ⟨(mul_le_mul_of_nonneg_right hkc hj.le).trans hlo, hhi.trans (mul_le_mul_of_nonneg_right hCk hj.le), hlam,
      hg, hvr, hd, hm, hsmall β hv hv₂ hlo, hBat β hb ht⟩
end Z6
end
