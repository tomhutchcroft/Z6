module

public import Mathlib
public import Z6.Combinatorics.PivotalMonotone
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.Defs.Frontier
public import Z6.Defs.Sec3
public import Z6.Defs.Sec5
public import Z6.Defs.Sec6
public import Z6.Defs.Sec7
public import Z6.Defs.Sec8
public import Z6.External.Russo
public import Z6.Foundations.EntryParameters
import Z6.Model.CriticalFinite
import Z6.Proofs.CriticalDistanceIntegralInLogTime
import Z6.Proofs.DyadicAttachmentRowMassOfInputsAux
import Z6.Proofs.DyadicTwoSourceMajorantsAux
import Z6.Proofs.DyadicTwoSourceMajorantsAux3
import Z6.Proofs.EntryCalibratedScalarSlopesAux2
import Z6.Proofs.EntryEarlyWindowRowsAndHeightOfInputsV2Aux
import Z6.Proofs.EntryEarlyWindowRowsAndHeightOfInputsV2Aux2
import Z6.Proofs.EntryEarlyWindowRowsAndHeightOfInputsV2Aux3

/-!
# Early-window rows and height

* The split with the cut `j^(-1/8)`: the early q-envelope with `ς' = min(ς/2, 1/10)` on the ball,
  and the tail beyond the cut on its complement.
-/

public section

open Classical
open Filter MeasureTheory UnitAddTorus
open MeasureTheory Filter Set UnitAddTorus
open scoped DiscreteConvolution NNReal ENNReal Topology ComplexConjugate

namespace Z6

set_option linter.unusedVariables false in
/-- The split is `min(q, |b|)` with the cut `j^(-1/8)`.
entry:analytic#early-high-frequency-energy and entry:analytic#early-late-fourier -/
theorem entry_early_window_rows_and_height_of_inputs
    (h_entry_early_window_q_envelope : ∀ (ς Klook : ℝ) (hς : 0 < ς) (hKlook : 0 ≤ Klook),
    ∃ C : ℝ, 0 < C ∧
    ∃ L₀ : ℕ, 1 ≤ L₀ ∧ ∀ L : ℕ, L₀ ≤ L →
      ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
      entryS0 L / 32 - Klook * Real.log (1 / entryJ L) ≤ flowTime L β → flowTime L β ≤ entryS0 L →
      let j := entryJ L
      let w (θ : UnitAddTorus (Fin 6)) := torusFreqNorm θ * corrLength L β
      ∀ θ : UnitAddTorus (Fin 6),
        (markedKernelHat L β θ).re ≤ C * ((1 + w θ) ^ (-4 + ς) + j ^ (1 - ς)))
    (h_entry_coarse_inputs_for_early_analytic_estimates :
    ∃ Cb c Cabs : ℝ, 0 < Cb ∧ 0 < c ∧ 0 < Cabs ∧
    ∀ (Klook A : ℝ) (order : ℕ), 0 ≤ Klook → 0 < A →
    ∃ Cmom : ℕ → ℝ, ∃ C Cσ : ℝ, 0 < C ∧ 0 < Cσ ∧
    ∃ L₀ : ℕ, 1 ≤ L₀ ∧ ∀ L : ℕ, L₀ ≤ L →
      EntryEarlyG Cb L ∧ EntryBoundedEnergy Cb Cabs L ∧ EntryWeakThreeHalves Cb Cabs L ∧
      EntrySigmaFourthMoment Cσ L ∧
      (∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
        Cb * entryR L ≤ flowTime L β → flowTime L β ≤ entryS0 L →
        let H := Real.log (1 / entryJ L)
        ∀ γ : ℝ≥0, (γ : ℝ≥0∞) < criticalIntensity L →
          Cb * entryR L ≤ flowTime L γ → flowTime L γ ≤ entryS0 L →
          |flowTime L β - flowTime L γ| ≤ Klook * H →
          let r := chiReal L γ / chiReal L β
          0 < flowG L β ∧ 0 < chiReal L β ∧ 0 < chiReal L γ ∧ 0 < xiSqReal L β ∧
          c * entryJ L ≤ flowLambda L γ ∧ flowLambda L γ ≤ C * entryJ L ∧
          |(xiSqReal L γ / xiSqReal L β) / r - 1| ≤ C * entryJ L * H ∧
          |flowG L γ / flowG L β - 1| ≤ C * entryJ L * H) ∧
      ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
      entryS0 L / 32 ≤ flowTime L β → flowTime L β ≤ entryS0 L →
      let j := entryJ L
      let H := Real.log (1 / j)
      let G := flowG L β
      let χ := chiReal L β
      let ξ := corrLength L β
      let ζ := zetaReal L β
      let lam := flowLambda L β
      Cb * entryR L ≤ flowTime L β - Klook * H ∧
      c ≤ G ∧ c ≤ flowV L β ∧ flowB L β ≤ Cabs ∧ 0 < ξ ∧ 0 < ζ ∧ 0 < lam ∧
      1 / 2 ≤ (β : ℝ) ∧ (β : ℝ) ≤ 3 / 2 ∧
      DifferentiableWithinAt ℝ (flowTime L) (Set.Ici 0) β ∧
      DifferentiableWithinAt ℝ (fun b => Real.log (flowG L b)) (Set.Ici 0) β ∧
      DifferentiableWithinAt ℝ (fun b => Real.log (flowV L b)) (Set.Ici 0) β ∧
      DifferentiableWithinAt ℝ (fun b => Real.log (flowS L b)) (Set.Ici 0) β ∧
      DifferentiableWithinAt ℝ (flowLambda L) (Set.Ici 0) β ∧
      |gRate L β| + |vRate L β| + |uRate L β| +
        |timeDeriv L (flowLambda L) β / lam| ≤ Cabs * j ∧
      eta1 L β + eta2 L β + (⨆ θ, markVariance L β θ) ≤ ENNReal.ofReal (Cabs * j) ∧
      lossP L β < ⊤ ∧ ((lossP L β).toReal + lossQ L β) / (G ^ 2 * χ ^ 3) ≤ Cabs * j ∧
      (∀ k : ℕ, 1 ≤ k → k ≤ order →
        volumeMoment L β k < ⊤ ∧ (volumeMoment L β k).toReal / (χ * ζ ^ (k - 1)) ≤ Cmom k ∧
        Summable (fun z => ‖latticeEuclid z‖ ^ (2 * k) * normalizedTwoPoint L β z) ∧
        Summable (fun z => ‖latticeEuclid z‖ ^ (2 * k) * sigmaLaw L β z) ∧
        twoPointMoment L β (2 * k) + sigmaMoment L β (2 * k) ≤ Cmom k * ξ ^ (2 * k) ∧
        volumeBiased L β (finLift fun A => ENNReal.ofReal (shapeSpread L β A ^ k)) ≤
          ENNReal.ofReal (Cmom k)) ∧
      j ^ (-A) ≤ χ ∧ 0 < clockScale L β ∧
      (clockScale L β)⁻¹ + ((entryJ L)⁻¹ * G * χ)⁻¹ ≤ min (j ^ A) (j ^ (20 : ℕ)) ∧
      ∀ γ : ℝ≥0, γ ≤ β → flowTime L β - Klook * H ≤ flowTime L γ →
        let r := chiReal L γ / χ
        let scale := (1 - r) / (G * r * χ)
        0 < r ∧ scale / 2 ≤ (β : ℝ) - γ ∧ (β : ℝ) - γ ≤ 2 * scale ∧
        |((β : ℝ) - γ) - scale| ≤ C * j * H * scale)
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
    (h_entry_early_window_source_block_bounds : ∀ (W P Klook : ℝ) (hW : 0 < W) (hP : 0 < P)
    (hKlook : 0 ≤ Klook),
    ∃ Csrc : ℝ, 0 < Csrc ∧
    ∃ L₀ : ℕ, 1 ≤ L₀ ∧ ∀ L : ℕ, L₀ ≤ L →
      ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
      entryS0 L / 32 - Klook * Real.log (1 / entryJ L) ≤ flowTime L β → flowTime L β ≤ entryS0 L →
      let x := chiReal L β
      let v₀ := entryJ L ^ W
      let x₀ := v₀ * x
      ∃ B : ℝ → ℝ≥0, B x = β ∧ ContinuousOn B (Set.Icc x₀ x) ∧
        (∀ y ∈ Set.Icc x₀ x, B y ≤ β ∧ chiReal L (B y) = y) ∧
        let τ := fun (U : Finset (Fin 6 → ℤ)) (u v : (Fin 6 → ℤ)) y =>
          (twoPointOff L (B y) U u v).toReal
        let σ := fun (U : Finset (Fin 6 → ℤ)) (u v : (Fin 6 → ℤ)) y => sigmaOff L (B y) U u v
        let H := Real.log (1 / entryJ L)
        let a := fun U u v y => if τ U u v y = 0 then 0
          else min ((H ^ 2)⁻¹) (y * σ U u v y / τ U u v y)
        let b := fun U u v y => σ U u v y - a U u v y * τ U u v y / y
        let E := fun U u v y => Real.exp (∫ z in y..x, a U u v z / z)
        ∃ err : Finset (Fin 6 → ℤ) → (Fin 6 → ℤ) → ℝ → (Fin 6 → ℤ) → ℝ,
        let major := fun u v y => Csrc * H ^ 4 * markedKernel L (B y) (v - u)
        (∀ (U : Finset (Fin 6 → ℤ)) u y, y ∈ Set.Icc x₀ x →
          (∀ v, 0 ≤ err U u y v) ∧ scaledNorm L (B y) 2 (err U u y) ≤
            ENNReal.ofReal (Csrc * entryJ L ^ P)) ∧
        (∀ (U : Finset (Fin 6 → ℤ)) u v,
          AEMeasurable (fun y => err U u y v) (volume.restrict (Icc x₀ x))) ∧
        (∀ (U : Finset (Fin 6 → ℤ)) u v y, y ∈ Set.Icc x₀ x →
          0 ≤ b U u v y ∧ b U u v y ≤ σ U u v y ∧
          b U u v y ≤ major u v y + err U u y v ∧
          σ U u v y ≤ τ U u v y / (y * H ^ 2) + major u v y + err U u y v) ∧
        (∀ z ∈ Set.Icc x₀ x,
          ∃ k : (Fin 6 → ℤ) → ℝ, (∀ v, 0 ≤ k v) ∧
            eLpNorm k 1 Measure.count + scaledNorm L (B z) 2 k ≤
              ENNReal.ofReal (Csrc * H ^ 4 * z) ∧
            ∀ l ∈ Set.Icc (max x₀ (z / 2)) z, ∀ (U : Finset (Fin 6 → ℤ)) u v,
            let good := fun y => b U u v y * (major u v y / (major u v y + err U u y v))
            let block := ∫ y in l..z, E U u v y * b U u v y
            IntervalIntegrable (fun y => E U u v y * b U u v y) volume l z ∧
            IntervalIntegrable (fun y => E U u v y * good y) volume l z ∧
            0 ≤ block ∧ block ≤ 2 * (τ U u v z - τ U u v l) ∧
            2 * (τ U u v z - τ U u v l) ≤ 2 * τ U u v z ∧
            (∫ y in l..z, E U u v y * good y) ≤ k (v - u)))
    (h_entry_early_window_marked_energy_high_frequency_tail : ∀ (Klook : ℝ) (hKlook : 0 ≤ Klook),
    ∃ C : ℝ, 0 < C ∧
    ∃ L₀ : ℕ, 1 ≤ L₀ ∧ ∀ L : ℕ, L₀ ≤ L →
      ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
      entryS0 L / 32 - Klook * Real.log (1 / entryJ L) ≤ flowTime L β → flowTime L β ≤ entryS0 L →
      let j := entryJ L
      let w (θ : UnitAddTorus (Fin 6)) := torusFreqNorm θ * corrLength L β
      let tail (cut : ℝ) := ∫⁻ θ in {θ | cut < w θ},
        ENNReal.ofReal ((markedKernelHat L β θ).re ^ 2) ∂nuMeasure L β
      tail (2 * j ^ (-(3 / 20) : ℝ)) ≤ ENNReal.ofReal (C * j ^ (14 / 100 : ℝ)) ∧
      tail (j ^ (-(1 / 8) : ℝ)) ≤ ENNReal.ofReal (C * j ^ (14 / 100 : ℝ)))
    (h_entry_early_window_late_fourier_bounds : ∀ (Klook : ℝ) (hKlook : 0 ≤ Klook),
    ∃ C > (0 : ℝ), ∀ p > (3 : ℝ), ∃ Cₚ > (0 : ℝ), ∃ L₀ : ℕ, 1 ≤ L₀ ∧ ∀ L : ℕ, L₀ ≤ L →
    ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
      entryS0 L / 32 - Klook * Real.log (1 / entryJ L) ≤ flowTime L β → flowTime L β ≤ entryS0 L →
      (latticeWeakNorm L β (3 / 2)
          (fun x => ∑' y, interaction L y * normalizedTwoPoint L β (x - y))) ^ 3 ≤ ENNReal.ofReal (C * (1 + (Real.log (1 / entryJ L)) ^ 4)) ∧
      Integrable (fun θ => phi L β θ ^ p) (nuMeasure L β) ∧
      (∫ θ, phi L β θ ^ p ∂nuMeasure L β) ≤ Cₚ * (1 + (Real.log (1 / entryJ L)) ^ 4))
    (W cSrc ς Klook : ℝ)
    (hW : 0 < W) (hcSrc : 0 < cSrc) (hς : 0 < ς) (hKlook : 0 ≤ Klook) :
    ∃ Cb C : ℝ, 0 < Cb ∧ 0 < C ∧
    ∃ L₀ : ℕ, 1 ≤ L₀ ∧ ∀ L : ℕ, L₀ ≤ L →
      ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
      entryS0 L / 32 - Klook * Real.log (1 / entryJ L) ≤ flowTime L β → flowTime L β ≤ entryS0 L →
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
        flowG L β ^ (-(3 / 2) : ℝ)) ∧
      tail (2 * j ^ (-(3 / 20) : ℝ)) ≤ ENNReal.ofReal (C * j ^ (14 / 100 : ℝ)) ∧
      tail (j ^ (-(1 / 8) : ℝ)) ≤ ENNReal.ofReal (C * j ^ (14 / 100 : ℝ)) ∧
      (∀ z, IntegrableOn (fun θ => markedKernelHat L β θ * star (mFourier z θ)) ball ∧
        0 ≤ low z ∧ low z ≤ markedKernel L β z) ∧
      scaledNorm L β 3 low ≤ ENNReal.ofReal (C * j ^ (-ς / 8)) ∧
      scaledNorm L β 2 (fun z => markedKernel L β z - low z) ≤
        ENNReal.ofReal (C * j ^ (7 / 100 : ℝ)) ∧
      (
      let χ := chiReal L β
      let d := entryJ L
      let qPart (i : Fin 2) (b : ℝ≥0) (x : Fin 6 → ℤ) :=
        let cut := {θ : UnitAddTorus (Fin 6) | torusFreqNorm θ * corrLength L b ≤
          d ^ (-(1/8) : ℝ)}
        let low := min (markedKernel L b x) ‖∫ θ in cut, markedKernelHat L b θ * conj (mFourier x θ)‖
        if i = 0 then low else markedKernel L b x - low
      let x₀ := d ^ W * χ
      ∀ atχ : ℝ → ℝ≥0, (∀ s ∈ Set.Icc x₀ χ, atχ s ≤ β ∧ chiReal L (atχ s) = s ∧
        Cb * entryR L ≤ flowTime L (atχ s)) →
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
          ENNReal.ofReal (C * Real.log (1/d) ^ 4 * d ^ (7/100 : ℝ) / Real.sqrt u)) := by
  -- Constants, all fixed before `L`.
  set K' : ℝ := Klook + W with hK'
  have hK'0 : 0 ≤ K' := by rw [hK']; linarith
  set dd : ℝ := min (ς / 2) (1 / 10) with hdd
  have hdd0 : 0 < dd := lt_min (by positivity) (by norm_num)
  have hdd1 : dd ≤ 1 / 10 := min_le_right _ _
  have hdde : 2 * dd ≤ ς := by linarith [min_le_left (ς / 2) (1 / 10)]
  obtain ⟨Cenv, hCenv, L1, -, h1L⟩ := h_entry_early_window_q_envelope dd K' hdd0 hK'0
  obtain ⟨Crow, hCrow, L5, -, h5L⟩ :=
    h_entry_early_window_marked_energy_high_frequency_tail K' hK'0
  obtain ⟨C6, -, h6⟩ := h_entry_early_window_late_fourier_bounds Klook hKlook
  obtain ⟨Cp, hCp, L6, -, h6L⟩ := h6 4 (by norm_num)
  obtain ⟨Cb, c2, Cabs, hCb, -, hCabs, h2⟩ := h_entry_coarse_inputs_for_early_analytic_estimates
  obtain ⟨Cmom, C2, Cσ, hC2, -, L2, -, h2L⟩ := h2 K' 1 1 hK'0 one_pos
  obtain ⟨Csrc, -, L4, -, h4L⟩ :=
    h_entry_early_window_source_block_bounds W 1 Klook hW one_pos hKlook
  obtain ⟨D₁, hD₁, hprof1⟩ := Auxiliary2527.profile_bound (e := -2 - dd) (q := 3 / 2)
    (by norm_num) (by nlinarith)
  obtain ⟨Lw, -, hwin⟩ := Auxiliary2619.window (Cb := Cb) hKlook
  -- Smallness of `j` and of `j log(1/j)`.
  obtain ⟨Lj, hLj⟩ := eventually_atTop.mp (Auxiliary603.tendsto_entryJ.eventually
    (gt_mem_nhds (show (0 : ℝ) < min (1 / 4) (Real.exp (-(6 * W))) from
      lt_min (by norm_num) (Real.exp_pos _))))
  have hjlog : Tendsto (fun L => -(entryJ L * Real.log (entryJ L))) atTop (𝓝 0) := by
    have h := ((Real.continuous_mul_log.tendsto 0).comp Auxiliary603.tendsto_entryJ).neg
    simpa using h
  obtain ⟨Lh, hLh⟩ := eventually_atTop.mp (hjlog.eventually
    (gt_mem_nhds (show (0 : ℝ) < 1 / (2 * C2) by positivity)))
  -- The constant of the conclusion.
  set A0 : ℝ := Cenv * (17 * 2 ^ (2 * dd)) * D₁ with hA0def
  set A1 : ℝ := Real.sqrt Crow with hA1def
  have hA0 : 0 ≤ A0 := by positivity
  have hA1 : 0 ≤ A1 := Real.sqrt_nonneg _
  set Ctr : ℝ := 2 * Real.sqrt (Cabs * Cp) * (2 * 2000 ^ 2) with hCtr
  set Ccore : ℝ := 256 * cSrc * (1 + A0 * (1 : ℝ) ^ (-ς / 4) + A1) with hCcore
  set C : ℝ := max (max Ctr Crow) (max (max A0 A1) Ccore) with hCdef
  have hCtrC : Ctr ≤ C := (le_max_left _ _).trans (le_max_left _ _)
  have hCrowC : Crow ≤ C := (le_max_right _ _).trans (le_max_left _ _)
  have hA0C : A0 ≤ C := ((le_max_left _ _).trans (le_max_left _ _)).trans (le_max_right _ _)
  have hA1C : A1 ≤ C := ((le_max_right _ _).trans (le_max_left _ _)).trans (le_max_right _ _)
  have hCcoreC : Ccore ≤ C := (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨Cb, C, hCb, hCrow.trans_le hCrowC,
    max (max (max L1 L5) (max L6 L2)) (max (max L4 Lw) (max (max Lj Lh) 1)),
    (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)), ?_⟩
  intro L hL β hβ hlo hhi
  simp only [max_le_iff] at hL
  obtain ⟨⟨⟨hL1', hL5⟩, hL6, hL2⟩, ⟨hL4, hLw⟩, ⟨hLj', hLh'⟩, hL1⟩ := hL
  have hj : 0 < entryJ L := entryJ_pos hL1
  have hjs := hLj L hLj'
  have hj4 : entryJ L ≤ 1 / 4 := hjs.le.trans (min_le_left _ _)
  have hjW6 : entryJ L ≤ Real.exp (-(6 * W)) := hjs.le.trans (min_le_right _ _)
  have hj1 : entryJ L ≤ 1 := by linarith
  have hHeq : Real.log (1 / entryJ L) = -Real.log (entryJ L) := by
    rw [one_div, Real.log_inv]
  have hH0 : 0 ≤ Real.log (1 / entryJ L) :=
    Real.log_nonneg (by rw [le_div_iff₀ hj]; linarith)
  have hsmall : C2 * entryJ L * Real.log (1 / entryJ L) ≤ 1 / 2 := by
    have h := (hLh L hLh').le
    rw [hHeq]
    have h2 : C2 * (1 / (2 * C2)) = 1 / 2 := by field_simp
    nlinarith
  obtain ⟨hR, h1t⟩ := hwin L hLw _ hlo
  have hWH : 0 ≤ W * Real.log (1 / entryJ L) := mul_nonneg hW.le hH0
  have hloK : entryS0 L / 32 - K' * Real.log (1 / entryJ L) ≤ flowTime L β := by
    have : K' * Real.log (1 / entryJ L) =
        Klook * Real.log (1 / entryJ L) + W * Real.log (1 / entryJ L) := by rw [hK']; ring
    linarith
  have hβ0 : 0 < β := by
    rcases eq_or_ne β 0 with h | h
    · exfalso
      rw [h, NNReal.coe_zero, Auxiliary745.flowTime_zero] at h1t
      linarith
    · exact pos_iff_ne_zero.mpr h
  obtain ⟨hEG, hEB, -, -, hhist, -⟩ := h2L L hL2
  have hdiag := hhist β hβ hR hhi β hβ hR hhi (by
    rw [sub_self, abs_zero]; exact mul_nonneg hK'0 hH0)
  have hξβ : 0 < corrLength L β := Real.sqrt_pos.mpr hdiag.2.2.2.1
  have henvβ := h1L L hL1' β hβ hloK hhi
  obtain ⟨htail1, htail2⟩ := h5L L hL5 β hβ hloK hhi
  have hsplit := Auxiliary2619.split_j hL1 hβ hdd0 hdd1 hdde hCenv hCrow hj hj1 henvβ htail2
    (hprof1 L β hξβ)
  -- the scale comparison and the split at the history times (lookback `Klook + W`)
  have hkey : ∀ γ : ℝ≥0, (γ : ℝ≥0∞) < criticalIntensity L → γ ≤ β →
      Cb * entryR L ≤ flowTime L γ →
      entryJ L ^ W * chiReal L β ≤ chiReal L γ → chiReal L γ ≤ chiReal L β →
      0 < corrLength L γ ∧
      corrLength L β ^ 2 ≤ 2 * (chiReal L β / chiReal L γ) * corrLength L γ ^ 2 ∧
      scaledNorm L γ 3 (fun x => min (markedKernel L γ x) ‖∫ θ in {θ : UnitAddTorus (Fin 6) |
          torusFreqNorm θ * corrLength L γ ≤ entryJ L ^ (-(1/8) : ℝ)},
          markedKernelHat L γ θ * conj (mFourier x θ)‖) ≤
        ENNReal.ofReal (A0 * entryJ L ^ (-ς / 8)) ∧
      scaledNorm L γ 2 (fun x => markedKernel L γ x - min (markedKernel L γ x)
          ‖∫ θ in {θ : UnitAddTorus (Fin 6) |
          torusFreqNorm θ * corrLength L γ ≤ entryJ L ^ (-(1/8) : ℝ)},
          markedKernelHat L γ θ * conj (mFourier x θ)‖) ≤
        ENNReal.ofReal (A1 * entryJ L ^ (7 / 100 : ℝ)) := by
    exact Auxiliary2619.key_at hL1 hβ hW hKlook hK' hdd0 hdd1 hdde hCenv hCrow hj hj1 hsmall hR hlo hhi
      hhist (fun γ hb h1 h2 => h1L L hL1' γ hb h1 h2) (fun γ hb h1 h2 => h5L L hL5 γ hb h1 h2)
      hprof1
  intro j w row tail ball low
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- the row trace
    obtain ⟨-, hφint, hφle⟩ := h6L L hL6 β hβ hlo hhi
    have he : ∀ θ, phi L β θ ^ (4 : ℝ) = phi L β θ ^ (4 : ℕ) := fun θ => by
      rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    simp_rw [he] at hφint hφle
    have hφ : (∫⁻ θ, ENNReal.ofReal (phi L β θ ^ 4) ∂nuMeasure L β) ≤
        ENNReal.ofReal (Cp * (1 + Real.log (1 / entryJ L) ^ 4)) := by
      rw [← ofReal_integral_eq_lintegral_ofReal hφint
        (Eventually.of_forall fun θ => by positivity)]
      exact ENNReal.ofReal_le_ofReal hφle
    obtain ⟨hint, hI⟩ := hEB β hβ hR hhi
    have hrt := Auxiliary2619.row_trace_of_phi_four hL1 hβ0 hβ hCabs.le
      (by positivity : (0 : ℝ) ≤ Cp * (1 + Real.log (1 / entryJ L) ^ 4)) hint hI hφ
      (hEG β hβ hR hhi)
    refine hrt.trans (ENNReal.ofReal_le_ofReal ?_)
    have hG0 : 0 ≤ flowG L β ^ (-(3 / 2) : ℝ) := Real.rpow_nonneg hdiag.1.le _
    have hsq : Real.sqrt (Cabs * (Cp * (1 + Real.log (1 / entryJ L) ^ 4))) ≤
        Real.sqrt (Cabs * Cp) * (2 * 2000 ^ 2 * entryJ L ^ (-(1 / 1000) : ℝ)) := by
      rw [← mul_assoc, Real.sqrt_mul (by positivity)]
      exact mul_le_mul_of_nonneg_left (Auxiliary2619.sqrt_log_slack hj hj1) (Real.sqrt_nonneg _)
    have hJ0 : 0 ≤ entryJ L ^ (-(1 / 1000) : ℝ) := Real.rpow_nonneg hj.le _
    calc 2 * Real.sqrt (Cabs * (Cp * (1 + Real.log (1 / entryJ L) ^ 4))) *
          flowG L β ^ (-(3 / 2) : ℝ)
        ≤ 2 * (Real.sqrt (Cabs * Cp) * (2 * 2000 ^ 2 * entryJ L ^ (-(1 / 1000) : ℝ))) *
          flowG L β ^ (-(3 / 2) : ℝ) := by gcongr
      _ = Ctr * entryJ L ^ (-(1 / 1000) : ℝ) * flowG L β ^ (-(3 / 2) : ℝ) := by
          rw [hCtr]; ring
      _ ≤ C * entryJ L ^ (-(1 / 1000) : ℝ) * flowG L β ^ (-(3 / 2) : ℝ) := by gcongr
  · exact htail1.trans (ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_right hCrowC (Real.rpow_nonneg hj.le _)))
  · exact htail2.trans (ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_right hCrowC (Real.rpow_nonneg hj.le _)))
  · intro z
    refine ⟨?_, le_min (Auxiliary2527.kernel_nonneg L β z) (norm_nonneg _), min_le_left _ _⟩
    have hcont : Continuous (fun θ => markedKernelHat L β θ * star (mFourier z θ)) :=
      (Auxiliary2527.continuous_hat hβ).mul (continuous_star.comp (mFourier z).continuous)
    exact (hcont.integrable_of_hasCompactSupport (.of_compactSpace _)).integrableOn
  · exact hsplit.1.trans (ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_right hA0C (Real.rpow_nonneg hj.le _)))
  · exact hsplit.2.trans (ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_right hA1C (Real.rpow_nonneg hj.le _)))
  · -- the two-source majorants
    exact Auxiliary2619.two_source hL1 hβ hW hcSrc hς hA0 hA1 hCcoreC hj hj1 hj4 hjW6
      (h4L L hL4 β hβ hlo hhi) hkey

end Z6
