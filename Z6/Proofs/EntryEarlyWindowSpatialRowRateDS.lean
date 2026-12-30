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
import Z6.Foundations.RootedLaw
import Z6.Proofs.EntryEarlyWindowSpatialRowRateDSAux
import Z6.Proofs.EntryEarlyWindowSpatialRowRateDSAux2
import Z6.Proofs.DyadicSpatialRowRateOfInputsAux
import Z6.Proofs.RootedTestInterpolatedTreeNormAux
import Z6.Proofs.TwoPointFourierEnergyFeedbackAux
import Z6.Proofs.SmoothedPivotalGoodPartBoundAux2
import Z6.Proofs.MarkedRowCrudeSquareBound
import Z6.Proofs.TripleContactPairMoments
import Z6.Proofs.SpatialClockDiscrepancyImproperIntegralConvergesAux2

/-!
# Early-window spatial row rate, conditional on its inputs

Every row is dominated by its even translation majorant (from the row and height input); the row
functional is then dominated by the tested sum of the interaction convolution; the rooted tree
norm, rebuilt here without any entry history, bounds that tested sum at the two exponents `q0/2`
and `infinity`, and the height split interpolates.
-/

public section

open Classical
open MeasureTheory Filter Set UnitAddTorus
open scoped NNReal ENNReal DiscreteConvolution Topology ComplexConjugate

namespace Z6

set_option linter.unusedVariables false in
/-- Conditional on its three inputs: the row and height decomposition (early window), the coarse
inputs, and the early source blocks. The rows are dominated by their even majorants, restored to
the tested sum of the interaction convolution, and the rooted tree norm (no entry history needed:
the basic tree bound, the tree volume moments with V bounded below, and the weak 3/2 norm of the
coarse inputs for the Fourier moment) interpolates between the exponents q0 over 2 and infinity.
The reference time with s0 over 32 at most t is reached through the comparison of the coarse
inputs on a fixed logarithmic window. -/
theorem entry_early_window_spatial_row_rate_of_inputs
    (h_entry_early_window_rows_and_height : ∀ (W cSrc ς Klook : ℝ)
    (hW : 0 < W) (hcSrc : 0 < cSrc) (hς : 0 < ς) (hKlook : 0 ≤ Klook),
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
            ENNReal.ofReal (C * Real.log (1/d) ^ 4 * d ^ (7/100 : ℝ) / Real.sqrt u)))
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
    (W cSrc : ℝ) (hW : 0 < W) (hcSrc : 0 < cSrc)
    (m : ℕ) (hm : 1 ≤ m) (ε : ℝ) (hε : 0 < ε) (Klook : ℝ) (hKlook : 0 ≤ Klook) :
    ∃ Cb : ℝ, 0 < Cb ∧
    ∃ η : ℝ, 0 < η ∧ ∀ q₀ : ℝ, 3 < q₀ → q₀ < 3+η →
    ∃ C : ℝ, 0 < C ∧
    ∃ L₀ : ℕ, 1 ≤ L₀ ∧ ∀ L : ℕ, L₀ ≤ L →
      ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
      entryS0 L / 32 - Klook * Real.log (1 / entryJ L) ≤ flowTime L β → flowTime L β ≤ entryS0 L →
      let χ := chiReal L β
      let V := flowV L β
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
      let good (i : Fin 2) (s : ℝ) (x : Fin 6 → ℤ) := cSrc * H ^ 4 * qPart i (atχ s) x
      ∀ err : ℝ → Finset (Fin 6 → ℤ) → (Fin 6 → ℤ) → (Fin 6 → ℤ) → ℝ,
        (∀ A x y, AEMeasurable (fun s => err s A x y) (volume.restrict (Set.Icc x₀ χ))) →
        (∀ s ∈ Set.Icc x₀ χ, ∀ A x y, 0 ≤ err s A x y ∧
          source s A x y ≤ good 0 s (y-x) + good 1 s (y-x) + err s A x y) →
        ∀ z ∈ Set.Icc x₀ χ,
        let block := Set.Icc (max x₀ (z/2)) z
        let mass (A : Finset (Fin 6 → ℤ)) (x y : Fin 6 → ℤ) (s : ℝ) :=
          factor s A x y * source s A x y / χ
        let ρ (i : Fin 2) (A : Finset (Fin 6 → ℤ)) (x y : Fin 6 → ℤ) :=
          ∫⁻ s in block, ENNReal.ofReal (mass A x y s *
            good i s (y-x) / (good 0 s (y-x) + good 1 s (y-x) + err s A x y))
        let major (i : Fin 2) (x : Fin 6 → ℤ) :=
          ∫⁻ s in block, ENNReal.ofReal (2 * good i s x / χ)
        let normRow (i : Fin 2) (g : (Fin 6 → ℤ) → ℝ) :=
          (∫⁻ p, (sourceRowRate L β (ρ i) (fun x => ENNReal.ofReal (g x)) p.1 p.2) ^ m
            ∂rootedLaw L β) ^ (1 / (m : ℝ))
        ∀ (i : Fin 2) (g h : (Fin 6 → ℤ) → ℝ), (∀ x, 0 ≤ g x) →
          (∀ x, HasSum (fun y => (major i y).toReal * g (x-y)) (h x)) →
          ∀ p : ℝ≥0∞, ENNReal.ofReal (q₀/2) ≤ p →
            normRow i g ≤ ENNReal.ofReal (C * d ^ (-ε) * V ^ (1 - q₀/2 * p.toReal⁻¹)) *
              scaledNorm L β p h := by
  obtain ⟨Cbr, Cr, hCbr, hCr, Lr, hLr1, hrows⟩ :=
    h_entry_early_window_rows_and_height W cSrc 1 Klook hW hcSrc one_pos hKlook
  obtain ⟨Cb₁, c, Cabs, hCb₁, hc, hCabs, hcoarse⟩ :=
    h_entry_coarse_inputs_for_early_analytic_estimates
  refine ⟨max Cbr Cb₁, lt_max_of_lt_left hCbr, 1, one_pos, fun q₀ hq₀ hq₀' => ?_⟩
  have hq4 : q₀ ≤ 4 := by linarith
  have hp3 : 0 < q₀ - 3 := by linarith
  obtain ⟨C₁, hC₁, htree⟩ := Auxiliary2571.tree_basic m hm q₀ (by linarith) hq4
  obtain ⟨Cmom, Cc, Cσ, hCc, hCσ, Lc, hLc1, hco⟩ :=
    hcoarse Klook (1 / (q₀ - 3) + Klook) 1 hKlook (by positivity)
  obtain ⟨Lev, hLev1, hev⟩ := Auxiliary2571.eventually_window (max Cbr Cb₁) Klook Cc
  -- the constants
  set w : ℝ := c * c ^ 2 / (8 * Cc) with hwdef
  have hw : 0 < w := by positivity
  set v1 : ℝ := Real.sqrt w with hv1def
  have hv1 : 0 < v1 := Real.sqrt_pos.2 hw
  set D : ℝ := ((Nat.doubleFactorial (2 * (m + 1) - 3) : ℕ) : ℝ) with hDdef
  have hD0 : 0 ≤ D := by positivity
  set Cm : ℝ := D / v1 ^ m with hCmdef
  have hCm : 0 ≤ Cm := by positivity
  set Kat : ℝ := continuumC4 / c with hKatdef
  have hC4 : 0 < continuumC4 := by unfold continuumC4; positivity
  have hKat0 : 0 < Kat := by positivity
  set B : ℝ := 2 ^ q₀ * Auxiliary336.interpConst q₀ ^ (q₀ - 1) with hBdef
  have hIC := Auxiliary336.interpConst_nonneg (p := q₀) hq₀
  have hB0 : 0 ≤ B := mul_nonneg (by positivity) (Real.rpow_nonneg hIC _)
  set A' : ℝ := 2 ^ (q₀ - 1) * (Kat + B * Cabs ^ 3) with hA'def
  have hA'0 : 0 ≤ A' := by positivity
  set C₂ : ℝ := Cm ^ ((m : ℝ)⁻¹) + C₁ with hC₂def
  have hC₂ : 0 < C₂ := by
    have : 0 ≤ Cm ^ ((m : ℝ)⁻¹) := Real.rpow_nonneg hCm _
    linarith
  refine ⟨(C₂ + C₂) * (1 + A'), by positivity,
    max (max Lr Lc) Lev, le_trans hLr1 ((le_max_left _ _).trans (le_max_left _ _)), ?_⟩
  intro L hL β hβ hlo hhi χ V d qPart x₀ atχ hatχ H τ coeff source factor good err herr
    hsrc z hz block mass ρ major normRow i g h hg hh p hp
  simp only [max_le_iff] at hL
  obtain ⟨⟨hLr, hLc⟩, hLe⟩ := hL
  have hL1 : 1 ≤ L := hLr1.trans hLr
  have hβR : ENNReal.ofReal (β : ℝ) < criticalIntensity L := by simpa using hβ
  obtain ⟨hCbR, hCjH⟩ := hev L hLe
  have hR1 : 1 ≤ entryR L := one_le_entryR hL1
  have hCmaxR : max Cbr Cb₁ * entryR L ≤ flowTime L β := hCbR.trans hlo
  have hCb₁R : Cb₁ * entryR L ≤ flowTime L β :=
    (mul_le_mul_of_nonneg_right (le_max_right _ _) (by linarith)).trans hCmaxR
  have hCbrR : Cbr * entryR L ≤ flowTime L β :=
    (mul_le_mul_of_nonneg_right (le_max_left _ _) (by linarith)).trans hCmaxR
  have hftpos : 0 < flowTime L β := by
    have : 0 < max Cbr Cb₁ * entryR L := by
      have : 0 < max Cbr Cb₁ := lt_max_of_lt_left hCbr
      positivity
    linarith
  have hβ0 : 0 < (β : ℝ) := by
    by_contra hneg
    have hz0 : (β : ℝ) = 0 := le_antisymm (not_lt.1 hneg) β.coe_nonneg
    rw [hz0, Auxiliary774.flowTime_zero] at hftpos
    exact lt_irrefl _ hftpos
  have hH0 : 0 ≤ Real.log (1 / entryJ L) := by rw [Auxiliary2571.H_eq]; linarith
  -- the reference time
  obtain ⟨β', hβ', hββ', hlo', hhi', hdiff⟩ := Auxiliary2571.exists_ref hL1 hβ hKlook hlo hhi
  have hβ'R : ENNReal.ofReal (β' : ℝ) < criticalIntensity L := by simpa using hβ'
  have hβ'0 : 0 < (β' : ℝ) := lt_of_lt_of_le hβ0 (NNReal.coe_le_coe.2 hββ')
  have hmono : flowTime L β ≤ flowTime L β' :=
    Auxiliary774.flowTime_le_of_le hL1 β.coe_nonneg (NNReal.coe_le_coe.2 hββ') hβ'R
  have hCb₁R' : Cb₁ * entryR L ≤ flowTime L β' := hCb₁R.trans hmono
  obtain ⟨-, -, hweak, -, hb1, hb2⟩ := hco L hLc
  have hweakβ := hweak β hβ hCb₁R hhi
  obtain ⟨-, -, -, -, hlamlo, -, hSr, -⟩ := hb1 β' hβ' hCb₁R' hhi' β hβ hCb₁R hhi
    (by rw [abs_of_nonneg (sub_nonneg.2 hmono)]; exact hdiff)
  obtain ⟨-, -, -, -, -, hlamhi', -, -⟩ := hb1 β' hβ' hCb₁R' hhi' β' hβ' hCb₁R' hhi'
    (by rw [sub_self, abs_zero]; positivity)
  obtain ⟨-, -, hV', -, -, -, -, -, hb32, -, -, -, -, -, -, -, -, -, -, hχA, -⟩ :=
    hb2 β' hβ' hlo' hhi'
  have hSp := flowS_pos hL1 hβ0 hβR
  have hSp' := flowS_pos hL1 hβ'0 hβ'R
  have hχ := chiReal_pos hβR
  have hχ' := chiReal_pos hβ'R
  have hS : flowS L β' ≤ 2 * flowS L β := by
    have h1 := (abs_le.1 (hSr.trans hCjH)).1
    have hξ' : 0 < xiSqReal L β' := by
      have := hSp'
      unfold flowS at this
      exact (div_pos_iff_of_pos_right hχ').1 this
    have key : (xiSqReal L β / xiSqReal L β') / (chiReal L β / chiReal L β') =
        flowS L β / flowS L β' := by
      unfold flowS
      field_simp
    rw [key] at h1
    have h2 : 1 / 2 ≤ flowS L β / flowS L β' := by linarith
    rw [le_div_iff₀ hSp'] at h2
    linarith
  obtain ⟨hw', hS3⟩ := Auxiliary2571.sv_window hL1 hβ hβ' hβ0 hβ'0 hc hCc hlamlo hlamhi' hV' hS
  have hVpos := flowV_pos hβR
  have hV1 : v1 ≤ flowV L β := Real.sqrt_le_iff.2 ⟨hVpos.le, hw'⟩
  have hχβ : entryJ L ^ (-(1 / (q₀ - 3))) ≤ chiReal L β :=
    Auxiliary2571.chi_lookback hL1 hβ hβ' hdiff hχA
  have hKat := Auxiliary2571.atom_bound hL1 hβ hq₀ hc hS3 hχβ
  have hβ2 : (β : ℝ) ≤ 2 := (NNReal.coe_le_coe.2 hββ').trans (hb32.trans (by norm_num))
  have hξ : 0 < corrLength L β := by
    have := hSp
    unfold flowS at this
    exact Real.sqrt_pos.2 ((div_pos_iff_of_pos_right hχ).1 this)
  -- the Fourier moment
  have hΦ : eLpNorm (phi L β) (ENNReal.ofReal q₀) (nuMeasure L β) ^ q₀ ≤ ENNReal.ofReal A' := by
    have hnorm := Auxiliary336.phi_norm_pow_le hβ hξ hq₀ hβ2 hKat
    have hN : latticeWeakNorm L β (3 / 2)
        (fun x => ∑' y, interaction L y * normalizedTwoPoint L β (x - y)) ^ 3 ≤
        ENNReal.ofReal Cabs ^ 3 := by gcongr
    have h2 : ((2 : ℝ≥0∞)) ^ (q₀ - 1) = ENNReal.ofReal (2 ^ (q₀ - 1)) := by
      rw [← ENNReal.ofReal_rpow_of_nonneg (by norm_num : (0 : ℝ) ≤ 2) (by linarith : 0 ≤ q₀ - 1)]
      simp
    refine hnorm.trans ?_
    calc _ ≤ (2 : ℝ≥0∞) ^ (q₀ - 1) * (ENNReal.ofReal Kat +
          ENNReal.ofReal B * ENNReal.ofReal Cabs ^ 3) := by gcongr
      _ = ENNReal.ofReal A' := by
        rw [h2, hA'def, ← ENNReal.ofReal_pow hCabs.le, ← ENNReal.ofReal_mul hB0,
          ← ENNReal.ofReal_add hKat0.le (by positivity),
          ← ENNReal.ofReal_mul (by positivity)]
  -- the rows
  have hatχ' : ∀ s ∈ Set.Icc x₀ χ, atχ s ≤ β ∧ chiReal L (atχ s) = s ∧
      Cbr * entryR L ≤ flowTime L (atχ s) := fun s hs =>
    ⟨(hatχ s hs).1, (hatχ s hs).2.1,
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (by linarith)).trans (hatχ s hs).2.2⟩
  obtain ⟨-, -, -, -, -, -, hlast⟩ := hrows L hLr β hβ hlo hhi
  obtain ⟨-, -, hM2⟩ := hlast atχ hatχ'
  obtain ⟨-, -, hρle, hmass, -, -⟩ := hM2 err herr hsrc z hz
  have hd0 : 0 < entryJ L := entryJ_pos hL1
  have hd1 : entryJ L ≤ 1 := by
    have : (1 : ℝ) ≤ (rangeCount L : ℝ) := by exact_mod_cast rangeCount_pos hL1
    unfold entryJ
    exact inv_le_one_of_one_le₀ this
  have hfin : ∀ y, major i y ≠ ⊤ := fun y =>
    ne_top_of_le_ne_top (ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hmass i))
      (le_tsum _ y)
  have hq : ∀ b y, qPart i b (-y) = qPart i b y := by
    intro b y
    simp only [qPart, Auxiliary426.marked_neg, Auxiliary2102.fourier_low_neg]
  have heven : ∀ y, major i (-y) = major i y := by
    intro y
    simp only [major, good, hq]
  have hh0 : ∀ x, 0 ≤ h x := fun x =>
    (hh x).nonneg fun y => mul_nonneg ENNReal.toReal_nonneg (hg _)
  have hrow := Auxiliary2102.row_le_tested L β (ρ i) (major i) (fun A x y => hρle i A x y) heven hfin
    g h hg hh
  have hcval : ENNReal.ofReal (corrLength L β ^ 6) / susceptibility L β ^ 2 =
      ENNReal.ofReal (corrLength L β ^ 6 / chiReal L β ^ 2) := by
    rw [← Auxiliary214.ofReal_chiReal hβ, ← ENNReal.ofReal_pow hχ.le,
      ENNReal.ofReal_div_of_pos (by positivity)]
  have hm1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal (m : ℝ) :=
    ENNReal.one_le_ofReal.2 (by exact_mod_cast hm)
  have hstep1 : normRow i g ≤ ENNReal.ofReal (corrLength L β ^ 6 / chiReal L β ^ 2) *
      eLpNorm (fun q : Set (Fin 6 → ℤ) × (Fin 6 → ℤ) => testedSum (Auxiliary2102.convJ L h) q.1 q.2)
        (ENNReal.ofReal (m : ℝ)) (rootedLaw L β) := by
    refine Auxiliary2102.lp_const_le (rootedLaw L β) m hm
      (fun q => sourceRowRate L β (ρ i) (fun x => ENNReal.ofReal (g x)) q.1 q.2)
      (fun q => testedSum (Auxiliary2102.convJ L h) q.1 q.2) _ ENNReal.ofReal_ne_top
      (fun q => ?_) (Auxiliary343.aestronglyMeasurable_rootedLaw L β _)
    rw [← hcval]
    exact hrow q.1 q.2
  -- the uniform rooted tree norm
  have hvb := Auxiliary2571.hvb_bound hβ m hv1 hV1
  have hvb' : volumeBiased L β (fun A => ENNReal.ofReal (normalizedVolume L β A) ^ m) ≤
      ENNReal.ofReal Cm := hvb
  have hbasic : ∀ g' : (Fin 6 → ℤ) → ℝ≥0∞, (∀ x, g' x < ⊤) →
      eLpNorm (fun p : Set (Fin 6 → ℤ) × (Fin 6 → ℤ) => testedSum g' p.1 p.2)
          (ENNReal.ofReal ((m : ℕ) : ℝ)) (rootedLaw L β) ≤
        ENNReal.ofReal (C₁ * chiReal L β ^ 2 / corrLength L β ^ 6) *
          (eLpNorm (phi L β) (ENNReal.ofReal q₀) (nuMeasure L β)) ^ 2 *
          scaledNorm L β (ENNReal.ofReal (q₀ / 2)) (fun x => (g' x).toReal) :=
    fun g' hg' => htree L hL1 β hβ hβ0 g' hg'
  have hT1 := Auxiliary2102.tree_uniform hβ hξ (ENNReal.ofReal (m : ℝ)) hm1 C₂ C₂ q₀ hC₂ hC₂.le
    (by linarith)
    (fun g' hg' => by
      rw [ENNReal.toReal_ofReal (by linarith : 0 ≤ q₀ / 2)]
      exact Auxiliary343.core_finite hβ hξ m hm Cm C₁ hCm hC₁ hvb' q₀ (q₀ / 2) (by linarith) le_rfl
        hbasic g' hg')
    (fun g' hg' => Auxiliary343.core_top hβ hξ m hm Cm C₁ hCm hC₁ hvb' q₀ _ g' hg')
    p hp (Auxiliary2102.convJ L h) (Auxiliary2102.convJ_lt_top L h hh0)
  have he : q₀ / (2 * p.toReal) = q₀ / 2 * p.toReal⁻¹ := by ring
  rw [he] at hT1
  have hρ : p.toReal = 0 ∨ q₀ / 2 ≤ p.toReal := by
    by_cases hptop : p = ⊤
    · left
      simp [hptop]
    · right
      have := ENNReal.toReal_mono hptop hp
      rwa [ENNReal.toReal_ofReal (by linarith)] at this
  have hΦf := Auxiliary2102.phi_factor_le _ (by linarith) hΦ hρ
  have hp1 : (1 : ℝ≥0∞) ≤ p := le_trans (ENNReal.one_le_ofReal.2 (by linarith)) hp
  have hconv := Auxiliary2102.scaledNorm_convJ_le hL1 β hp1 h hh0
  have hVp : 0 ≤ flowV L β ^ (1 - q₀ / 2 * p.toReal⁻¹) := by positivity
  have hdneg : 1 ≤ entryJ L ^ (-ε) :=
    Real.one_le_rpow_of_pos_of_le_one_of_nonpos hd0 hd1 (by linarith)
  show normRow i g ≤ ENNReal.ofReal ((C₂ + C₂) * (1 + A') * entryJ L ^ (-ε) *
      flowV L β ^ (1 - q₀ / 2 * p.toReal⁻¹)) * scaledNorm L β p h
  have hkey : ∀ (a b e : ℝ) (S : ℝ≥0∞), 0 ≤ a → 0 ≤ b →
      ENNReal.ofReal a * (ENNReal.ofReal b * ENNReal.ofReal e * S) =
        ENNReal.ofReal (a * b * e) * S := by
    intro a b e S ha hb
    rw [ENNReal.ofReal_mul (mul_nonneg ha hb), ENNReal.ofReal_mul ha]
    ring
  calc normRow i g ≤ ENNReal.ofReal (corrLength L β ^ 6 / chiReal L β ^ 2) *
      eLpNorm (fun q : Set (Fin 6 → ℤ) × (Fin 6 → ℤ) => testedSum (Auxiliary2102.convJ L h) q.1 q.2)
        (ENNReal.ofReal (m : ℝ)) (rootedLaw L β) := hstep1
    _ ≤ ENNReal.ofReal (corrLength L β ^ 6 / chiReal L β ^ 2) *
        (ENNReal.ofReal ((C₂ + C₂) * chiReal L β ^ 2 / corrLength L β ^ 6 *
          flowV L β ^ (1 - q₀ / 2 * p.toReal⁻¹)) *
          ENNReal.ofReal (1 + A') *
          scaledNorm L β p h) := by
        gcongr
        refine hT1.trans ?_
        gcongr
        · rw [ENNReal.ofReal_add zero_le_one hA'0, ENNReal.ofReal_one]
          exact hΦf
    _ = ENNReal.ofReal ((C₂ + C₂) * flowV L β ^ (1 - q₀ / 2 * p.toReal⁻¹) * (1 + A')) *
          scaledNorm L β p h := by
        rw [hkey _ _ _ _ (by positivity) (by positivity)]
        congr 2
        field_simp
    _ ≤ _ := by
        gcongr ?_ * _
        apply ENNReal.ofReal_le_ofReal
        calc (C₂ + C₂) * flowV L β ^ (1 - q₀ / 2 * p.toReal⁻¹) * (1 + A')
            ≤ (C₂ + C₂) * flowV L β ^ (1 - q₀ / 2 * p.toReal⁻¹) * ((1 + A') * entryJ L ^ (-ε)) := by
              gcongr
              exact le_mul_of_one_le_right (by positivity) hdneg
          _ = _ := by ring

end Z6
