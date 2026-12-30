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
public import Z6.Proofs.EntryEarlyWindowBulkArmNormsDSAux
public import Z6.Proofs.EntryEarlyWindowBulkArmNormsDSAux2
import Z6.Proofs.DyadicDeletedSourceBlockBoundsAux
import Z6.Evolution.MarkResidualAndKernelIdentities

/-! # Early-window bulk arm norms -/

public section

open Classical
open MeasureTheory Filter Set UnitAddTorus
open scoped NNReal ENNReal DiscreteConvolution Topology ComplexConjugate

namespace Z6

set_option linter.unusedVariables false in
theorem entry_early_window_bulk_arm_norms_of_inputs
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
    (h_entry_early_window_earlier_row_rate : ∀ (W cSrc : ℝ) (hW : 0 < W) (hcSrc : 0 < cSrc)
    (m : ℕ) (hm : 1 ≤ m) (ε : ℝ) (hε : 0 < ε) (P kg : ℝ) (hP : 0 < P) (hkg : 0 < kg)
    (Klook : ℝ) (hKlook : 0 ≤ Klook),
∃ Cb : ℝ, 0 < Cb ∧
    ∃ η : ℝ, 0 < η ∧ ∀ q₀ : ℝ, 3 < q₀ → q₀ < 3+η →
    ∀ ς : ℝ, 0 < ς →
    ∃ n : ℕ, m ≤ n ∧
    ∀ Cenv : ℝ, 0 < Cenv →
    ∃ C : ℝ, 0 < C ∧
    ∃ L₀ : ℕ, 1 ≤ L₀ ∧ ∀ L : ℕ, L₀ ≤ L →
      ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
      entryS0 L / 32 - Klook * Real.log (1 / entryJ L) ≤ flowTime L β → flowTime L β ≤ entryS0 L →
      let G := flowG L β
      let χ := chiReal L β
      let V := flowV L β
      let d := entryJ L
      let ξ := corrLength L β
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
        let u := z/χ
        let block := Set.Icc (max x₀ (z/2)) z
        let mass (A : Finset (Fin 6 → ℤ)) (x y : Fin 6 → ℤ) (s : ℝ) :=
          factor s A x y * source s A x y / χ
        let ρ (i : Fin 2) (A : Finset (Fin 6 → ℤ)) (x y : Fin 6 → ℤ) :=
          ∫⁻ s in block, ENNReal.ofReal (mass A x y s *
            good i s (y-x) / (good 0 s (y-x) + good 1 s (y-x) + err s A x y))
        let normRow (i : Fin 2) (g : (Fin 6 → ℤ) → ℝ) :=
          (∫⁻ p, (sourceRowRate L β (ρ i) (fun x => ENNReal.ofReal (g x)) p.1 p.2) ^ m
            ∂rootedLaw L β) ^ (1 / (m : ℝ))
        u ≤ 1/2 → ∀ (i : Fin 2) (g : (Fin 6 → ℤ) → ℝ), (∀ x, 0 ≤ g x) →
        ((∑' x, ENNReal.ofReal (g x)) + eLpNorm g 2 Measure.count +
          (∑' x, ENNReal.ofReal (normalizedTwoPoint L β x * g x))) ≤ ENNReal.ofReal (d ^ (-kg)) →
        let main := ENNReal.ofReal (C * d ^ (-ε) * G * u) *
          scaledNorm L β (ENNReal.ofReal (q₀/2)) g
        normRow i g ≤ main + ENNReal.ofReal (C * d ^ P) ∧
        ∀ R : ℝ, 1 ≤ R → q₀*(2-ς) > 6 →
          V * R ^ 2 ≤ 1 →
          (∀ θ, R < torusFreqNorm θ * ξ → ∑' x, (g x : ℂ) • mFourier x θ = 0) →
          (∀ s ∈ Set.Icc x₀ χ, ∀ θ, let w := torusFreqNorm θ * corrLength L (atχ s)
            w ≤ n * R →
              phi L (atχ s) θ ≤ Cenv * (1+w) ^ (-2+ς) ∧
              (markedKernelHat L (atχ s) θ).re ≤ Cenv * (1+w) ^ (-4+2*ς)) →
          normRow i g ≤ main * ENNReal.ofReal (Real.sqrt (V * R ^ 2)) + ENNReal.ofReal (C * d ^ P))
    (h_entry_early_window_spatial_row_rate : ∀ (W cSrc : ℝ) (hW : 0 < W) (hcSrc : 0 < cSrc)
    (m : ℕ) (hm : 1 ≤ m) (ε : ℝ) (hε : 0 < ε) (Klook : ℝ) (hKlook : 0 ≤ Klook),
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
              scaledNorm L β p h)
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
    (h_entry_early_window_incoming_mixture : ∀ (W P Klook : ℝ) (hW : 0 < W) (hP : 0 < P)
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
        let errTot := fun (U : Finset (Fin 6 → ℤ)) u v =>
          x⁻¹ * ∫ y in x₀..x, E U u v y * err U u y v
        (∀ (U : Finset (Fin 6 → ℤ)) u,
          (∀ v, IntervalIntegrable (fun y => E U u v y * err U u y v) volume x₀ x) ∧
          scaledNorm L β 2 (errTot U u) ≤ ENNReal.ofReal (Csrc * entryJ L ^ (P - W / 2))) ∧
        ∃ ϖ : Measure ℝ, ϖ (Set.Icc v₀ 1)ᶜ = 0 ∧
          ϖ (Set.Icc v₀ 1) ≤ ENNReal.ofReal (Csrc * H ^ 5) ∧
          ∀ z : (Fin 6 → ℤ), Integrable (fun v => v * markedKernel L (B (v * x)) z) ϖ ∧
            normalizedTwoPoint L β z ≤ 2 * v₀ * normalizedTwoPoint L (B x₀) z +
              (∫ v, v * markedKernel L (B (v * x)) z ∂ϖ) + errTot ∅ 0 z)
    (k cMix ε : ℝ) (hk : 0 < k) (hc : 0 < cMix)
    (hε : 0 < ε) (Klook : ℝ) (hKlook : 0 ≤ Klook) :
    ∃ Cb C η : ℝ, 0 < Cb ∧ 0 < C ∧ 0 < η ∧
    ∃ L₀ : ℕ, 1 ≤ L₀ ∧ ∀ L : ℕ, L₀ ≤ L →
      ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
      entryS0 L / 32 - Klook * Real.log (1 / entryJ L) ≤ flowTime L β → flowTime L β ≤ entryS0 L →
      let χ := chiReal L β
      let d := entryJ L
      let ξ := corrLength L β
      let a := twoSourceExponent
      let h (i : Fin 2) : ℝ := ![1, d ^ (7 / 100 : ℝ)] i
      let qPart (i : Fin 2) (b : ℝ≥0) (x : Fin 6 → ℤ) :=
        let cut := {θ : UnitAddTorus (Fin 6) | torusFreqNorm θ * corrLength L b ≤
          d ^ (-(1/8) : ℝ)}
        let low := min (markedKernel L b x) ‖∫ θ in cut, markedKernelHat L b θ * conj (mFourier x θ)‖
        if i = 0 then low else markedKernel L b x - low
      let v₀ := d ^ k
      ∀ atχ : ℝ → ℝ≥0, (∀ s ∈ Set.Icc (v₀*χ) χ, atχ s ≤ β ∧ chiReal L (atχ s) = s ∧
        Cb * entryR L ≤ flowTime L (atχ s)) →
        let pv (v : ℝ) (x : Fin 6 → ℤ) := v * ∑' z, interaction L z * markedKernel L (atχ (v*χ)) (x-z)
        let rawBulk (x : Fin 6 → ℤ) := ∫⁻ v in Set.Icc v₀ 1, ENNReal.ofReal
          (cMix * Real.log (1 / d) ^ 4 * markedKernel L (atχ (v*χ)) x)
        let bulk (x : Fin 6 → ℤ) := ∫⁻ v in Set.Icc v₀ 1, ENNReal.ofReal
          (pv v x * cMix * Real.log (1 / d) ^ 4 / v)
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
  obtain ⟨Cb, c, Cabs, hCb, hcpos, hCabs, hcoarse⟩ :=
    h_entry_coarse_inputs_for_early_analytic_estimates
  obtain ⟨Cmom, Cc, Cσ, hCc, hCσ, Lc, hLc1, hLc⟩ := hcoarse k 1 0 hk.le one_pos
  obtain ⟨Cr, Cs, hCr, hCs, Lr, hLr1, hrows⟩ :=
    h_entry_early_window_rows_and_height 1 1 (2 * ε) Klook one_pos one_pos (by positivity) hKlook
  obtain ⟨Lsm, hsm⟩ := Auxiliary349.small_coupling 1 Cc one_pos
  clear h_entry_early_window_rows_and_height h_entry_early_window_earlier_row_rate
    h_entry_early_window_spatial_row_rate
    h_entry_early_window_incoming_mixture hcoarse
  set A := Cabs with hAdef
  have hA : 0 ≤ A := hCabs.le
  set C₀ := Cs with hC₀def
  set C₁ := Cs with hC₁def
  have hC₀ : 0 < C₀ := hCs
  have hC₁ : 0 < C₁ := hCs
  set Cq := 3 * (1 + A) with hCq; have hCq0 : 0 < Cq := by positivity
  set Kb := 16 * cMix * Cq * k with hKb; have hKb0 : 0 < Kb := by positivity
  set Lg := (20 / ε) ^ 5 with hLg; have hLg0 : 0 < Lg := by positivity
  set C := (1 + Cq) * (1 + Kb) * (1 + Lg) * (1 + C₀ + C₁) with hCdef
  set η := min (1 / 4 : ℝ) (ε / (4 * k)) with hηdef
  refine ⟨Cb, C, η, hCb, by positivity, by positivity,
    max 1 (max Lc (max Lr Lsm)), le_max_left _ _, ?_⟩
  intro L hL β hβ hstart hend χ d ξ a h qPart v₀ atχ hatχ pv rawBulk bulk distal Φ
  simp only [max_le_iff] at hL
  obtain ⟨hL1, hLc', hLr', hLsm⟩ := hL
  obtain ⟨_, hEn, _, _, hcmp, _⟩ := hLc L hLc'
  have hd : 0 < d := entryJ_pos hL1
  obtain ⟨hdhalf, -, hsmall⟩ := hsm L hLsm d hd (by simp [d])
  have hd1 : d ≤ 1 := by linarith
  have hχ : 0 < χ := chiReal_pos (by simpa using hβ)
  have hv₀ : 0 < v₀ := Real.rpow_pos_of_pos hd k
  have hv₀1 : v₀ ≤ 1 := Real.rpow_le_one hd.le hd1 hk.le
  have hlogd : 0 ≤ Real.log (1 / d) := Real.log_nonneg (by rw [le_div_iff₀ hd]; linarith)
  have hfβ : flowTime L β = Real.log χ := rfl
  have hCbβ : Cb * entryR L ≤ flowTime L β := by
    have h1 := (hatχ χ ⟨mul_le_of_le_one_left hχ.le hv₀1, le_rfl⟩).2.2
    have h2 : flowTime L (atχ χ) = Real.log χ := by
      rw [flowTime, (hatχ χ ⟨mul_le_of_le_one_left hχ.le hv₀1, le_rfl⟩).2.1]
    rwa [h2, ← hfβ] at h1
  have hpt : ∀ v ∈ Set.Icc v₀ 1,
      (∀ x, 0 ≤ markedKernel L (atχ (v * χ)) x) ∧ (∀ x, markedKernel L (atχ (v * χ)) x ≤ 1) ∧
      Summable (markedKernel L (atχ (v * χ))) ∧ ∑' x, markedKernel L (atχ (v * χ)) x = 1 ∧
      ∀ p : ℝ, 1 ≤ p → p ≤ 2 →
        scaledNorm L β (ENNReal.ofReal p) (markedKernel L (atχ (v * χ))) ≤
          ENNReal.ofReal (Cq * v ^ (3 / p - 3)) := by
    intro v hv
    have hvpos : 0 < v := hv₀.trans_le hv.1
    have hvχ : v * χ ∈ Set.Icc (v₀ * χ) χ :=
      ⟨mul_le_mul_of_nonneg_right hv.1 hχ.le, by nlinarith [hv.2]⟩
    obtain ⟨hbβ, hχb, hCbb⟩ := hatχ (v * χ) hvχ
    have hb : (atχ (v * χ) : ℝ≥0∞) < criticalIntensity L :=
      (ENNReal.coe_le_coe.mpr hbβ).trans_lt hβ
    have htb : flowTime L (atχ (v * χ)) = Real.log (v * χ) := by rw [flowTime, hχb]
    have hbT : flowTime L (atχ (v * χ)) ≤ entryS0 L := by
      rw [htb]
      exact (Real.log_le_log (mul_pos hvpos hχ) hvχ.2).trans (hfβ ▸ hend)
    have hdiff : |flowTime L β - flowTime L (atχ (v * χ))| ≤ k * Real.log (1 / d) := by
      rw [htb, hfβ]
      have h1 : Real.log (v * χ) ≤ Real.log χ := Real.log_le_log (mul_pos hvpos hχ) hvχ.2
      rw [abs_of_nonneg (by linarith)]
      exact Auxiliary349.history_time hd hχ (mul_le_mul_of_nonneg_right hv.1 hχ.le)
    have hc := hcmp β hβ hCbβ hend (atχ (v * χ)) hb hCbb hbT hdiff
    obtain ⟨_, _, _, hXβ, _, _, hxi, _⟩ := hc
    have hr : chiReal L (atχ (v * χ)) / chiReal L β = v := by
      rw [hχb]; exact mul_div_cancel_right₀ v hχ.ne'
    have hxi' : |(xiSqReal L (atχ (v * χ)) / xiSqReal L β) / v - 1| ≤ 1 / 2 := by
      rw [hr] at hxi
      exact hxi.trans (by simpa [d] using hsmall)
    have hlo := (abs_le.mp hxi').1
    have hu : v / 2 ≤ xiSqReal L (atχ (v * χ)) / xiSqReal L β := by
      have h2 : 1 / 2 ≤ (xiSqReal L (atχ (v * χ)) / xiSqReal L β) / v := by linarith
      rw [le_div_iff₀ hvpos] at h2
      linarith
    have hratio : xiSqReal L β * v ≤ 2 * xiSqReal L (atχ (v * χ)) := by
      rw [le_div_iff₀ hXβ] at hu
      linarith
    have hXb : 0 < xiSqReal L (atχ (v * χ)) := by
      have : 0 < xiSqReal L β * v := mul_pos hXβ hvpos
      linarith
    exact Auxiliary2565.point_facts' hA hb hvpos hXβ hXb hratio (hEn _ hb hCbb hbT).2
  -- the concrete q-split at the lookback window (the rows-and-height input, at the exponent `2ε`)
  have hQ' := hrows L hLr' β hβ hstart hend
  simp only at hQ'
  obtain ⟨_, _, _, hqx, hq3, hq2, _⟩ := hQ'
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
  have hlog5 : Real.log (1 / d) ^ 5 ≤ Lg * d ^ (-ε / 4) := Auxiliary2565.log_pow_le hd hd1 hε
  have hlogv₀ : Real.log (1 / v₀) = k * Real.log (1 / d) := by
    change Real.log (1 / d ^ k) = _
    rw [one_div, ← Real.inv_rpow hd.le, Real.log_rpow (inv_pos.2 hd), one_div]
  -- the incoming arm `p_v`
  have hpv : ∀ v ∈ Set.Icc v₀ 1, ∀ p : ℝ, 1 ≤ p → p ≤ 2 →
      scaledNorm L β (ENNReal.ofReal p) (pv v) ≤ ENNReal.ofReal (Cq * v ^ (3 / p - 2)) := by
    intro v hv p hp1 hp2
    have hvpos : 0 < v := hv₀.trans_le hv.1
    obtain ⟨hq0, _, _, _, hqn⟩ := hpt v hv
    have hr : (1 : ℝ≥0∞) ≤ ENNReal.ofReal p := by
      rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hp1
    change scaledNorm L β (ENNReal.ofReal p)
      (fun x => v * ∑' z, interaction L z * markedKernel L (atχ (v * χ)) (x - z)) ≤ _
    rw [Auxiliary2565.scaledNorm_const_mul L β _ hvpos.le]
    calc ENNReal.ofReal v * scaledNorm L β (ENNReal.ofReal p)
          (fun x => ∑' z, interaction L z * markedKernel L (atχ (v * χ)) (x - z))
        ≤ ENNReal.ofReal v * ENNReal.ofReal (Cq * v ^ (3 / p - 3)) := by
          gcongr
          exact (Auxiliary2565.conv_scaled_le hL1 β hr _ hq0).trans (hqn p hp1 hp2)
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
    refine (Auxiliary2565.mix_scaled_le L β measurableSet_Icc hp1 g _ hF hgn).trans ?_
    refine (Auxiliary2565.lintegral_inv_le hv₀ hv₀1 (by positivity)).trans ?_
    refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
    rw [hlogv₀, hKb]
    ring
  have hH4 : ∀ v ∈ Set.Icc v₀ 1,
      Real.log (1 / d) ^ 4 ≤ 16 * Real.log (1 / d) ^ 4 := by
    intro v _
    have := pow_nonneg hlogd 4
    linarith
  have hwin : ∀ v ∈ Set.Icc v₀ 1, ∀ p : ℝ, 0 < p →
      v ^ (3 / p - 2) ≤ d ^ (-k * |2 - 3 / p|) := by
    intro v hv p hp
    rw [abs_sub_comm]
    exact Auxiliary2565.pow_window hd hd1 hk.le hv.1 hv.2
  have hraw : ∀ p : ℝ, 1 ≤ p → p ≤ 2 →
      (∀ x, rawBulk x ≠ ⊤) ∧ scaledNorm L β (ENNReal.ofReal p) (fun x => (rawBulk x).toReal) ≤
        ENNReal.ofReal (Kb * Real.log (1 / d) ^ 5 * d ^ (-k * |2 - 3 / p|)) := by
    intro p hp1 hp2
    refine hmix (fun v x => cMix * Real.log (1 / d) ^ 4 *
      markedKernel L (atχ (v * χ)) x) p hp1 hp2 ?_ ?_
    · intro v hv x
      obtain ⟨hq0, hq1, _⟩ := hpt v hv
      have := hH4 v hv
      have h4 : 0 ≤ Real.log (1 / d) ^ 4 := by positivity
      calc cMix * Real.log (1 / d) ^ 4 * markedKernel L (atχ (v * χ)) x
          ≤ cMix * Real.log (1 / d) ^ 4 * 1 := by
            gcongr; exact hq1 x
        _ ≤ cMix * (16 * Real.log (1 / d) ^ 4) := by rw [mul_one]; gcongr
    · intro v hv
      have hvpos : 0 < v := hv₀.trans_le hv.1
      obtain ⟨hq0, _, _, _, hqn⟩ := hpt v hv
      rw [Auxiliary2565.scaledNorm_const_mul L β _ (by positivity)]
      calc ENNReal.ofReal (cMix * Real.log (1 / d) ^ 4) *
            scaledNorm L β (ENNReal.ofReal p) (markedKernel L (atχ (v * χ)))
          ≤ ENNReal.ofReal (cMix * Real.log (1 / d) ^ 4) *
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
          have h4 : 0 ≤ Real.log (1 / d) ^ 4 := by positivity
          rw [div_eq_mul_inv, div_eq_mul_inv]
          have hvi : 0 ≤ v⁻¹ := inv_nonneg.2 hvpos.le
          calc cMix * Real.log (1 / d) ^ 4 *
                (Cq * (v ^ (3 / p - 2) * v⁻¹))
              ≤ cMix * (16 * Real.log (1 / d) ^ 4) * (Cq * (d ^ (-k * |2 - 3 / p|) * v⁻¹)) := by
                gcongr
            _ = _ := by ring
  have hblk : ∀ p : ℝ, 1 ≤ p → p ≤ 2 →
      (∀ x, bulk x ≠ ⊤) ∧ scaledNorm L β (ENNReal.ofReal p) (fun x => (bulk x).toReal) ≤
        ENNReal.ofReal (Kb * Real.log (1 / d) ^ 5 * d ^ (-k * |2 - 3 / p|)) := by
    intro p hp1 hp2
    refine hmix (fun v x => pv v x * cMix * Real.log (1 / d) ^ 4 / v)
      p hp1 hp2 ?_ ?_
    · intro v hv x
      have hvpos : 0 < v := hv₀.trans_le hv.1
      obtain ⟨hq0, hq1, _⟩ := hpt v hv
      have hpvle : pv v x ≤ v := by
        change v * ∑' z, interaction L z * markedKernel L (atχ (v * χ)) (x - z) ≤ v
        exact mul_le_of_le_one_right hvpos.le (Auxiliary2565.conv_le_one hL1 _ hq0 hq1 x)
      have h4 : 0 ≤ Real.log (1 / d) ^ 4 := by positivity
      have := hH4 v hv
      calc pv v x * cMix * Real.log (1 / d) ^ 4 / v
          ≤ v * cMix * Real.log (1 / d) ^ 4 / v := by gcongr
        _ = cMix * Real.log (1 / d) ^ 4 := by field_simp
        _ ≤ cMix * (16 * Real.log (1 / d) ^ 4) := by gcongr
    · intro v hv
      have hvpos : 0 < v := hv₀.trans_le hv.1
      have e : (fun x => pv v x * cMix * Real.log (1 / d) ^ 4 / v) =
          fun x => (cMix * Real.log (1 / d) ^ 4 / v) * pv v x := by
        funext x; ring
      rw [e, Auxiliary2565.scaledNorm_const_mul L β _ (by positivity)]
      calc ENNReal.ofReal (cMix * Real.log (1 / d) ^ 4 / v) *
            scaledNorm L β (ENNReal.ofReal p) (pv v)
          ≤ ENNReal.ofReal (cMix * Real.log (1 / d) ^ 4 / v) *
            ENNReal.ofReal (Cq * v ^ (3 / p - 2)) := by gcongr; exact hpv v hv p hp1 hp2
        _ ≤ _ := by
          rw [← ENNReal.ofReal_mul (by positivity)]
          refine ENNReal.ofReal_le_ofReal ?_
          have h1 := hH4 v hv
          have h2 := hwin v hv p (by linarith only [hp1])
          have h3 : 0 ≤ v ^ (3 / p - 2) := Real.rpow_nonneg hvpos.le _
          have h4 : 0 ≤ Real.log (1 / d) ^ 4 := by positivity
          rw [div_eq_mul_inv, div_eq_mul_inv]
          have hvi : 0 ≤ v⁻¹ := inv_nonneg.2 hvpos.le
          calc cMix * Real.log (1 / d) ^ 4 * v⁻¹ *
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
    rw [Auxiliary2565.scaledNorm_eq_tsum L β one_pos]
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
          rw [← ENNReal.ofReal_tsum_of_nonneg (Auxiliary2565.markedKernel_nonneg L β) hsβ, h1β,
            ENNReal.ofReal_one]
      _ < ⊤ := ENNReal.one_lt_top
  have e32 : d ^ (-k * |2 - 3 / (3 / 2 : ℝ)|) = 1 := by norm_num
  have hb32 := (hblk (3 / 2) (by norm_num) (by norm_num)).2; rw [e32, mul_one] at hb32
  have hd0 : scaledNorm L β ⊤ (fun x => (distal 0 x).toReal) ≤
      ENNReal.ofReal (Kb * Real.log (1 / d) ^ 5 * (C₀ * d ^ (-ε / 4))) := by
    rw [hdistfun 0]
    refine (scaledNorm_convolution_le L β (one_le (3 / 2) (by norm_num)) (one_le 3 (by norm_num))
      le_top (Auxiliary2565.young_top (by norm_num : (0 : ℝ) < 3 / 2) (by norm_num : (0 : ℝ) < 3)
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
      (one_le _ hs1) (Auxiliary2565.young_ofReal (by linarith only [hr1]) (by norm_num) (by positivity)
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
    Auxiliary2565.const_bounds hCq0.le hKb0.le hLg0.le hC₀.le hC₁.le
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
    have hk' := Auxiliary2565.exp_bound hk hη2 hr1 hr2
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
    exact Auxiliary2565.phi_part (pv v) (fun j x => (distal j x).toReal) h (by simp [h])
      (by simp [h]) hd hd1 hε hk hη1 hη2
      (hv₀.trans_le hv.1) hv.2 hv.1 hCq0 hKb0 hLg0 hC₀ hC₁ hC1 hC2 hC6 hlog5
      (hpv v hv) hd0 hd16 hd1r

end Z6
