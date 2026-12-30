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
import Z6.Proofs.EntryEarlyWindowMixedReturnOfInputsV4Aux3
import Z6.Proofs.EntryEarlyWindowMixedReturnOfInputsV4Aux6

/-! # Early-window mixed return from its inputs -/

public section

open Classical
open MeasureTheory Filter Set UnitAddTorus
open scoped NNReal ENNReal DiscreteConvolution Topology ComplexConjugate

namespace Z6

set_option linter.unusedVariables false in
/-- Use of the hypotheses: the coarse inputs give `G ≥ c`, `V ≥ c`, the volume moments, `η₁,
Q/(G²χ³), λ ≤ C j` (marks, last visit, rare part) and `χ ≥ j^(-49)`; the incoming mixture (at `W =
48`) gives the chart, the error kernel and the arm decomposition; early-entry-exceptional-rows
bounds the eight pairs with an entry or error arm by `C j³`; rows-and-height (the majorant masses),
the spatial row rate (block rows at `p = q₀/2`) and the bulk arm norms (`‖p_v‖_(q₀/2)`) bound the
good-good pair. The hypotheses `h_entry_early_window_common_boundary_hundredth_moment`,
`h_entry_early_window_kappa_two_envelopes`, `h_entry_early_window_earlier_row_rate` and
`h_entry_early_window_entry_and_exceptional_remainder` are not needed on the early window (`G ≥ c`
makes the small-`G` branch of the argument empty). -/
theorem entry_early_window_mixed_return_of_inputs
    (h_entry_early_window_rows_and_height : ∀ (W cSrc ς Klook : ℝ) (hW : 0 < W) (hcSrc : 0 < cSrc) (hς : 0 < ς) (hKlook : 0 ≤ Klook),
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
    (h_entry_early_window_common_boundary_hundredth_moment : ∀ (Klook : ℝ) (hKlook : 0 ≤ Klook),
        ∃ C : ℝ, 0 < C ∧
        ∃ L₀ : ℕ, 1 ≤ L₀ ∧ ∀ L : ℕ, L₀ ≤ L →
          ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
          entryS0 L / 32 - Klook * Real.log (1 / entryJ L) ≤ flowTime L β → flowTime L β ≤ entryS0 L →
          volumeBiased L β (fun A => boundaryOverlapWeight L β A ^ (100 : ℕ)) ^ (1 / 100 : ℝ) ≤
            ENNReal.ofReal (C * entryJ L ^ (1 / 20 : ℝ)))
    (h_entry_early_window_kappa_two_envelopes : ∀ (ς τ wide Klook : ℝ) (hς : 0 < ς) (hτ : 0 < τ) (hwide : 0 < wide) (hKlook : 0 ≤ Klook),
        ∃ C radius a : ℝ, 0 < C ∧ 0 < radius ∧ 0 < a ∧
        ∃ L₀ : ℕ, 1 ≤ L₀ ∧ ∀ L : ℕ, L₀ ≤ L →
          ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
          entryS0 L / 32 - Klook * Real.log (1 / entryJ L) ≤ flowTime L β → flowTime L β ≤ entryS0 L →
          let j := entryJ L
          let w (θ : UnitAddTorus (Fin 6)) := torusFreqNorm θ * corrLength L β
          ∀ θ : UnitAddTorus (Fin 6),
            (∀ b : ℝ≥0, b ≤ β → flowTime L β - Real.log (1 / j) / 2 ≤ flowTime L b →
              radius ≤ torusFreqNorm θ * corrLength L b → a * j ^ 2 ≤ phi L b θ →
              ‖markRayleigh L b θ‖ ≤ τ) ∧
            (markedKernelHat L β θ).re ≤ C * ((1 + w θ) ^ (-4 + ς) + j ^ (1 - ς)) ∧
            phi L β θ ≤ C * ((1 + min (w θ) (j ^ (-(1 / 4) : ℝ))) ^ (-2 + ς) + j ^ 2) ∧
            (w θ ≤ wide * j ^ (-(9 / 40) : ℝ) →
              (markedKernelHat L β θ).re ≤ C * (1 + w θ) ^ (-4 + ς) ∧
              phi L β θ ≤ C * (1 + w θ) ^ (-2 + ς)))
    (h_entry_early_window_spatial_row_rate : ∀ (W cSrc : ℝ) (hW : 0 < W) (hcSrc : 0 < cSrc) (m : ℕ) (hm : 1 ≤ m) (ε : ℝ) (hε : 0 < ε) (Klook : ℝ) (hKlook : 0 ≤ Klook),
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
    (h_entry_early_window_earlier_row_rate : ∀ (W cSrc : ℝ) (hW : 0 < W) (hcSrc : 0 < cSrc) (m : ℕ) (hm : 1 ≤ m) (ε : ℝ) (hε : 0 < ε) (P kg : ℝ) (hP : 0 < P) (hkg : 0 < kg) (Klook : ℝ) (hKlook : 0 ≤ Klook),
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
    (h_entry_early_window_bulk_arm_norms : ∀ (k cMix ε : ℝ) (hk : 0 < k) (hc : 0 < cMix) (hε : 0 < ε) (Klook : ℝ) (hKlook : 0 ≤ Klook),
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
                  ENNReal.ofReal (C*d ^ (-ε) * h j * v ^ (a j-1)))
    (h_entry_early_window_entry_and_exceptional_remainder : ∀ (ε : ℝ) (hε : 0 < ε) (Klook : ℝ) (hKlook : 0 ≤ Klook),
        ∃ Cb P cSrc C : ℝ, 0 < Cb ∧ 0 < P ∧ 0 < cSrc ∧ 0 < C ∧
        ∃ L₀ : ℕ, 1 ≤ L₀ ∧ ∀ L : ℕ, L₀ ≤ L →
          ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
          entryS0 L / 32 - Klook * Real.log (1 / entryJ L) ≤ flowTime L β → flowTime L β ≤ entryS0 L →
          let χ := chiReal L β
          let d := entryJ L
          let ξ := corrLength L β
          let k : ℝ := 48
          let x₀ := d ^ k * χ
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
          let e₀ (z : Fin 6 → ℤ) := 2 * d ^ k * normalizedTwoPoint L (atχ x₀) z
          scaledNorm L β 1 e₀ ≤ ENNReal.ofReal (C * d ^ k) ∧
          scaledNorm L β (6/5) e₀ ≤ ENNReal.ofReal (C * Real.log (1/d) ^ C * d ^ (k/2)) ∧
          ∃ err : ℝ → Finset (Fin 6 → ℤ) → (Fin 6 → ℤ) → (Fin 6 → ℤ) → ℝ,
            (∀ A x z, AEMeasurable (fun s => err s A x z) (volume.restrict (Set.Icc x₀ χ))) ∧
            (∀ s ∈ Set.Icc x₀ χ, ∀ A x z, 0 ≤ err s A x z ∧ source s A x z ≤
              cSrc * H ^ 4 * markedKernel L (atχ s) (z-x) + err s A x z) ∧
            (∀ s ∈ Set.Icc x₀ χ, ∀ A x,
              scaledNorm L (atχ s) 2 (err s A x) ≤ ENNReal.ofReal (C * d ^ P)) ∧
            let arm (i : Fin 3) (A : Finset (Fin 6 → ℤ)) (x z : Fin 6 → ℤ) : ℝ≥0∞ :=
              if i = 0 then ENNReal.ofReal (factor x₀ A x z * τ x₀ A x z / χ)
              else ∫⁻ s in Set.Icc x₀ χ,
                let g := cSrc * H ^ 4 * markedKernel L (atχ s) (z-x)
                let e := err s A x z
                ENNReal.ofReal (factor s A x z * source s A x z *
                  (if i = 1 then g else e) / ((g+e) * χ))
            let smoothed (i : Fin 3) (x : Fin 6 → ℤ) :=
              ∑' z, ENNReal.ofReal (interaction L z) * arm i ∅ 0 (x-z)
            let Φ (i j : Fin 3) (x : Fin 6 → ℤ) := ENNReal.ofReal (ξ ^ 6) * smoothed i x *
              ∑' z, smoothed j z * ENNReal.ofReal (markedKernel L β (x-z))
            let row (t i j : Fin 3) (p : Set (Fin 6 → ℤ) × (Fin 6 → ℤ)) :=
              sourceRowRate L β (arm t) (Φ i j) p.1 p.2
            let size (t i j : Fin 3) :=
              (∫⁻ p, (row t i j p) ^ (100 : ℕ) ∂rootedLaw L β) ^ (1/100 : ℝ)
            (∀ t i j, t = 0 ∨ i = 0 ∨ j = 0 →
              size t i j ≤ ENNReal.ofReal (C * d ^ (k/2 - 2 - ε))) ∧
            (∑ t : Fin 3, ∑ i : Fin 3, ∑ j : Fin 3,
              if t = 1 ∧ i = 1 ∧ j = 1 then 0 else size t i j) ≤ ENNReal.ofReal (C * d ^ 3))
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
    (h_entry_early_window_incoming_mixture : ∀ (W P Klook : ℝ) (hW : 0 < W) (hP : 0 < P) (hKlook : 0 ≤ Klook),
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
    (h_entry_early_window_mixed_return_entry_and_exceptional_rows : ∀ (Klook : ℝ) (hKlook : 0 ≤ Klook),
        ∃ P₀ : ℝ, 0 < P₀ ∧ ∀ (P cSrc Cerr : ℝ), P₀ ≤ P → 0 < cSrc → 0 < Cerr →
        ∃ C : ℝ, 0 < C ∧ ∃ L₀ : ℕ, 1 ≤ L₀ ∧ ∀ L : ℕ, L₀ ≤ L →
          ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
            entryS0 L / 32 - Klook * Real.log (1 / entryJ L) ≤ flowTime L β →
            flowTime L β ≤ entryS0 L →
            let χ := chiReal L β
            let d := entryJ L
            let k : ℝ := 48
            let m : ℕ := 100000
            let x₀ := d ^ k * χ
            ∀ atχ : ℝ → ℝ≥0, (∀ s ∈ Set.Icc x₀ χ, atχ s ≤ β ∧ chiReal L (atχ s) = s) →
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
            ∀ err : ℝ → Finset (Fin 6 → ℤ) → (Fin 6 → ℤ) → (Fin 6 → ℤ) → ℝ,
              (∀ A x y, AEMeasurable (fun s => err s A x y) (volume.restrict (Set.Icc x₀ χ))) →
              (∀ s ∈ Set.Icc x₀ χ, ∀ A x y, 0 ≤ err s A x y ∧
                source s A x y ≤ cSrc * H ^ 4 * markedKernel L (atχ s) (y-x) + err s A x y) →
              (∀ s ∈ Set.Icc x₀ χ, ∀ A x, scaledNorm L (atχ s) 2 (err s A x) ≤
                ENNReal.ofReal (Cerr * d ^ P)) →
              let arm (i : Fin 3) (A : Finset (Fin 6 → ℤ)) (x y : Fin 6 → ℤ) : ℝ≥0∞ :=
                if i = 0 then ENNReal.ofReal (factor x₀ A x y * τ x₀ A x y / χ)
                else ∫⁻ s in Set.Icc x₀ χ,
                  let g := cSrc * H ^ 4 * markedKernel L (atχ s) (y-x)
                  let e := err s A x y
                  ENNReal.ofReal (factor s A x y * source s A x y *
                    (if i = 1 then g else e) / ((g+e) * χ))
              let tested (i j : Fin 3) (p : Set (Fin 6 → ℤ) × (Fin 6 → ℤ)) :=
                sourceRowRate L β (arm i)
                  (fun z => ∑' x, ENNReal.ofReal (interaction L x) * arm j ∅ 0 (z-x)) p.1 p.2
              (∑ i : Fin 3, ∑ j : Fin 3, if i = 1 ∧ j = 1 then 0 else
                (∫⁻ p, (tested i j p) ^ m ∂rootedLaw L β) ^ (1/(m : ℝ))) ≤ ENNReal.ofReal (C * d ^ 3))
    (C₀ : ℝ) (hC₀ : 0 < C₀) :
    ∃ C : ℝ, 0 < C ∧
    ∃ L₀ : ℕ, 1 ≤ L₀ ∧ ∀ L : ℕ, L₀ ≤ L →
      ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
      entryS0 L / 32 ≤ flowTime L β → flowTime L β ≤ entryS0 L →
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
            ENNReal.ofReal (C * j₀ ^ (1 + 1 / 200 : ℝ))) := by
  exact Auxiliary2620.early_mixed_return_of_rows h_entry_coarse_inputs_for_early_analytic_estimates
    (Auxiliary2620.rows_of_inputs h_entry_early_window_rows_and_height
      h_entry_early_window_spatial_row_rate h_entry_early_window_bulk_arm_norms
      h_entry_coarse_inputs_for_early_analytic_estimates h_entry_early_window_incoming_mixture
      h_entry_early_window_mixed_return_entry_and_exceptional_rows) C₀ hC₀

end Z6
