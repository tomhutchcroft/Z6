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
import Z6.Proofs.EntryEarlyWindowEntryExceptionalRemainderOfInputsV2Aux5
import Z6.Proofs.EntryEarlyWindowEntryExceptionalRemainderOfInputsV2Aux9
import Z6.Proofs.EntryEarlyWindowEntryExceptionalRemainderOfInputsV2Aux8
import Z6.Proofs.MixedReturnEntryAndExceptionalRowsSuppliersV3Aux3
import Z6.Proofs.MixedReturnEntryAndExceptionalRowsSuppliersV3Aux4
import Z6.Proofs.EntryWalkInitialScalarLimits
import Z6.Assembly.BetaLeFlowB
import Z6.Foundations.FlowVariables

/-!
# The entry and exceptional remainder of the early window, from its inputs

The positive-source mixture gives the path, the exceptional error and its integrated bound; the
row-height input gives the dyadic source blocks and the split of the marked kernel; the coarse
inputs give the scale facts at the current point (`β ≤ 2` comes from `β ≤ B = √V/G`); the late
Fourier bounds and the rooted tree norm close the rows. The work is done in the core lemma of the
auxiliary files.
-/

public section

open Classical
open MeasureTheory Filter Set UnitAddTorus
open scoped NNReal ENNReal DiscreteConvolution Topology ComplexConjugate

namespace Z6

namespace Auxiliary2630

/-- The integrating factor only depends on the path on the integration interval. -/
theorem factor_congr {L : ℕ} {H χ s : ℝ} {a b : ℝ → ℝ≥0} (hs : s ≤ χ)
    (h : ∀ r ∈ Set.Icc s χ, a r = b r) (A : Finset (Fin 6 → ℤ)) (x y : Fin 6 → ℤ) :
    Real.exp (∫ r in s..χ, (if (twoPointOff L (a r) A x y).toReal = 0 then 0 else
        min ((H ^ 2)⁻¹) (r * sigmaOff L (a r) A x y / (twoPointOff L (a r) A x y).toReal)) / r) =
      Real.exp (∫ r in s..χ, (if (twoPointOff L (b r) A x y).toReal = 0 then 0 else
        min ((H ^ 2)⁻¹) (r * sigmaOff L (b r) A x y / (twoPointOff L (b r) A x y).toReal)) / r) := by
  congr 1
  refine intervalIntegral.integral_congr fun r hr => ?_
  rw [Set.uIcc_of_le hs] at hr
  simp only [h r hr]

/-- The source bound transfers along an equality of intensities. -/
theorem src_transfer {L : ℕ} {H s c e : ℝ} {b b' : ℝ≥0} (h : b = b') (A : Finset (Fin 6 → ℤ))
    (x z : Fin 6 → ℤ) :
    (0 ≤ sigmaOff L b A x z - (if (twoPointOff L b A x z).toReal = 0 then 0 else
        min ((H ^ 2)⁻¹) (s * sigmaOff L b A x z / (twoPointOff L b A x z).toReal)) *
          (twoPointOff L b A x z).toReal / s ∧
      sigmaOff L b A x z - (if (twoPointOff L b A x z).toReal = 0 then 0 else
        min ((H ^ 2)⁻¹) (s * sigmaOff L b A x z / (twoPointOff L b A x z).toReal)) *
          (twoPointOff L b A x z).toReal / s ≤ c * markedKernel L b (z - x) + e) →
    (0 ≤ sigmaOff L b' A x z - (if (twoPointOff L b' A x z).toReal = 0 then 0 else
        min ((H ^ 2)⁻¹) (s * sigmaOff L b' A x z / (twoPointOff L b' A x z).toReal)) *
          (twoPointOff L b' A x z).toReal / s ∧
      sigmaOff L b' A x z - (if (twoPointOff L b' A x z).toReal = 0 then 0 else
        min ((H ^ 2)⁻¹) (s * sigmaOff L b' A x z / (twoPointOff L b' A x z).toReal)) *
          (twoPointOff L b' A x z).toReal / s ≤ c * markedKernel L b' (z - x) + e) := by
  subst h
  exact id

end Auxiliary2630

/-- The target `entry_early_window_entry_and_exceptional_remainder` from its eight inputs. -/
theorem entry_early_window_entry_and_exceptional_remainder_of_inputs
    (h_entry_early_window_rows_and_height :
      ∀ (W cSrc ς Klook : ℝ) (hW : 0 < W) (hcSrc : 0 < cSrc) (hς : 0 < ς) (hKlook : 0 ≤ Klook),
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
          ENNReal.ofReal (C * Real.log (1/d) ^ 4 * d ^ (7/100 : ℝ) / Real.sqrt u)) )
    (h_entry_early_window_earlier_row_rate :
      ∀ (W cSrc : ℝ) (hW : 0 < W) (hcSrc : 0 < cSrc) (m : ℕ) (hm : 1 ≤ m) (ε : ℝ) (hε : 0 < ε) (P kg : ℝ) (hP : 0 < P) (hkg : 0 < kg) (Klook : ℝ) (hKlook : 0 ≤ Klook),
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
          normRow i g ≤ main * ENNReal.ofReal (Real.sqrt (V * R ^ 2)) + ENNReal.ofReal (C * d ^ P) )
    (h_entry_early_window_spatial_row_rate :
      ∀ (W cSrc : ℝ) (hW : 0 < W) (hcSrc : 0 < cSrc) (m : ℕ) (hm : 1 ≤ m) (ε : ℝ) (hε : 0 < ε) (Klook : ℝ) (hKlook : 0 ≤ Klook),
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
              scaledNorm L β p h )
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
        |((β : ℝ) - γ) - scale| ≤ C * j * H * scale )
    (h_entry_early_window_incoming_mixture :
      ∀ (W P Klook : ℝ) (hW : 0 < W) (hP : 0 < P) (hKlook : 0 ≤ Klook),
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
              (∫ v, v * markedKernel L (B (v * x)) z ∂ϖ) + errTot ∅ 0 z )
    (h_entry_early_window_rooted_test_tree_norm :
      ∀ (m : ℝ) (hm : 1 ≤ m) (q₀ : ℝ) (hq₀ : 2 < q₀) (hq₄ : q₀ ≤ 4) (Klook : ℝ) (hKlook : 0 ≤ Klook),
    ∃ C > (0 : ℝ), ∃ L₀ : ℕ, 1 ≤ L₀ ∧ ∀ L : ℕ, L₀ ≤ L →
    ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
      entryS0 L / 32 - Klook * Real.log (1 / entryJ L) ≤ flowTime L β → flowTime L β ≤ entryS0 L →
    ∀ (g : (Fin 6 → ℤ) → ℝ≥0∞), (∀ x, g x < ⊤) →
      let Hg := fun p : Set (Fin 6 → ℤ) × (Fin 6 → ℤ) => testedSum g p.1 p.2
      eLpNorm Hg (ENNReal.ofReal m) (rootedLaw L β) ≤ ENNReal.ofReal (C * chiReal L β ^ 2 / corrLength L β ^ 6) *
        (eLpNorm (phi L β) (ENNReal.ofReal q₀) (nuMeasure L β)) ^ 2 * scaledNorm L β (ENNReal.ofReal (q₀ / 2)) (fun x => (g x).toReal) )
    (h_entry_early_window_rooted_test_interpolated_tree_norm :
      ∀ (m : ℝ) (hm : 1 ≤ m) (q₀ : ℝ) (hq₀ : 2 < q₀) (hq₄ : q₀ ≤ 4) (r : ℝ≥0∞) (hr : ENNReal.ofReal (q₀ / 2) ≤ r) (Klook : ℝ) (hKlook : 0 ≤ Klook),
    ∃ C > (0 : ℝ), ∃ L₀ : ℕ, 1 ≤ L₀ ∧ ∀ L : ℕ, L₀ ≤ L →
    ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
      entryS0 L / 32 - Klook * Real.log (1 / entryJ L) ≤ flowTime L β → flowTime L β ≤ entryS0 L →
    ∀ (g : (Fin 6 → ℤ) → ℝ≥0∞), (∀ x, g x < ⊤) →
      let Hg := fun p : Set (Fin 6 → ℤ) × (Fin 6 → ℤ) => testedSum g p.1 p.2
      eLpNorm Hg (ENNReal.ofReal m) (rootedLaw L β) ≤
        ENNReal.ofReal (C * chiReal L β ^ 2 / corrLength L β ^ 6 *
          flowV L β ^ (1 - q₀ / (2 * r.toReal))) *
          (eLpNorm (phi L β) (ENNReal.ofReal q₀) (nuMeasure L β)) ^ (q₀ / r.toReal) * scaledNorm L β r (fun x => (g x).toReal) )
    (h_entry_early_window_late_fourier_bounds :
      ∀ (Klook : ℝ) (hKlook : 0 ≤ Klook),
    ∃ C > (0 : ℝ), ∀ p > (3 : ℝ), ∃ Cₚ > (0 : ℝ), ∃ L₀ : ℕ, 1 ≤ L₀ ∧ ∀ L : ℕ, L₀ ≤ L →
    ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
      entryS0 L / 32 - Klook * Real.log (1 / entryJ L) ≤ flowTime L β → flowTime L β ≤ entryS0 L →
      (latticeWeakNorm L β (3 / 2)
          (fun x => ∑' y, interaction L y * normalizedTwoPoint L β (x - y))) ^ 3 ≤ ENNReal.ofReal (C * (1 + (Real.log (1 / entryJ L)) ^ 4)) ∧
      Integrable (fun θ => phi L β θ ^ p) (nuMeasure L β) ∧
      (∫ θ, phi L β θ ^ p ∂nuMeasure L β) ≤ Cₚ * (1 + (Real.log (1 / entryJ L)) ^ 4) )
    (ε : ℝ) (hε : 0 < ε)
    (Klook : ℝ) (hKlook : 0 ≤ Klook) :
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
          if t = 1 ∧ i = 1 ∧ j = 1 then 0 else size t i j) ≤ ENNReal.ofReal (C * d ^ 3)  := by
  -- three inputs are not needed by this proof
  have _ := h_entry_early_window_earlier_row_rate
  have _ := h_entry_early_window_spatial_row_rate
  have _ := h_entry_early_window_rooted_test_interpolated_tree_norm
  -- the exponents
  obtain ⟨ε', hε'd⟩ : ∃ ε' : ℝ, ε' = min ε 1 := ⟨_, rfl⟩
  have hε'0 : 0 < ε' := by rw [hε'd]; exact lt_min hε one_pos
  have hε'1 : ε' ≤ 1 := by rw [hε'd]; exact min_le_right _ _
  have hε'ε : ε' ≤ ε := by rw [hε'd]; exact min_le_left _ _
  obtain ⟨ρ, hρd⟩ : ∃ ρ : ℝ, ρ = ε' / 288 := ⟨_, rfl⟩
  have hρ0 : 0 < ρ := by rw [hρd]; positivity
  have hρ1 : ρ ≤ 1 / 288 := by rw [hρd]; linarith
  obtain ⟨P', hP'd⟩ : ∃ P' : ℝ, P' = 30 / ρ := ⟨_, rfl⟩
  have hP' : ρ * P' = 30 := by rw [hP'd]; field_simp
  have hP'0 : 0 < P' := by rw [hP'd]; positivity
  have hq0 : 0 < 2 / 3 - ρ := by linarith
  have hqi1 : 1 < (2 / 3 - ρ)⁻¹ := by
    have h := (inv_lt_inv₀ (by norm_num : (0 : ℝ) < 1) hq0).2 (by linarith)
    rwa [inv_one] at h
  have hqi2 : (2 / 3 - ρ)⁻¹ ≤ 2 := by
    have h := (inv_le_inv₀ hq0 (by norm_num : (0 : ℝ) < 1 / 2)).2 (by linarith)
    rwa [show ((1 : ℝ) / 2)⁻¹ = 2 by norm_num] at h
  have hqi3 : 3 / 2 < (2 / 3 - ρ)⁻¹ := by
    have h := (inv_lt_inv₀ (by norm_num : (0 : ℝ) < 2 / 3) hq0).2 (by linarith)
    rwa [show ((2 : ℝ) / 3)⁻¹ = 3 / 2 by norm_num] at h
  -- the inputs
  obtain ⟨CbC, cC, Cabs, _, hcC, hCabs, hcoarse⟩ :=
    h_entry_coarse_inputs_for_early_analytic_estimates
  obtain ⟨_, _, _, _, _, L₀c, _, hcoarseL⟩ :=
    hcoarse Klook 60 1 hKlook (by norm_num)
  obtain ⟨cSrc, hcSrc, L₀m, _, hmix⟩ :=
    h_entry_early_window_incoming_mixture 48 (P' + 24) Klook (by norm_num) (by positivity) hKlook
  obtain ⟨CbR, CR, _, hCR, L₀r, _, hrows⟩ :=
    h_entry_early_window_rows_and_height 48 cSrc (ε' / 2) Klook (by norm_num) hcSrc
      (by positivity) hKlook
  obtain ⟨CT, hCT, L₀t, _, htree⟩ :=
    h_entry_early_window_rooted_test_tree_norm 100 (by norm_num) (2 * (2 / 3 - ρ)⁻¹)
      (by linarith) (by linarith) Klook hKlook
  obtain ⟨CLF, hCLF, hlf⟩ := h_entry_early_window_late_fourier_bounds Klook hKlook
  obtain ⟨Cp, hCp, L₀f, _, hlfL⟩ := hlf (2 * (2 / 3 - ρ)⁻¹) (by linarith)
  obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.1 (tendsto_log_rangeCount.eventually_ge_atTop 70)
  -- the constants
  obtain ⟨CX, hCXd⟩ : ∃ CX : ℝ, CX = max 1 (continuumC4 / cC) := ⟨_, rfl⟩
  have hCX : 1 ≤ CX := by rw [hCXd]; exact le_max_left _ _
  have hAU : 2 ≤ 2 * Auxiliary2630.muConst CX Cabs := by
    have := Auxiliary2630.muConst_ge hCX hCabs.le; linarith
  refine ⟨max 61 (max CbC CbR), P' + 24, cSrc,
    max 1 (Auxiliary2630.cFin ε' ρ CX CLF Cp CT CR CR cSrc (2 * Auxiliary2630.muConst CX Cabs)),
    lt_max_of_lt_left (by norm_num), by linarith, hcSrc, lt_max_of_lt_left one_pos,
    max (max (max L₀c L₀m) (max L₀r L₀t)) (max L₀f (max N₀ 1)), by simp, ?_⟩
  intro L hL β hβ hlo hhi χ d ξ k x₀ atχ hatχ H τ coeff source factor e₀
  have hLc : L₀c ≤ L := le_trans (by simp) hL
  have hLm : L₀m ≤ L := le_trans (by simp) hL
  have hLr : L₀r ≤ L := le_trans (by simp) hL
  have hLt : L₀t ≤ L := le_trans (by simp) hL
  have hLf : L₀f ≤ L := le_trans (by simp) hL
  have hLN : N₀ ≤ L := le_trans (by simp) hL
  have hL1 : 1 ≤ L := le_trans (by simp) hL
  -- the scale `j`
  have hd : 0 < entryJ L := entryJ_pos hL1
  have hinvd : 1 / entryJ L = ((rangeCount L : ℕ) : ℝ) := by rw [one_div, entryJ, inv_inv]
  have hH70 : 70 ≤ Real.log (1 / entryJ L) := by rw [hinvd]; exact hN₀ L hLN
  have hd1 : entryJ L ≤ 1 := by
    by_contra h
    have h1 : 1 / entryJ L ≤ 1 := by
      rw [one_div]; exact inv_le_one_of_one_le₀ (le_of_lt (not_le.1 h))
    have := Real.log_nonpos (by positivity) h1
    linarith
  have hR : entryR L = 1 + Real.log (1 / entryJ L) := by rw [entryR, one_div]
  have hR0 : 0 ≤ entryR L := by rw [hR]; linarith
  -- the current point is the endpoint of the window
  have hχ0 : 0 < chiReal L β := Auxiliary2525.chiReal_pos' hβ
  have hdk1 : entryJ L ^ (48 : ℝ) ≤ 1 := Real.rpow_le_one hd.le hd1 (by norm_num)
  have hχmem : chiReal L β ∈ Set.Icc (entryJ L ^ (48 : ℝ) * chiReal L β) (chiReal L β) :=
    ⟨mul_le_of_le_one_left hχ0.le hdk1, le_rfl⟩
  have hcritA : ∀ s ∈ Set.Icc x₀ χ, ((atχ s : ℝ≥0) : ℝ≥0∞) < criticalIntensity L :=
    fun s hs => (ENNReal.coe_le_coe.2 (hatχ s hs).1).trans_lt hβ
  have hatβ : atχ χ = β := Auxiliary2525.chiReal_inj hL1 (hcritA _ hχmem) hβ (hatχ _ hχmem).2.1
  have hflow : max 61 (max CbC CbR) * entryR L ≤ flowTime L β := by
    have h := (hatχ _ hχmem).2.2
    rwa [hatβ] at h
  have hflowC : CbC * entryR L ≤ flowTime L β :=
    le_trans (mul_le_mul_of_nonneg_right (le_trans (le_max_left _ _) (le_max_right _ _)) hR0)
      hflow
  have hflowR : ∀ s ∈ Set.Icc x₀ χ, CbR * entryR L ≤ flowTime L (atχ s) := fun s hs =>
    le_trans (mul_le_mul_of_nonneg_right (le_trans (le_max_right _ _) (le_max_right _ _)) hR0)
      (hatχ s hs).2.2
  -- the coarse facts at the current point
  obtain ⟨hEG, -, hW3, -, hfirst, -⟩ := hcoarseL L hLc
  have hHnn : 0 ≤ Real.log (1 / entryJ L) := by linarith
  obtain ⟨hG0, -, -, hxi0, hlam, -⟩ := hfirst β hβ hflowC hhi β hβ hflowC hhi
    (by rw [sub_self, abs_zero]; exact mul_nonneg hKlook hHnn)
  have hG2 : 1 / 2 ≤ flowG L β := hEG β hβ hflowC hhi
  have hβ2 : (β : ℝ) ≤ 2 := by
    have h := beta_le_flowB hL1 hβ
    have hsq : Real.sqrt (flowV L β) ≤ 1 :=
      (Real.sqrt_le_sqrt (Auxiliary521.flowV_le_one hβ)).trans_eq Real.sqrt_one
    have h1 : Real.sqrt (flowV L β) / flowG L β ≤ 2 := by
      rw [div_le_iff₀ hG0]; linarith
    exact h.trans h1
  have hξ : 0 < corrLength L β := Real.sqrt_pos.2 hxi0
  have hξχ : corrLength L β ^ 2 / chiReal L β ≤ CX / entryJ L := by
    rw [hCXd]; exact Auxiliary2630.xi_sq_div_chi_le hβ hxi0 hχ0 hcC hd hd1 hlam
  have hχd : entryJ L ^ (-60 : ℝ) ≤ chiReal L β := by
    have hlogd : Real.log (entryJ L) = -Real.log (1 / entryJ L) := by
      rw [one_div, Real.log_inv, neg_neg]
    rw [Real.rpow_def_of_pos hd, hlogd, ← Real.exp_log hχ0]
    apply Real.exp_le_exp.2
    have hft : flowTime L β = Real.log (chiReal L β) := rfl
    rw [hR, hft] at hflow
    have h61 := mul_le_mul_of_nonneg_right (le_max_left (61 : ℝ) (max CbC CbR))
      (by linarith : (0 : ℝ) ≤ 1 + Real.log (1 / entryJ L))
    linarith
  have hχs : Real.log (chiReal L β) ≤ (1 + Real.log (1 / entryJ L)) ^ 2 := by
    have h := hhi
    rw [entryS0, hR] at h
    exact h
  have hμU := Auxiliary2630.mu_threeHalves_le hL1 hβ hξ hβ2 hd1 (by linarith) hCX hCabs.le hξχ
    (hW3 β hβ hflowC hhi) hχs
  obtain ⟨hWeak, hφi, hφ⟩ := hlfL L hLf β hβ hlo hhi
  have htr := htree L hLt β hβ hlo hhi
  -- the row-height input
  obtain ⟨-, -, -, hlowf, hq3, hq2, hR7⟩ := hrows L hLr β hβ hlo hhi
  obtain ⟨hcI, -, hR9⟩ :=
    hR7 atχ (fun s hs => ⟨(hatχ s hs).1, (hatχ s hs).2.1, hflowR s hs⟩)
  -- the positive-source mixture
  obtain ⟨B, -, -, hBw, hM⟩ := hmix L hLm β hβ hlo hhi
  obtain ⟨errM, hM1, hM2, hM3, hM4, -⟩ := hM
  have hAB : ∀ s ∈ Set.Icc x₀ χ, atχ s = B s := fun s hs =>
    Auxiliary2525.chiReal_inj hL1 (hcritA s hs)
      ((ENNReal.coe_le_coe.2 (hBw s hs).1).trans_lt hβ)
      ((hatχ s hs).2.1.trans (hBw s hs).2.symm)
  have hx₀χ : x₀ ≤ χ := hχmem.1
  have hR10 := hR9 (fun s A x z => errM A x s z) (fun A x y => hM2 A x y)
    (fun s hs A x y => ⟨(hM1 A x s hs).1 y, by
      have h := hM3 A x y s hs
      have hh := (Auxiliary2630.src_transfer (hAB s hs).symm A x y ⟨h.1, h.2.2.1⟩).2
      dsimp only
      simp only [show (1 : Fin 2) ≠ 0 by decide, ↓reduceIte]
      exact hh.trans (le_of_eq (by ring))⟩)
  exact Auxiliary2630.core hL1 hβ (ε := ε) hε'0 hε'1 hε'ε hρd hP' hd hd1 hH70 hξ hχd hβ2 hCX hAU
    hCLF.le hCp.le hCT.le hCR.le hCR.le hcSrc hξχ hμU hWeak hφi hφ (fun g hg => htr g hg) _ _
    (fun z => ⟨(hlowf z).2.1, sub_nonneg.2 (hlowf z).2.2, (add_sub_cancel _ _).symm⟩) hq3 hq2
    (P' + 24) (max 1 (Auxiliary2630.cFin ε' ρ CX CLF Cp CT CR CR cSrc (2 * Auxiliary2630.muConst CX Cabs)))
    (le_max_right _ _) atχ (fun s A x z => errM A x s z)
    (fun s hs => ⟨(hatχ s hs).1, (hatχ s hs).2.1⟩)
    (fun A x z => hM2 A x z)
    (fun s hs A x => by
      rw [hAB s hs]
      exact ⟨(hM1 A x s hs).1, (hM1 A x s hs).2⟩)
    (fun s hs A x z => by
      have h := hM3 A x z s hs
      exact Auxiliary2630.src_transfer (hAB s hs).symm A x z ⟨h.1, h.2.2.1⟩)
    (fun s hs A x y => by
      have h := hM3 A x y s hs
      rw [hAB s hs]
      exact h.1.trans h.2.1)
    hcI
    (fun A x => by
      obtain ⟨hI, hN⟩ := hM4 A x
      refine ⟨fun z => ?_, ?_⟩
      · refine intervalIntegrable_iff.2 ((intervalIntegrable_iff.1 (hI z)).congr_fun
          (fun s hs => ?_) measurableSet_uIoc)
        have hs' : s ∈ Set.Icc x₀ χ := by
          rw [← Set.uIcc_of_le hx₀χ]; exact Set.uIoc_subset_uIcc hs
        dsimp only
        congr 1
        exact (Auxiliary2630.factor_congr hs'.2
          (fun r hr => hAB r ⟨hs'.1.trans hr.1, hr.2⟩) A x z).symm
      · refine le_of_eq_of_le ?_ (hN.trans_eq ?_)
        · congr 1
          funext z
          dsimp only
          congr 1
          refine intervalIntegral.integral_congr fun s hs => ?_
          rw [Set.uIcc_of_le hx₀χ] at hs
          congr 1
          exact Auxiliary2630.factor_congr hs.2 (fun r hr => hAB r ⟨hs.1.trans hr.1, hr.2⟩) A x z
        · rw [show P' + 24 - 48 / 2 = P' by ring])
    (fun z hz A x y => by
      obtain ⟨heq, hle, -⟩ := hR10 z hz
      exact le_of_eq_of_le (heq A x y).symm (hle A x y))

end Z6
